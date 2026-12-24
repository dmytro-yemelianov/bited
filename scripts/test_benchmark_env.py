"""Regression checks for misleading benchmark settings and inherited overrides."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from benchmark_env import check_benchmark_environment


class BenchmarkEnvironmentTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="bited-benchmark-settings-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name) / "workspace"
        self.root.mkdir()
        (self.root / "Cargo.toml").write_text('[profile.release]\noverflow-checks = true\n')
        (self.root / "rust-toolchain.toml").write_text('[toolchain]\nchannel = "1.88.0"\n')
        self.environment = {"CARGO_HOME": str(Path(self.temporary.name) / "cargo-home")}
        self.version = patch("benchmark_env.subprocess.check_output", return_value="rustc 1.88.0 (test)\n")
        self.version.start()
        self.addCleanup(self.version.stop)

    def check(self, **kwargs):
        return check_benchmark_environment(self.root, environ=self.environment, **kwargs)

    def test_pinned_settings(self):
        settings = self.check()
        self.assertTrue(settings["profile"]["overflow-checks"])

    def test_missing_overflow_checks(self):
        (self.root / "Cargo.toml").write_text('[profile.release]\nopt-level = 3\n')
        with self.assertRaisesRegex(SystemExit, "profile.release.overflow-checks"):
            self.check()

    def test_missing_comparison_debug(self):
        with self.assertRaisesRegex(SystemExit, "profile.release.debug"):
            self.check(debug_info=1)

    def test_configured_wrapper_is_disabled(self):
        config = Path(self.environment["CARGO_HOME"]) / "config.toml"
        config.parent.mkdir()
        config.write_text('[build]\nrustc-wrapper = "sccache"\n')
        self.check()
        self.assertEqual(self.environment["RUSTC_WRAPPER"], "")
        self.assertEqual(self.environment["RUSTC_WORKSPACE_WRAPPER"], "")

    def test_profile_environment_overrides(self):
        for name, value in [("CARGO_PROFILE_BENCH_OVERFLOW_CHECKS", "false"),
                            ("CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS", "false"),
                            ("CARGO_PROFILE_BENCH_LTO", "thin"),
                            ("CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS", "true"),
                            ("CARGO_PROFILE_BENCH_OPT_LEVEL", "")]:
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, name):
                check_benchmark_environment(self.root, environ={**self.environment, name: value})

    def test_compiler_and_target_flags(self):
        for name in ["RUSTFLAGS", "CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS", "RUSTC_WRAPPER"]:
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, name):
                check_benchmark_environment(self.root, environ={**self.environment, name: "override"})

    def test_ancestor_profile_override(self):
        config = self.root.parent / ".cargo/config.toml"
        config.parent.mkdir()
        config.write_text('[profile.bench]\noverflow-checks = false\n')
        with self.assertRaisesRegex(SystemExit, "Cargo config"):
            self.check()

    def test_cargo_home_target_flags(self):
        config = Path(self.environment["CARGO_HOME"]) / "config.toml"
        config.parent.mkdir()
        config.write_text('[target.aarch64-apple-darwin]\nrustflags = ["-Ctarget-cpu=native"]\n')
        with self.assertRaisesRegex(SystemExit, "Cargo config"):
            self.check()

    def test_extensionless_config_precedence(self):
        folder = self.root / ".cargo"
        folder.mkdir()
        (folder / "config").write_text('[net]\noffline = true\n')
        (folder / "config.toml").write_text('[profile.bench]\noverflow-checks = false\n')
        self.check()

    def test_manifest_override(self):
        (self.root / "Cargo.toml").write_text(
            '[profile.release]\noverflow-checks = true\n[profile.bench]\noverflow-checks = false\n')
        with self.assertRaisesRegex(SystemExit, "profile.bench.overflow-checks"):
            self.check()

    def test_comparison_debug_profile(self):
        (self.root / "Cargo.toml").write_text('[profile.release]\noverflow-checks = true\ndebug = 1\n')
        self.check(debug_info=1)
        with self.assertRaisesRegex(SystemExit, "profile.release.debug"):
            self.check()

    def test_actual_compiler_version(self):
        with patch("benchmark_env.subprocess.check_output", return_value="rustc 1.89.0 (test)\n"):
            with self.assertRaisesRegex(SystemExit, "rustc differs"):
                self.check()

    def test_forced_cargo_config_environment(self):
        config = self.root / ".cargo/config.toml"
        config.parent.mkdir()
        config.write_text('[env]\nCARGO_PROFILE_BENCH_OVERFLOW_CHECKS = { value = "false", force = true }\n')
        with self.assertRaisesRegex(SystemExit, "Cargo config"):
            self.check()


if __name__ == "__main__":
    unittest.main()
