import VerifiedDiff.Statements
import VerifiedDiff.Public
import VerifiedDiff.Refinement.Vdp1Apply
import VerifiedDiff.Proofs.Diff

/-! Each claimed theorem must prove its reviewed statement from
    `Statements.lean`, so weakening or otherwise changing a claim fails this
    module. Changing either module, or the definitions they read, makes the
    recorded independent review stale; see `cargo xtask review-status`. -/

namespace VerifiedDiff.Contract

theorem refines : VerifiedDiff.Statements.Refines := VerifiedDiff.Refinement.apply_refines
theorem terminates : VerifiedDiff.Statements.Terminates := VerifiedDiff.apply_terminates
theorem success : VerifiedDiff.Statements.Success := VerifiedDiff.apply_success
theorem sound : VerifiedDiff.Statements.Sound := VerifiedDiff.apply_sound

theorem normalize_refines : VerifiedDiff.Statements.NormalizeRefines :=
  VerifiedDiff.Refinement.normalize_refines
theorem normalize_terminates : VerifiedDiff.Statements.NormalizeTerminates :=
  VerifiedDiff.normalize_terminates
theorem normalize_success : VerifiedDiff.Statements.NormalizeSuccess :=
  VerifiedDiff.normalize_success
theorem normalize_sound : VerifiedDiff.Statements.NormalizeSound := VerifiedDiff.normalize_sound
theorem normalize_preserves : VerifiedDiff.Statements.NormalizePreserves :=
  VerifiedDiff.normalize_preserves
theorem normalize_fixed : VerifiedDiff.Statements.NormalizeFixed := VerifiedDiff.normalize_fixed
theorem normalize_rejects : VerifiedDiff.Statements.NormalizeRejects :=
  VerifiedDiff.normalize_rejects
theorem normalize_characterized : VerifiedDiff.Statements.NormalizeCharacterized :=
  VerifiedDiff.Spec.normalize_eq_some_iff
theorem canonical_unique : VerifiedDiff.Statements.CanonicalUnique :=
  fun _ _ => VerifiedDiff.Spec.canonical_unique
theorem normalize_of_valid : VerifiedDiff.Statements.NormalizeOfValid :=
  fun _ _ _ _ => VerifiedDiff.Spec.normalize_of_valid
theorem vdp1_decode_characterized : VerifiedDiff.Statements.Vdp1DecodeCharacterized :=
  fun _ _ d hbytes => VerifiedDiff.Spec.Vdp1.decode_eq_ok_iff hbytes d
theorem vdp1_decoder_init : VerifiedDiff.Statements.Vdp1DecoderInit :=
  VerifiedDiff.Refinement.decoder_spec
theorem vdp1_next_refines : VerifiedDiff.Statements.Vdp1NextRefines :=
  VerifiedDiff.Refinement.next_refines
theorem vdp1_header_bytes : VerifiedDiff.Statements.Vdp1HeaderBytes :=
  VerifiedDiff.Refinement.header_bytes_spec
theorem vdp1_applier_init : VerifiedDiff.Statements.Vdp1ApplierInit :=
  VerifiedDiff.Refinement.applier_init
theorem vdp1_apply_event_refines : VerifiedDiff.Statements.Vdp1ApplyEventRefines :=
  VerifiedDiff.Refinement.apply_event_spec
theorem vdp1_apply_event_terminates : VerifiedDiff.Statements.Vdp1ApplyEventTerminates :=
  VerifiedDiff.Refinement.apply_event_terminates
theorem vdp1_written : VerifiedDiff.Statements.Vdp1Written :=
  VerifiedDiff.Refinement.written_spec
theorem vdp1_run_append : VerifiedDiff.Statements.Vdp1RunAppend :=
  VerifiedDiff.Spec.Vdp1.run_append
theorem vdp1_apply_events_append : VerifiedDiff.Statements.Vdp1ApplyEventsAppend :=
  VerifiedDiff.Spec.Vdp1.applyEvents_append
theorem vdp1_finish_refines : VerifiedDiff.Statements.Vdp1FinishRefines :=
  VerifiedDiff.Refinement.finish_refines
theorem vdp1_apply_patch_refines : VerifiedDiff.Statements.Vdp1ApplyPatchRefines :=
  VerifiedDiff.Refinement.apply_patch_spec
theorem vdp1_apply_patch_terminates : VerifiedDiff.Statements.Vdp1ApplyPatchTerminates :=
  VerifiedDiff.apply_patch_terminates
theorem vdp1_apply_patch_success : VerifiedDiff.Statements.Vdp1ApplyPatchSuccess :=
  VerifiedDiff.apply_patch_success
theorem vdp1_apply_patch_sound : VerifiedDiff.Statements.Vdp1ApplyPatchSound :=
  VerifiedDiff.apply_patch_sound
theorem vdp1_apply_patch_decode_error : VerifiedDiff.Statements.Vdp1ApplyPatchDecodeError :=
  VerifiedDiff.apply_patch_decode_error
theorem vdp1_apply_document : VerifiedDiff.Statements.Vdp1ApplyDocument :=
  fun _ _ src buffer hv hs hb => VerifiedDiff.Spec.Vdp1.apply_document hv src buffer hs hb
theorem vdp1_strict_decode_characterized : VerifiedDiff.Statements.Vdp1StrictDecodeCharacterized :=
  fun digest _ _ d hbytes => VerifiedDiff.Spec.Vdp1.strictDecode_eq_ok_iff digest hbytes d
theorem diff_refines : VerifiedDiff.Statements.DiffRefines := VerifiedDiff.Refinement.diff_refines
theorem diff_terminates : VerifiedDiff.Statements.DiffTerminates := VerifiedDiff.diff_terminates
theorem diff_success : VerifiedDiff.Statements.DiffSuccess := VerifiedDiff.diff_success
theorem diff_sound : VerifiedDiff.Statements.DiffSound := VerifiedDiff.diff_sound
theorem diff_rejects : VerifiedDiff.Statements.DiffRejects := VerifiedDiff.diff_rejects
theorem diff_cells : VerifiedDiff.Statements.DiffCells := VerifiedDiff.cells_count
theorem diff_reconstructs : VerifiedDiff.Statements.DiffReconstructs :=
  fun a b => VerifiedDiff.Spec.diff_meaning a b
theorem diff_optimal : VerifiedDiff.Statements.DiffOptimal :=
  fun _ _ _ h => VerifiedDiff.Spec.diff_optimal h
theorem dist_minimal : VerifiedDiff.Statements.DistMinimal :=
  fun a b => VerifiedDiff.Spec.dist_minimal a b
theorem dist_lcs : VerifiedDiff.Statements.DistLcs := fun a b => VerifiedDiff.Spec.dist_lcs a b
theorem diff_policy : VerifiedDiff.Statements.DiffPolicy :=
  fun x y a b => VerifiedDiff.Spec.trace_cons_cons x y a b
theorem diff_canonical : VerifiedDiff.Statements.DiffCanonical :=
  fun a b => VerifiedDiff.Spec.diff_canonical a b
theorem diff_covers : VerifiedDiff.Statements.DiffCovers :=
  fun a b => VerifiedDiff.Spec.diff_covers a b
theorem diff_length : VerifiedDiff.Statements.DiffLength :=
  fun a b => VerifiedDiff.Spec.diff_length_le a b
theorem plan_check : VerifiedDiff.Statements.PlanCheck :=
  VerifiedDiff.Spec.Plan.check_ok_iff
theorem plan_coverage : VerifiedDiff.Statements.PlanCoverage :=
  fun _ _ _ h => VerifiedDiff.Spec.Plan.Reads.sound h
theorem plan_strict_of_coverage : VerifiedDiff.Statements.PlanStrictOfCoverage :=
  fun _ _ _ hs ht hm => VerifiedDiff.Spec.Plan.reads_of_coverage_meaning hs ht hm
theorem diff_plan_valid : VerifiedDiff.Statements.DiffPlanValid :=
  VerifiedDiff.Spec.Plan.diff_valid
theorem plan_literal_script : VerifiedDiff.Statements.PlanLiteralScript :=
  VerifiedDiff.Spec.Plan.edits_literals
theorem plan_lowering : VerifiedDiff.Statements.PlanLowering :=
  fun digest _ _ _ h => VerifiedDiff.Spec.Plan.lower_meaning digest h
theorem plan_payload_length : VerifiedDiff.Statements.PlanPayloadLength :=
  fun digest _ _ _ h => VerifiedDiff.Spec.Plan.lower_payload_length digest h
theorem plan_lower_valid : VerifiedDiff.Statements.PlanLowerValid :=
  fun digest hd _ _ _ _ hv hb ha => VerifiedDiff.Spec.Plan.lower_valid digest hd hv hb ha
theorem plan_lower_roundtrip : VerifiedDiff.Statements.PlanLowerRoundtrip :=
  fun digest hd _ _ _ _ hv hb ha => VerifiedDiff.Spec.Plan.lower_strict_roundtrip digest hd hv hb ha
theorem plan_lower_apply : VerifiedDiff.Statements.PlanLowerApply :=
  fun digest hd _ _ _ _ hv hb ha buffer hc => VerifiedDiff.Spec.Plan.lower_apply digest hd hv hb ha buffer hc
theorem validate_refines : VerifiedDiff.Statements.ValidateRefines :=
  VerifiedDiff.Refinement.validate_refines
theorem validate_terminates : VerifiedDiff.Statements.ValidateTerminates :=
  VerifiedDiff.validate_plan_terminates
theorem validate_success : VerifiedDiff.Statements.ValidateSuccess :=
  VerifiedDiff.validate_plan_success
theorem validate_sound : VerifiedDiff.Statements.ValidateSound :=
  VerifiedDiff.validate_plan_sound
theorem validate_rejects : VerifiedDiff.Statements.ValidateRejects :=
  VerifiedDiff.validate_plan_rejects
theorem validated_accessors : VerifiedDiff.Statements.ValidatedAccessors :=
  VerifiedDiff.Refinement.validated_plan_accessors
theorem storage_refines : VerifiedDiff.Statements.StorageRefines :=
  VerifiedDiff.Refinement.storage_refines
theorem preflight_refines : VerifiedDiff.Statements.PreflightRefines :=
  VerifiedDiff.Refinement.preflight_refines
theorem storage_terminates : VerifiedDiff.Statements.StorageTerminates :=
  VerifiedDiff.storage_terminates
theorem preflight_terminates : VerifiedDiff.Statements.PreflightTerminates :=
  VerifiedDiff.preflight_terminates
theorem preflight_success : VerifiedDiff.Statements.PreflightSuccess :=
  VerifiedDiff.preflight_success
theorem preflight_sound : VerifiedDiff.Statements.PreflightSound :=
  VerifiedDiff.preflight_sound
theorem encoding_length : VerifiedDiff.Statements.EncodingLength :=
  fun digest hd _ _ _ hv => VerifiedDiff.Spec.Encoding.lower_encode_length digest hd hv
theorem storage_characterized : VerifiedDiff.Statements.StorageCharacterized :=
  VerifiedDiff.Spec.Encoding.storage_ok_iff
theorem preflight_characterized : VerifiedDiff.Statements.PreflightCharacterized :=
  VerifiedDiff.Spec.Encoding.preflight_ok_iff
theorem spool_refines : VerifiedDiff.Statements.SpoolRefines :=
  VerifiedDiff.Refinement.spool_refines
theorem spool_terminates : VerifiedDiff.Statements.SpoolTerminates :=
  VerifiedDiff.spool_terminates
theorem spool_success : VerifiedDiff.Statements.SpoolSuccess :=
  VerifiedDiff.spool_success
theorem spool_rejects : VerifiedDiff.Statements.SpoolRejects :=
  VerifiedDiff.spool_rejects
theorem payload_lowering : VerifiedDiff.Statements.PayloadLowering :=
  VerifiedDiff.Spec.Encoding.payloadFrom_eq
theorem staging_invalid_magic : VerifiedDiff.Statements.StagingInvalidMagic :=
  VerifiedDiff.Spec.Encoding.staged_invalid_magic

theorem encode_refines : VerifiedDiff.Statements.EncodeRefines :=
  @VerifiedDiff.Refinement.encode_refines
theorem encode_terminates : VerifiedDiff.Statements.EncodeTerminates :=
  @VerifiedDiff.encode_terminates
theorem encode_success : VerifiedDiff.Statements.EncodeSuccess :=
  @VerifiedDiff.encode_success
theorem encode_rejects : VerifiedDiff.Statements.EncodeRejects :=
  @VerifiedDiff.encode_rejects
theorem reference_cells_characterized : VerifiedDiff.Statements.ReferenceCellsCharacterized :=
  VerifiedDiff.Spec.Admission.referenceCells_ok_iff
theorem reference_cells_errors : VerifiedDiff.Statements.ReferenceCellsErrors :=
  VerifiedDiff.Spec.Admission.referenceCells_error_iff
theorem reference_cells_refines : VerifiedDiff.Statements.ReferenceCellsRefines :=
  VerifiedDiff.Refinement.reference_cells_refines
theorem reference_cells_terminates : VerifiedDiff.Statements.ReferenceCellsTerminates :=
  VerifiedDiff.reference_cells_terminates
theorem reference_cells_success : VerifiedDiff.Statements.ReferenceCellsSuccess :=
  VerifiedDiff.reference_cells_success
theorem reference_cells_sound : VerifiedDiff.Statements.ReferenceCellsSound :=
  VerifiedDiff.reference_cells_sound
theorem reference_cells_rejects : VerifiedDiff.Statements.ReferenceCellsRejects :=
  VerifiedDiff.reference_cells_rejects
theorem reference_cells_engine : VerifiedDiff.Statements.ReferenceCellsEngine :=
  VerifiedDiff.reference_cells_engine

theorem workspace_storage_characterized : VerifiedDiff.Statements.WorkspaceStorageCharacterized :=
  VerifiedDiff.Spec.Workspace.referenceStorage_ok_iff
theorem buffer_bytes_refines : VerifiedDiff.Statements.BufferBytesRefines :=
  VerifiedDiff.Refinement.buffer_bytes_refines
theorem reference_storage_refines : VerifiedDiff.Statements.ReferenceStorageRefines :=
  VerifiedDiff.Refinement.reference_storage_refines
theorem reference_storage_terminates : VerifiedDiff.Statements.ReferenceStorageTerminates :=
  VerifiedDiff.reference_storage_terminates
theorem reference_storage_success : VerifiedDiff.Statements.ReferenceStorageSuccess :=
  VerifiedDiff.reference_storage_success
theorem reference_storage_sound : VerifiedDiff.Statements.ReferenceStorageSound :=
  VerifiedDiff.reference_storage_sound
theorem reference_storage_rejects : VerifiedDiff.Statements.ReferenceStorageRejects :=
  VerifiedDiff.reference_storage_rejects

theorem fuel_spec_create_ok_iff : VerifiedDiff.Statements.FuelSpecCreateOkIff :=
  @VerifiedDiff.Spec.Fuel.create_ok_iff

theorem fuel_spec_create_valid : VerifiedDiff.Statements.FuelSpecCreateValid :=
  @VerifiedDiff.Spec.Fuel.create_valid

theorem fuel_spec_reserve_valid : VerifiedDiff.Statements.FuelSpecReserveValid :=
  @VerifiedDiff.Spec.Fuel.reserve_valid

theorem fuel_spec_reserve_success : VerifiedDiff.Statements.FuelSpecReserveSuccess :=
  @VerifiedDiff.Spec.Fuel.reserve_success

theorem fuel_spec_reserve_exhausted : VerifiedDiff.Statements.FuelSpecReserveExhausted :=
  @VerifiedDiff.Spec.Fuel.reserve_exhausted

theorem fuel_spec_reserve_progress : VerifiedDiff.Statements.FuelSpecReserveProgress :=
  @VerifiedDiff.Spec.Fuel.reserve_progress

theorem fuel_spec_reserve_error : VerifiedDiff.Statements.FuelSpecReserveError :=
  @VerifiedDiff.Spec.Fuel.reserve_error

theorem fuel_spec_settle_valid : VerifiedDiff.Statements.FuelSpecSettleValid :=
  @VerifiedDiff.Spec.Fuel.settle_valid

theorem fuel_spec_settle_charges : VerifiedDiff.Statements.FuelSpecSettleCharges :=
  @VerifiedDiff.Spec.Fuel.settle_charges

theorem fuel_spec_cleanup_valid : VerifiedDiff.Statements.FuelSpecCleanupValid :=
  @VerifiedDiff.Spec.Fuel.cleanup_valid

theorem fuel_spec_settle_error : VerifiedDiff.Statements.FuelSpecSettleError :=
  @VerifiedDiff.Spec.Fuel.settle_error

theorem fuel_spec_cleanup_error : VerifiedDiff.Statements.FuelSpecCleanupError :=
  @VerifiedDiff.Spec.Fuel.cleanup_error

theorem fuel_spec_cleanup_irreversible : VerifiedDiff.Statements.FuelSpecCleanupIrreversible :=
  @VerifiedDiff.Spec.Fuel.cleanup_irreversible

theorem fuel_spec_run_bounded : VerifiedDiff.Statements.FuelSpecRunBounded :=
  @VerifiedDiff.Spec.Fuel.run_bounded

theorem fuel_spec_run_cleanup : VerifiedDiff.Statements.FuelSpecRunCleanup :=
  @VerifiedDiff.Spec.Fuel.run_cleanup

theorem fuel_new_refines : VerifiedDiff.Statements.FuelNewRefines :=
  @VerifiedDiff.Refinement.fuel_new_refines

theorem fuel_balance_refines : VerifiedDiff.Statements.FuelBalanceRefines :=
  @VerifiedDiff.Refinement.fuel_balance_refines

theorem fuel_reserve_refines : VerifiedDiff.Statements.FuelReserveRefines :=
  @VerifiedDiff.Refinement.fuel_reserve_refines

theorem fuel_settle_refines : VerifiedDiff.Statements.FuelSettleRefines :=
  @VerifiedDiff.Refinement.fuel_settle_refines

theorem fuel_cleanup_refines : VerifiedDiff.Statements.FuelCleanupRefines :=
  @VerifiedDiff.Refinement.fuel_cleanup_refines

theorem fuel_snapshot_refines : VerifiedDiff.Statements.FuelSnapshotRefines :=
  @VerifiedDiff.Refinement.fuel_snapshot_refines

theorem fuel_new_success : VerifiedDiff.Statements.FuelNewSuccess :=
  @VerifiedDiff.fuel_new_success

theorem fuel_new_rejects : VerifiedDiff.Statements.FuelNewRejects :=
  @VerifiedDiff.fuel_new_rejects

theorem fuel_reserve_success : VerifiedDiff.Statements.FuelReserveSuccess :=
  @VerifiedDiff.fuel_reserve_success

theorem fuel_reserve_bounds : VerifiedDiff.Statements.FuelReserveBounds :=
  @VerifiedDiff.fuel_reserve_bounds

theorem fuel_settle_charges : VerifiedDiff.Statements.FuelSettleCharges :=
  @VerifiedDiff.fuel_settle_charges

theorem fuel_errors_atomic : VerifiedDiff.Statements.FuelErrorsAtomic :=
  @VerifiedDiff.fuel_errors_atomic

theorem sliced_spec_partitions : VerifiedDiff.Statements.SlicedSpecPartitions :=
  @VerifiedDiff.Spec.SlicedDiff.partitions_eq

theorem sliced_spec_complete : VerifiedDiff.Statements.SlicedSpecComplete :=
  @VerifiedDiff.Spec.SlicedDiff.advance_complete

theorem sliced_spec_initial : VerifiedDiff.Statements.SlicedSpecInitial :=
  @VerifiedDiff.Spec.SlicedDiff.initial_complete

theorem sliced_start_refines : VerifiedDiff.Statements.SlicedStartRefines :=
  @VerifiedDiff.Refinement.sliced_start_refines

theorem sliced_terminal_refines : VerifiedDiff.Statements.SlicedTerminalRefines :=
  @VerifiedDiff.Refinement.sliced_terminal_refines

theorem sliced_outcome_refines : VerifiedDiff.Statements.SlicedOutcomeRefines :=
  @VerifiedDiff.Refinement.sliced_outcome_refines

theorem sliced_step_refines : VerifiedDiff.Statements.SlicedStepRefines :=
  @VerifiedDiff.Refinement.sliced_step_refines

theorem sliced_advance_loop_refines : VerifiedDiff.Statements.SlicedAdvanceLoopRefines :=
  @VerifiedDiff.Refinement.sliced_advance_loop_refines

theorem sliced_advance_refines : VerifiedDiff.Statements.SlicedAdvanceRefines :=
  @VerifiedDiff.Refinement.sliced_advance_refines

theorem sliced_output_refines : VerifiedDiff.Statements.SlicedOutputRefines :=
  @VerifiedDiff.Refinement.sliced_output_refines

theorem sliced_run_refines : VerifiedDiff.Statements.SlicedRunRefines :=
  @VerifiedDiff.Refinement.sliced_run_refines

theorem sliced_observe_refines : VerifiedDiff.Statements.SlicedObserveRefines :=
  @VerifiedDiff.Refinement.sliced_observe_refines

theorem sliced_advance_zero : VerifiedDiff.Statements.SlicedAdvanceZero :=
  @VerifiedDiff.Refinement.sliced_advance_zero

theorem sliced_advance_terminal : VerifiedDiff.Statements.SlicedAdvanceTerminal :=
  @VerifiedDiff.Refinement.sliced_advance_terminal

theorem sliced_start_success : VerifiedDiff.Statements.SlicedStartSuccess :=
  @VerifiedDiff.sliced_start_success

theorem sliced_start_rejects : VerifiedDiff.Statements.SlicedStartRejects :=
  @VerifiedDiff.sliced_start_rejects

theorem sliced_advance_progress : VerifiedDiff.Statements.SlicedAdvanceProgress :=
  @VerifiedDiff.sliced_advance_progress

theorem sliced_partitions_equivalent : VerifiedDiff.Statements.SlicedPartitionsEquivalent :=
  @VerifiedDiff.sliced_partitions_equivalent

theorem sliced_run_complete : VerifiedDiff.Statements.SlicedRunComplete :=
  @VerifiedDiff.sliced_run_complete

theorem sliced_start_observe : VerifiedDiff.Statements.SlicedStartObserve :=
  @VerifiedDiff.sliced_start_observe

theorem initialization_start_refines : VerifiedDiff.Statements.InitializationStartRefines :=
  @VerifiedDiff.Refinement.initialization_start_refines

theorem initialization_terminal_refines : VerifiedDiff.Statements.InitializationTerminalRefines :=
  @VerifiedDiff.Refinement.initialization_terminal_refines

theorem initialization_outcome_refines : VerifiedDiff.Statements.InitializationOutcomeRefines :=
  @VerifiedDiff.Refinement.initialization_outcome_refines

theorem initialization_step_refines : VerifiedDiff.Statements.InitializationStepRefines :=
  @VerifiedDiff.Refinement.initialization_step_refines

theorem initialization_loop_refines : VerifiedDiff.Statements.InitializationLoopRefines :=
  @VerifiedDiff.Refinement.initialization_loop_refines

theorem initialization_advance_refines : VerifiedDiff.Statements.InitializationAdvanceRefines :=
  @VerifiedDiff.Refinement.initialization_advance_refines

theorem initialization_run_refines : VerifiedDiff.Statements.InitializationRunRefines :=
  @VerifiedDiff.Refinement.initialization_run_refines

theorem initialization_observe_refines : VerifiedDiff.Statements.InitializationObserveRefines :=
  @VerifiedDiff.Refinement.initialization_observe_refines

theorem initialization_advance_zero : VerifiedDiff.Statements.InitializationAdvanceZero :=
  @VerifiedDiff.Refinement.initialization_advance_zero

theorem initialization_advance_terminal : VerifiedDiff.Statements.InitializationAdvanceTerminal :=
  @VerifiedDiff.Refinement.initialization_advance_terminal

theorem initialization_advance_progress : VerifiedDiff.Statements.InitializationAdvanceProgress :=
  @VerifiedDiff.initialization_advance_progress

theorem initialization_partitions_equivalent : VerifiedDiff.Statements.InitializationPartitionsEquivalent :=
  @VerifiedDiff.initialization_partitions_equivalent

theorem initialization_run_complete : VerifiedDiff.Statements.InitializationRunComplete :=
  @VerifiedDiff.initialization_run_complete

theorem initialization_start_success : VerifiedDiff.Statements.InitializationStartSuccess :=
  @VerifiedDiff.initialization_start_success

theorem fuel_settle_report : VerifiedDiff.Statements.FuelSettleReport :=
  @VerifiedDiff.Refinement.fuel_settle_report

theorem sliced_settlement_bridge : VerifiedDiff.Statements.SlicedSettlementBridge :=
  @VerifiedDiff.Refinement.sliced_settlement_bridge

theorem initialization_settlement_bridge : VerifiedDiff.Statements.InitializationSettlementBridge :=
  @VerifiedDiff.Refinement.initialization_settlement_bridge

theorem initialization_spec_rank_decreases : VerifiedDiff.Statements.InitializationSpecRankDecreases :=
  @VerifiedDiff.Spec.Initialization.rank_decreases

theorem initialization_spec_advance_bounded : VerifiedDiff.Statements.InitializationSpecBounded :=
  @VerifiedDiff.Spec.Initialization.advance_bounded

theorem initialization_spec_advance_progress : VerifiedDiff.Statements.InitializationSpecProgress :=
  @VerifiedDiff.Spec.Initialization.advance_progress

theorem initialization_spec_partitions_eq : VerifiedDiff.Statements.InitializationSpecPartitions :=
  @VerifiedDiff.Spec.Initialization.partitions_eq

theorem initialization_spec_advance_complete : VerifiedDiff.Statements.InitializationSpecComplete :=
  @VerifiedDiff.Spec.Initialization.advance_complete

theorem initialization_spec_accepts_success : VerifiedDiff.Statements.InitializationSpecSuccess :=
  @VerifiedDiff.Spec.Initialization.accepts_success

end VerifiedDiff.Contract
