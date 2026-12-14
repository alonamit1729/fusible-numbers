import Pilot
import Results

-- Display propositions and their actual transitive axiom dependencies.
#check Pilot.Digit.integer_test
#check Pilot.Digit.second_unit
#check Pilot.Digit.prefix_limit
#check Pilot.Digit.modelOrdered
#check Pilot.Digit.modelFloor
#check Pilot.modelObstruction
#check Pilot.equality_iff_closure
#check Pilot.modelExchange
#print axioms Pilot.Digit.integer_test
#print axioms Pilot.Digit.first_unit
#print axioms Pilot.Digit.second_unit
#print axioms Pilot.Digit.nine_eighths
#print axioms Pilot.Digit.seventeen_sixteenths
#print axioms Pilot.Digit.prefix_limit
#print axioms Pilot.Digit.modelOrdered
#print axioms Pilot.Digit.modelFloor
#print axioms Pilot.Digit.modelClosed
#print axioms Pilot.Digit.modelMinimal
#print axioms Pilot.modelObstruction
#print axioms Pilot.Exchange.noShift
#print axioms Pilot.Exchange.comparison
#print axioms Pilot.Exchange.path_length
#print axioms Pilot.Exchange.intervalExchange
#print axioms Pilot.equality_iff_closure
#print axioms Pilot.modelExchange
#check Pilot.Digit.predecessorCandidate
#print axioms Pilot.Digit.predecessorCandidate
#check Pilot.Digit.isolatedPredecessor
#print axioms Pilot.Digit.isolatedPredecessor
#check Pilot.Digit.limitSubtraction
#print axioms Pilot.Digit.limitSubtraction
#check Pilot.Digit.isolatedStep
#print axioms Pilot.Digit.isolatedStep
#check Pilot.Digit.translate_test
#print axioms Pilot.Digit.translate_test
#check Pilot.Digit.model_add_one
#print axioms Pilot.Digit.model_add_one
#check Pilot.Digit.mesh_iff
#print axioms Pilot.Digit.mesh_iff
#check Pilot.Digit.expansion
#print axioms Pilot.Digit.expansion
#check Pilot.Digit.arbitrary_test
#print axioms Pilot.Digit.arbitrary_test
#check Pilot.Digit.destinations
#print axioms Pilot.Digit.destinations
#check Pilot.Digit.safeStep
#print axioms Pilot.Digit.safeStep

#check Pilot.Digit.nested
#print axioms Pilot.Digit.nested

-- The actual target, including all terms in its definition.
#print Pilot.Fusible
#print Pilot.Exchange.Split
#print Pilot.HasGap
#print Pilot.Steps
#print Pilot.Prescribed
#print Pilot.Conjecture71
#print Pilot.ClosedUnderFusion
#check Pilot.Digit.sibling
#print axioms Pilot.Digit.sibling
#check Pilot.Digit.Succ.gap
#print axioms Pilot.Digit.Succ.gap
#check Pilot.Digit.Succ.halve
#print axioms Pilot.Digit.Succ.halve
#check Pilot.Digit.Gap.nextLimit
#print axioms Pilot.Digit.Gap.nextLimit
#check Pilot.Digit.Gap.exhaust
#print axioms Pilot.Digit.Gap.exhaust
#check Pilot.Digit.chain_formula
#print axioms Pilot.Digit.chain_formula
#check Pilot.Digit.model_dyadic
#print axioms Pilot.Digit.model_dyadic
#check Pilot.Digit.block_test
#print axioms Pilot.Digit.block_test
#check Pilot.Digit.Cell.affine
#print axioms Pilot.Digit.Cell.affine
#check Pilot.Digit.Cell.exists_cell
#print axioms Pilot.Digit.Cell.exists_cell
#check Pilot.Digit.Cell.unique
#print axioms Pilot.Digit.Cell.unique
#check Pilot.Digit.splitA
#print axioms Pilot.Digit.splitA
#check Pilot.Digit.model_subset_fusible
#print axioms Pilot.Digit.model_subset_fusible
#check Pilot.Digit.model_eq_iff_closure
#print axioms Pilot.Digit.model_eq_iff_closure
#check Pilot.Digit.modelBlocks
#print axioms Pilot.Digit.modelBlocks
#check Pilot.Digit.Cell.left_limit
#print axioms Pilot.Digit.Cell.left_limit
#check Pilot.Digit.Cell.transfer
#print axioms Pilot.Digit.Cell.transfer
#check Pilot.Digit.modelPrecision
#print axioms Pilot.Digit.modelPrecision
#check Pilot.Digit.Cell.fixed_data
#print axioms Pilot.Digit.Cell.fixed_data
#check Pilot.Digit.missing_cell
#print axioms Pilot.Digit.missing_cell
#check Pilot.Digit.concreteExchange
#print axioms Pilot.Digit.concreteExchange
#check Pilot.Digit.alternatives
#print axioms Pilot.Digit.alternatives
#check Pilot.fusibleOrdered
#print axioms Pilot.fusibleOrdered
#check Pilot.Steps.unique
#print axioms Pilot.Steps.unique
#check Pilot.chain_steps
#print axioms Pilot.chain_steps
#check Pilot.model_prescribed
#print axioms Pilot.model_prescribed
#check Pilot.conjecture_of_closure
#print axioms Pilot.conjecture_of_closure
#check Pilot.closure_of_conjecture
#print axioms Pilot.closure_of_conjecture
#check Pilot.conjecture_iff_closure
#print axioms Pilot.conjecture_iff_closure
#check Pilot.conjecture_iff_model
#print axioms Pilot.conjecture_iff_model
#check Pilot.obstruction_of_failure
#print axioms Pilot.obstruction_of_failure
#check Pilot.Digit.halve_deficit
#print axioms Pilot.Digit.halve_deficit
#check Pilot.Digit.exclude_first
#print axioms Pilot.Digit.exclude_first
#print Pilot.Digit.ModelStructure
#check Pilot.Digit.isolated_mesh
#print axioms Pilot.Digit.isolated_mesh
#check Pilot.Digit.round_near
#print axioms Pilot.Digit.round_near
#check Pilot.Digit.round_up_limit
#print axioms Pilot.Digit.round_up_limit
#check Pilot.Digit.limit_sub_bit
#print axioms Pilot.Digit.limit_sub_bit
#check Pilot.Digit.mesh_rounding
#print axioms Pilot.Digit.mesh_rounding
#check Pilot.Digit.model_structure
#print axioms Pilot.Digit.model_structure
#check Pilot.Digit.Cell.edge_support
#print axioms Pilot.Digit.Cell.edge_support
#check Pilot.Digit.Cell.edge_accept
#print axioms Pilot.Digit.Cell.edge_accept
#check Pilot.Digit.Cell.cap_sub_limit
#print axioms Pilot.Digit.Cell.cap_sub_limit
#print Pilot.Digit.SupportData
#print Pilot.Digit.Projection
#print Pilot.Digit.TransferData
#check Pilot.Digit.drop_coarse
#print axioms Pilot.Digit.drop_coarse
#check Pilot.Digit.keep_one_coarse
#print axioms Pilot.Digit.keep_one_coarse
#check Pilot.Digit.carry_dom
#print axioms Pilot.Digit.carry_dom
#check Pilot.Digit.trim_prefix
#print axioms Pilot.Digit.trim_prefix
#check Pilot.Digit.repay_bit
#print axioms Pilot.Digit.repay_bit
#check Pilot.Digit.middle_width
#print axioms Pilot.Digit.middle_width
#check Pilot.Digit.chain_output
#print axioms Pilot.Digit.chain_output
#check Pilot.Digit.cutoff
#print axioms Pilot.Digit.cutoff
#check Pilot.Digit.after_cutoff
#print axioms Pilot.Digit.after_cutoff
#check Pilot.Digit.Cell.closed_affine
#print axioms Pilot.Digit.Cell.closed_affine
#check Pilot.Digit.Cell.end_exists
#print axioms Pilot.Digit.Cell.end_exists
#check Pilot.Digit.Cell.limit_child
#print axioms Pilot.Digit.Cell.limit_child
#check Pilot.Digit.Cell.mesh_back
#print axioms Pilot.Digit.Cell.mesh_back
#check Pilot.Digit.Cell.support
#print axioms Pilot.Digit.Cell.support
#check Pilot.Digit.rounded_transfer
#print axioms Pilot.Digit.rounded_transfer
#check Pilot.Digit.projection
#print axioms Pilot.Digit.projection
#check Pilot.Digit.recover_at_limit
#print axioms Pilot.Digit.recover_at_limit
#check Pilot.Digit.limit_transfer
#print axioms Pilot.Digit.limit_transfer
#check Pilot.Digit.earlier_mesh
#print axioms Pilot.Digit.earlier_mesh
#check Pilot.Digit.Cell.nonwall_transfer
#print axioms Pilot.Digit.Cell.nonwall_transfer
#check Pilot.Digit.Projection.transfer
#print axioms Pilot.Digit.Projection.transfer
#check Pilot.projected_failure
#print axioms Pilot.projected_failure

-- Descent, unconditional closure, actual successor formulation.
#print Pilot.Digit.Pred
#print Pilot.Exchange.Earlier
#print Pilot.Digit.Anchor
#print Pilot.Digit.Restrictions
#print Pilot.Digit.Midpoint
#print Pilot.Digit.PathBound
#print Pilot.Digit.Descent
#print Pilot.conjecture71
#check (Pilot.conjecture71 : Pilot.Conjecture71)
#check Pilot.Digit.Projection.rules
#print axioms Pilot.Digit.Projection.rules
#check Pilot.Digit.Projection.midpoint
#print axioms Pilot.Digit.Projection.midpoint
#check Pilot.Digit.Projection.start
#print axioms Pilot.Digit.Projection.start
#check Pilot.Digit.midpoint_no_wall
#print axioms Pilot.Digit.midpoint_no_wall
#check Pilot.Digit.Descent.nonwall
#print axioms Pilot.Digit.Descent.nonwall
#check Pilot.Digit.Cell.pull
#print axioms Pilot.Digit.Cell.pull
#check Pilot.Digit.Descent.lift_rules
#print axioms Pilot.Digit.Descent.lift_rules
#check Pilot.Digit.Cell.limit_forward
#print axioms Pilot.Digit.Cell.limit_forward
#check Pilot.Digit.Descent.mid_step
#print axioms Pilot.Digit.Descent.mid_step
#check Pilot.Digit.PathBound.forward
#print axioms Pilot.Digit.PathBound.forward
#check Pilot.Digit.Descent.step
#print axioms Pilot.Digit.Descent.step
#check Pilot.Digit.Descent.terminal_shape
#print axioms Pilot.Digit.Descent.terminal_shape
#check Pilot.Digit.terminal_positive
#print axioms Pilot.Digit.terminal_positive
#check Pilot.Digit.Descent.terminal
#print axioms Pilot.Digit.Descent.terminal
#check Pilot.Digit.Descent.impossible
#print axioms Pilot.Digit.Descent.impossible
#check Pilot.modelClosure
#print axioms Pilot.modelClosure
#check Pilot.model_eq_fusible
#print axioms Pilot.model_eq_fusible
#check Pilot.conjecture71
#print axioms Pilot.conjecture71
#check Pilot.fusible_gap_and_steps
#print axioms Pilot.fusible_gap_and_steps
#check Pilot.sectionSeven
#print axioms Pilot.sectionSeven

#print ENX.Tree
#print ENX.F
#print ENX.Next
#print ENX.s
#print ENX.width
#print ENX.ell
#print ENX.Statement
#print ENX.every_fusible_is_meek
#check ENX.strict_distance
#print axioms ENX.strict_distance
#check ENX.tree_iff
#print axioms ENX.tree_iff
#check ENX.next_spec
#print axioms ENX.next_spec
#check ENX.steps_iter
#print axioms ENX.steps_iter
#check ENX.gap
#print axioms ENX.gap
#check ENX.endpoints
#print axioms ENX.endpoints
#check ENX.statement_iff
#print axioms ENX.statement_iff
#check ENX.every_fusible_is_meek
#print axioms ENX.every_fusible_is_meek

#print Pilot.Allowed
#print Pilot.Meek
#check Pilot.meek_fusible
#print axioms Pilot.meek_fusible
#check Pilot.equality_by_initial_segment
#print axioms Pilot.equality_by_initial_segment
#check Pilot.model_eq_meek
#print axioms Pilot.model_eq_meek
#check Pilot.every_fusible_is_meek
#print axioms Pilot.every_fusible_is_meek
#check Pilot.internal_meek
#print axioms Pilot.internal_meek

-- Unified article: integer tail gaps, canonical height and interpolation.
#check ENX.largest_gap
#check ENX.tail_half
#check ENX.maximum_height
#check ENX.height_interval
#check ENX.intermediate_heights
#print axioms Pilot.Digit.gap_ones
#print axioms Pilot.Digit.Gap.grid
#print axioms Pilot.Digit.Gap.next_integer
#print axioms Pilot.Digit.Gap.tail
#print axioms ENX.spacing_eq
#print axioms ENX.tail_half
#print axioms ENX.largest_gap
#print axioms ENX.tree_bounds
#print axioms ENX.tree_raise
#print axioms ENX.height_upper
#print axioms ENX.height_step
#print axioms ENX.canonical_exists
#print axioms ENX.maximum_height
#print axioms ENX.top_strip
#print axioms ENX.adjust
#print axioms ENX.interpolate
#print axioms ENX.height_interval
#print axioms ENX.intermediate_heights
#check ENX.representation_heights
#print axioms ENX.canonical_prescribed
#print axioms ENX.representation_heights

-- Executable algorithms of Section 15 and explicit operation counts
#check ENX.Scan.member_iff
#check ENX.Scan.successors
#check ENX.Scan.strict_budget
#check ENX.Scan.weak_budget
#print axioms ENX.Scan.whole_ok
#print axioms ENX.Scan.Info.status
#print axioms ENX.Scan.Info.pred
#print axioms ENX.Scan.carry_ok
#print axioms ENX.Scan.push_ok
#print axioms ENX.Scan.request_ok
#print axioms ENX.Scan.exec_ok
#print axioms ENX.Scan.append_ok
#print axioms ENX.Scan.Window.advance
#print axioms ENX.Scan.scan_ok
#print axioms ENX.Scan.Window.exhausted
#print axioms ENX.Scan.Window.weak
#print axioms ENX.Scan.Window.strict
#print axioms ENX.Scan.wide_unit
#print axioms ENX.Scan.weakGrid_ok
#print axioms ENX.Scan.den_power
#print axioms ENX.Scan.member_iff
#print axioms ENX.Scan.live_lt
#print axioms ENX.Scan.strict_ok
#print axioms ENX.Scan.weak_ok
#print axioms ENX.Scan.successors
#print axioms ENX.Scan.precision_le
#print axioms ENX.Scan.stop_iff
#print axioms ENX.Scan.top_le_output
#print axioms ENX.Scan.visits_le
#print axioms ENX.Scan.work_le
#print axioms ENX.Scan.budget_le
#print axioms ENX.Scan.strict_budget
#print axioms ENX.Scan.weak_budget
#check ENX.Cuts.exact_cut
#print axioms ENX.Cuts.Code.plus_fits
#print axioms ENX.Cuts.Code.translate
#print axioms ENX.Cuts.Code.above
#print axioms ENX.Cuts.Code.difference
#print axioms ENX.Cuts.Code.trichotomy
#print axioms ENX.Cuts.Code.irrefl
#print axioms ENX.Cuts.Chart.tail
#print axioms ENX.Cuts.piece_exists
#print axioms ENX.Cuts.piece_order
#print axioms ENX.Cuts.assemble
#print axioms ENX.Cuts.charts
#print axioms ENX.Cuts.final_segment
#print axioms ENX.Cuts.exact_cut

-- Inverse-gap upper bound, including the well-founded ordinal descent
#check ENX.integer_chain
#check ENX.Ord.visit
#check ENX.Ord.F_successor
#check ENX.Ord.F_limit
#check ENX.Rank.profile
#check ENX.hardy_upper
#check ENX.inverse_gap_upper
#print ENX.Ord.down
#print ENX.Ord.tick
#print ENX.Ord.H
#print ENX.Ord.F
#print ENX.Ord.Feps
#print ENX.Ord.tower
#print axioms ENX.read_chain
#print axioms ENX.integer_chain
#print axioms ENX.Ord.trans
#print axioms ENX.Ord.tri
#print axioms ENX.Ord.accessible
#print axioms ENX.Ord.wf
#print axioms ENX.Ord.down_sub
#print axioms ENX.Ord.inc_pred
#print axioms ENX.Ord.skip
#print axioms ENX.Ord.no_skip
#print axioms ENX.Ord.H_step
#print axioms ENX.Ord.H_zero
#print axioms ENX.Ord.H_ge
#print axioms ENX.Ord.Trace.sound
#print axioms ENX.Ord.visit
#print axioms ENX.Ord.visit_value
#print axioms ENX.Ord.suffix
#print axioms ENX.Ord.copies
#print axioms ENX.Ord.F_zero
#print axioms ENX.Ord.F_successor
#print axioms ENX.Ord.F_limit
#print axioms ENX.Ord.F_two
#print axioms ENX.Ord.H_mono
#print axioms ENX.Ord.tower_mono
#print axioms ENX.Rank.State.advance
#print axioms ENX.Rank.sound
#print axioms ENX.Rank.decreasing
#print axioms ENX.Rank.extend_ok
#print axioms ENX.Rank.profile
#print axioms ENX.Rank.half
#print axioms ENX.Ord.pad_ok
#print axioms ENX.Ord.reserve_ok
#print axioms ENX.Ord.reserve_norm
#print axioms ENX.Ord.reserve_cmp
#print axioms ENX.Ord.reserve_value
#print axioms ENX.Ord.charge
#print axioms ENX.first_target
#print axioms ENX.chain_bound
#print axioms ENX.hardy_upper
#print axioms ENX.inverse_gap_upper
#check ENX.Cuts.integer_cut
#check ENX.Ord.fast_zero
#check ENX.Ord.fast_succ
#check ENX.Ord.fast_limit
#check ENX.Ord.fast_eq
#check ENX.largest_gap_upper
#print ENX.Ord.fast
#print ENX.Ord.diagonal
#print axioms ENX.Cuts.Table.valid
#print axioms ENX.Cuts.Table.unpack
#print axioms ENX.Cuts.Table.compare
#print axioms ENX.Cuts.Table.transport
#print axioms ENX.Cuts.tables
#print axioms ENX.Cuts.integer_cut
#print axioms ENX.Ord.fast_zero
#print axioms ENX.Ord.succ_spec
#print axioms ENX.Ord.fast_succ
#print axioms ENX.Ord.fast_limit
#print axioms ENX.Ord.fast_eq
#print axioms ENX.largest_gap_upper
#check ENX.Search.Run.unique
#print axioms ENX.Search.Run.unique
#check ENX.Search.reset_pred
#print axioms ENX.Search.reset_pred
#check ENX.Search.reset_info
#print axioms ENX.Search.reset_info
#check ENX.Search.half_witness
#print axioms ENX.Search.half_witness
#check ENX.Search.second_witness
#print axioms ENX.Search.second_witness
#check ENX.Search.Inv.advance
#print axioms ENX.Search.Inv.advance
#check ENX.Search.Run.correct
#print axioms ENX.Search.Run.correct
#check ENX.Search.mesh_answer
#print axioms ENX.Search.mesh_answer
#check ENX.Search.mesh_reset
#print axioms ENX.Search.mesh_reset
#check ENX.Search.credit_sum
#print axioms ENX.Search.credit_sum
#check ENX.Search.loop_budget
#print axioms ENX.Search.loop_budget
#check ENX.Search.weak_bound
#print axioms ENX.Search.weak_bound
#check ENX.Search.dyadic_calls
#print axioms ENX.Search.dyadic_calls
#check ENX.Search.integer_calls
#print axioms ENX.Search.integer_calls
#check ENX.Search.binary_calls
#print axioms ENX.Search.binary_calls
#check ENX.Search.strict_halts
#print axioms ENX.Search.strict_halts
#check ENX.Search.Run.copy
#print axioms ENX.Search.Run.copy
#check ENX.Search.nondyadic_runs
#print axioms ENX.Search.nondyadic_runs
#check ENX.Search.searches
#print axioms ENX.Search.searches
#check ENX.Search.Memo.unique
#print axioms ENX.Search.Memo.unique
#check ENX.Search.Ext.fewer
#print axioms ENX.Search.Ext.fewer
#check ENX.Search.paid_loop
#print axioms ENX.Search.paid_loop
#check ENX.Search.paid_call
#print axioms ENX.Search.paid_call
#check ENX.Search.memo_calls
#print axioms ENX.Search.memo_calls
#check ENX.Recursive.Width.unique
#print axioms ENX.Recursive.Width.unique
#check ENX.Recursive.small
#print axioms ENX.Recursive.small
#check ENX.Recursive.fixed_eq
#print axioms ENX.Recursive.fixed_eq
#check ENX.Recursive.stays
#print axioms ENX.Recursive.stays
#check ENX.Recursive.commute
#print axioms ENX.Recursive.commute
#check ENX.Recursive.corrected
#print axioms ENX.Recursive.corrected
#check ENX.Recursive.Eval.correct
#print axioms ENX.Recursive.Eval.correct
#check ENX.Recursive.total
#print axioms ENX.Recursive.total
#check ENX.Recursive.recursive_iff
#print axioms ENX.Recursive.recursive_iff
#check ENX.Search.Reach.ready
#print axioms ENX.Search.Reach.ready
#check ENX.Search.Reach.range
#print axioms ENX.Search.Reach.range
#check ENX.Search.size
#print axioms ENX.Search.size
#check ENX.Search.register_size
#print axioms ENX.Search.register_size
#check ENX.Search.cached_return
#print axioms ENX.Search.cached_return
#check ENX.Pay.lower
#print axioms ENX.Pay.lower
#check ENX.Pay.sequence
#print axioms ENX.Pay.sequence
#check ENX.Pay.normal
#print axioms ENX.Pay.normal
#check ENX.Pay.small
#print axioms ENX.Pay.small
#check ENX.Pay.child
#print axioms ENX.Pay.child
#check ENX.Pay.phase
#print axioms ENX.Pay.phase
#check ENX.Pay.restart
#print axioms ENX.Pay.restart
#check ENX.Search.Run.mesh
#print axioms ENX.Search.Run.mesh
#check ENX.Search.Run.precision
#print axioms ENX.Search.Run.precision
#check ENX.Search.root_mesh
#print axioms ENX.Search.root_mesh
#check ENX.Search.query_grid
#print axioms ENX.Search.query_grid
#check ENX.Search.scaled_bit
#print axioms ENX.Search.scaled_bit
#check ENX.Search.separation
#print axioms ENX.Search.separation
#check ENX.Search.first_cap
#print axioms ENX.Search.first_cap
#check ENX.Search.second_cap
#print axioms ENX.Search.second_cap
#check ENX.Search.Cap.down
#print axioms ENX.Search.Cap.down
#check ENX.Search.Live.first
#print axioms ENX.Search.Live.first
#check ENX.Search.Live.second
#print axioms ENX.Search.Live.second
#check ENX.Search.Live.again
#print axioms ENX.Search.Live.again
#check ENX.Search.Live.compose
#print axioms ENX.Search.Live.compose
#check ENX.Search.Run.bill
#print axioms ENX.Search.Run.bill
#check ENX.Search.roof_bounds
#print axioms ENX.Search.roof_bounds
#check ENX.Search.initial_cap
#print axioms ENX.Search.initial_cap
#check ENX.Search.uniform
#print axioms ENX.Search.uniform
#check ENX.Search.strict_calls
#print axioms ENX.Search.strict_calls
#check ENX.Search.paper_bound
#print axioms ENX.Search.paper_bound
#check ENX.Scan.residue_le
#print axioms ENX.Scan.residue_le
#check ENX.Scan.seed_ok
#print axioms ENX.Scan.seed_ok
#check ENX.Scan.Scaled.test
#print axioms ENX.Scan.Scaled.test
#check ENX.Scan.Match.next
#print axioms ENX.Scan.Match.next
#check ENX.Scan.divide_ok
#print axioms ENX.Scan.divide_ok
#check ENX.Scan.num_bits
#print axioms ENX.Scan.num_bits
#check ENX.Scan.binaryGrid_eq
#print axioms ENX.Scan.binaryGrid_eq
#check ENX.Scan.binaryMember_iff
#print axioms ENX.Scan.binaryMember_iff
#check ENX.Scan.strict_stop
#print axioms ENX.Scan.strict_stop
#check ENX.Scan.binaryStrict_eq
#print axioms ENX.Scan.binaryStrict_eq
#check ENX.Scan.binaryWeak_eq
#print axioms ENX.Scan.binaryWeak_eq
#check ENX.Scan.registers
#print axioms ENX.Scan.registers
#check ENX.Scan.Flat.Ref.extend
#print axioms ENX.Scan.Flat.Ref.extend
#check ENX.Scan.Flat.chase_ok
#print axioms ENX.Scan.Flat.chase_ok
#check ENX.Scan.Flat.order_ok
#print axioms ENX.Scan.Flat.order_ok
#check ENX.Scan.Flat.put_ok
#print axioms ENX.Scan.Flat.put_ok
#check ENX.Scan.Flat.add_ok
#print axioms ENX.Scan.Flat.add_ok
#check ENX.Scan.Flat.init_ok
#print axioms ENX.Scan.Flat.init_ok
#check ENX.Scan.Flat.Tracks.next
#print axioms ENX.Scan.Flat.Tracks.next
#check ENX.Scan.Flat.run_ok
#print axioms ENX.Scan.Flat.run_ok
#check ENX.Scan.Flat.hops_eq
#print axioms ENX.Scan.Flat.hops_eq
#check ENX.Scan.Flat.meter_eq
#print axioms ENX.Scan.Flat.meter_eq
#check ENX.Scan.Flat.resources
#print axioms ENX.Scan.Flat.resources
#check ENX.Scan.Flat.halt
#print axioms ENX.Scan.Flat.halt
#check ENX.Scan.Flat.grid_eq
#print axioms ENX.Scan.Flat.grid_eq
#check ENX.Scan.Flat.next_eq
#print axioms ENX.Scan.Flat.next_eq
#check ENX.Scan.Flat.flat_algorithms
#print axioms ENX.Scan.Flat.flat_algorithms
#check ENX.Scan.Flat.output_bounds
#print axioms ENX.Scan.Flat.output_bounds
#check ENX.Scan.Flat.seek_ok
#print axioms ENX.Scan.Flat.seek_ok
#check ENX.Scan.Flat.fetch_ok
#print axioms ENX.Scan.Flat.fetch_ok
#check ENX.Scan.Flat.write_ok
#print axioms ENX.Scan.Flat.write_ok
#check ENX.Scan.Flat.writes_eq
#print axioms ENX.Scan.Flat.writes_eq
#check ENX.Scan.Flat.allocation
#print axioms ENX.Scan.Flat.allocation
#check ENX.Scan.Flat.chase_le
#print axioms ENX.Scan.Flat.chase_le
#check ENX.Scan.Flat.probes_le
#print axioms ENX.Scan.Flat.probes_le
#check ENX.Scan.Flat.addReads_le
#print axioms ENX.Scan.Flat.addReads_le
#check ENX.Scan.Flat.stepReads_le
#print axioms ENX.Scan.Flat.stepReads_le
#check ENX.Scan.Flat.reads_le
#print axioms ENX.Scan.Flat.reads_le
#check ENX.Scan.Flat.visits_le
#print axioms ENX.Scan.Flat.visits_le
#check ENX.Binary.sub_spec
#print axioms ENX.Binary.sub_spec
#check ENX.Binary.compare_sub
#print axioms ENX.Binary.compare_sub
#check ENX.Binary.div_spec
#print axioms ENX.Binary.div_spec
#check ENX.Binary.divide_ok
#print axioms ENX.Binary.divide_ok
#check ENX.Binary.euclid_le
#print axioms ENX.Binary.euclid_le
#check ENX.Binary.half_two
#print axioms ENX.Binary.half_two
#check ENX.Binary.euclid_ok
#print axioms ENX.Binary.euclid_ok
#check ENX.Binary.reduce_ok
#print axioms ENX.Binary.reduce_ok
#check ENX.Scan.Flat.setup_ok
#print axioms ENX.Scan.Flat.setup_ok
#check ENX.Scan.Flat.emit_ok
#print axioms ENX.Scan.Flat.emit_ok
#check ENX.Scan.Flat.addr_lt
#print axioms ENX.Scan.Flat.addr_lt
#check ENX.Scan.Flat.safe_fields
#print axioms ENX.Scan.Flat.safe_fields
#check ENX.Scan.Flat.row_bits
#print axioms ENX.Scan.Flat.row_bits
#check ENX.Scan.Flat.dec_ok
#print axioms ENX.Scan.Flat.dec_ok
#check ENX.Scan.Flat.update_ok
#print axioms ENX.Scan.Flat.update_ok
#check ENX.Scan.Flat.drive_ok
#print axioms ENX.Scan.Flat.drive_ok
#check ENX.Scan.Flat.Input.floor
#print axioms ENX.Scan.Flat.Input.floor
#check ENX.Scan.Flat.Input.start
#print axioms ENX.Scan.Flat.Input.start
#check ENX.Scan.Flat.strict_drive
#print axioms ENX.Scan.Flat.strict_drive
#check ENX.Scan.Flat.Ticket.correct
#print axioms ENX.Scan.Flat.Ticket.correct
#check ENX.Scan.Flat.askStrict_eq
#print axioms ENX.Scan.Flat.askStrict_eq
#check ENX.Scan.Flat.arithmetic_le
#print axioms ENX.Scan.Flat.arithmetic_le
#check ENX.Scan.Flat.finish_ok
#print axioms ENX.Scan.Flat.finish_ok
#check ENX.Scan.Flat.strict_ticket
#print axioms ENX.Scan.Flat.strict_ticket
#check ENX.Scan.Flat.integer_test
#print axioms ENX.Scan.Flat.integer_test
#check ENX.Scan.Flat.grid_ticket
#print axioms ENX.Scan.Flat.grid_ticket
#check ENX.Scan.Flat.zeros
#print axioms ENX.Scan.Flat.zeros
#check ENX.Scan.Flat.ask_spec
#print axioms ENX.Scan.Flat.ask_spec
#check ENX.Scan.Flat.membership_answer
#print axioms ENX.Scan.Flat.membership_answer
#check ENX.Scan.Flat.answers
#print axioms ENX.Scan.Flat.answers
#check ENX.Scan.Flat.lengths
#print axioms ENX.Scan.Flat.lengths
#check ENX.Scan.Flat.signed_ok
#print axioms ENX.Scan.Flat.signed_ok
#check ENX.Scan.Flat.parse_ok
#print axioms ENX.Scan.Flat.parse_ok
#check ENX.Scan.Flat.query_eq
#print axioms ENX.Scan.Flat.query_eq
#check ENX.Scan.Flat.all_queries
#print axioms ENX.Scan.Flat.all_queries
#check ENX.Scan.Flat.red_mono
#print axioms ENX.Scan.Flat.red_mono
#check ENX.Scan.Flat.start_mono
#print axioms ENX.Scan.Flat.start_mono
#check ENX.Scan.Flat.arith_mono
#print axioms ENX.Scan.Flat.arith_mono
#check ENX.Scan.Flat.bill_mono
#print axioms ENX.Scan.Flat.bill_mono
#check ENX.Scan.Flat.trace_bound
#print axioms ENX.Scan.Flat.trace_bound
#check ENX.Scan.Flat.width_ok
#print axioms ENX.Scan.Flat.width_ok
#check ENX.Scan.Flat.size_le
#print axioms ENX.Scan.Flat.size_le
#check ENX.Scan.Flat.bit_bound
#print axioms ENX.Scan.Flat.bit_bound
#check ENX.Scan.Flat.degree_six
#print axioms ENX.Scan.Flat.degree_six
#check ENX.Scan.Flat.poly_mono
#print axioms ENX.Scan.Flat.poly_mono
#check ENX.Scan.Flat.binary_algorithms
#print axioms ENX.Scan.Flat.binary_algorithms
#check ENX.Search.Priced.unique
#print axioms ENX.Search.Priced.unique
#check ENX.Search.Priced.erase
#print axioms ENX.Search.Priced.erase
#check ENX.Search.Memo.annotate
#print axioms ENX.Search.Memo.annotate
#check ENX.Search.Priced.reachable
#print axioms ENX.Search.Priced.reachable
#check ENX.Search.Priced.source
#print axioms ENX.Search.Priced.source
#check ENX.Search.grid_data
#print axioms ENX.Search.grid_data
#check ENX.Search.call_index
#print axioms ENX.Search.call_index
#check ENX.Search.cache_word
#print axioms ENX.Search.cache_word
#check ENX.Search.memo_arithmetic
#print axioms ENX.Search.memo_arithmetic
#check ENX.Stretch.edge
#print axioms ENX.Stretch.edge
#check ENX.Stretch.double_edge
#print axioms ENX.Stretch.double_edge
#check ENX.Stretch.wall_double
#print axioms ENX.Stretch.wall_double
#check ENX.Stretch.up
#print axioms ENX.Stretch.up
#check ENX.Stretch.spend
#print axioms ENX.Stretch.spend
#check ENX.Stretch.fuel_ge
#print axioms ENX.Stretch.fuel_ge
#check ENX.Stretch.fresh
#print axioms ENX.Stretch.fresh
#check ENX.Stretch.bit_mul
#print axioms ENX.Stretch.bit_mul
#check ENX.Stretch.Copy.point
#print axioms ENX.Stretch.Copy.point
#check ENX.Stretch.shrinkWide
#print axioms ENX.Stretch.shrinkWide
#check ENX.Stretch.Copy.child
#print axioms ENX.Stretch.Copy.child
#check ENX.Stretch.Rich.site
#print axioms ENX.Stretch.Rich.site
#check ENX.Stretch.Last.valid
#print axioms ENX.Stretch.Last.valid
#check ENX.Stretch.Last.ne
#print axioms ENX.Stretch.Last.ne
#check ENX.Stretch.Last.inc_false
#print axioms ENX.Stretch.Last.inc_false
#check ENX.Stretch.Last.lower
#print axioms ENX.Stretch.Last.lower
#check ENX.Stretch.Funded.skip
#print axioms ENX.Stretch.Funded.skip
#check ENX.Stretch.Funded.step
#print axioms ENX.Stretch.Funded.step
#check ENX.Stretch.Funded.lim
#print axioms ENX.Stretch.Funded.lim
#check ENX.Stretch.Rule.comp
#print axioms ENX.Stretch.Rule.comp
#check ENX.Stretch.Context.id
#print axioms ENX.Stretch.Context.id
#check ENX.Stretch.Context.top
#print axioms ENX.Stretch.Context.top
#check ENX.Stretch.Context.restrict
#print axioms ENX.Stretch.Context.restrict
#check ENX.Stretch.put_top
#print axioms ENX.Stretch.put_top
#check ENX.Stretch.put_zero
#print axioms ENX.Stretch.put_zero
#check ENX.Stretch.put_small
#print axioms ENX.Stretch.put_small
#check ENX.Stretch.put_rule
#print axioms ENX.Stretch.put_rule
#check ENX.Stretch.Context.prepend
#print axioms ENX.Stretch.Context.prepend
#check ENX.Stretch.Copy.site
#print axioms ENX.Stretch.Copy.site
#check ENX.Stretch.Base.move
#print axioms ENX.Stretch.Base.move
#check ENX.Stretch.Copy.bridge
#print axioms ENX.Stretch.Copy.bridge
#check ENX.Stretch.Copy.inside
#print axioms ENX.Stretch.Copy.inside
#check ENX.Stretch.many
#print axioms ENX.Stretch.many
#check ENX.Stretch.Rich.build
#print axioms ENX.Stretch.Rich.build
#check ENX.Stretch.Rich.wall
#print axioms ENX.Stretch.Rich.wall
#check ENX.Stretch.Rich.narrow
#print axioms ENX.Stretch.Rich.narrow
#check ENX.Stretch.initial
#print axioms ENX.Stretch.initial
#check ENX.Stretch.first
#print axioms ENX.Stretch.first
#check ENX.Stretch.towers
#print axioms ENX.Stretch.towers
#check ENX.Stretch.room_nat
#print axioms ENX.Stretch.room_nat
#check ENX.Stretch.fast_lower
#print axioms ENX.Stretch.fast_lower
#check ENX.Stretch.height_lower
#print axioms ENX.Stretch.height_lower
#check ENX.Stretch.reciprocal
#print axioms ENX.Stretch.reciprocal
#check ENX.Stretch.diag_mono
#print axioms ENX.Stretch.diag_mono
#check ENX.inverse_gap_lower
#print axioms ENX.inverse_gap_lower
#check ENX.largest_gap_bounds
#print axioms ENX.largest_gap_bounds
#check ENX.paper_gap_bounds
#print axioms ENX.paper_gap_bounds
#check ENX.Scan.Flat.Counted.fetch_eq
#print axioms ENX.Scan.Flat.Counted.fetch_eq
#check ENX.Scan.Flat.Counted.follow_eq
#print axioms ENX.Scan.Flat.Counted.follow_eq
#check ENX.Scan.Flat.Counted.plan_eq
#print axioms ENX.Scan.Flat.Counted.plan_eq
#check ENX.Scan.Flat.Counted.push_eq
#print axioms ENX.Scan.Flat.Counted.push_eq
#check ENX.Scan.Flat.Counted.append_eq
#print axioms ENX.Scan.Flat.Counted.append_eq
#check ENX.Scan.Flat.Counted.start_eq
#print axioms ENX.Scan.Flat.Counted.start_eq
#check ENX.Scan.Flat.Counted.pack_eq
#print axioms ENX.Scan.Flat.Counted.pack_eq
#check ENX.Scan.Flat.Counted.tick_eq
#print axioms ENX.Scan.Flat.Counted.tick_eq
#check ENX.Scan.Flat.Counted.scan_eq
#print axioms ENX.Scan.Flat.Counted.scan_eq
#check ENX.Scan.Flat.Counted.scan_spec
#print axioms ENX.Scan.Flat.Counted.scan_spec
#check ENX.Scan.Flat.Counted.stop_iff
#print axioms ENX.Scan.Flat.Counted.stop_iff
#check ENX.Scan.Flat.Counted.strict_eq
#print axioms ENX.Scan.Flat.Counted.strict_eq
#check ENX.Scan.Flat.Counted.grid_eq
#print axioms ENX.Scan.Flat.Counted.grid_eq
#check ENX.Scan.Flat.Counted.solve_eq
#print axioms ENX.Scan.Flat.Counted.solve_eq
#check ENX.Scan.Flat.Counted.execute_eq
#print axioms ENX.Scan.Flat.Counted.execute_eq
#check ENX.Scan.Flat.Counted.algorithms
#print axioms ENX.Scan.Flat.Counted.algorithms
#check ENX.Search.reset_step
#print axioms ENX.Search.reset_step
#check ENX.Search.scratch_mesh
#print axioms ENX.Search.scratch_mesh
#check ENX.Search.scratch_size
#print axioms ENX.Search.scratch_size
#check ENX.Search.call_scale
#print axioms ENX.Search.call_scale
#check ENX.Search.word_room
#print axioms ENX.Search.word_room
#check ENX.Search.scratch_small
#print axioms ENX.Search.scratch_small
#check ENX.Search.product_room
#print axioms ENX.Search.product_room
#check ENX.Search.raw_sum_room
#print axioms ENX.Search.raw_sum_room
#check ENX.Search.memo_words
#print axioms ENX.Search.memo_words
#check ENX.Sharing.Uses.keep
#print axioms ENX.Sharing.Uses.keep
#check ENX.Sharing.Uses.tree
#print axioms ENX.Sharing.Uses.tree
#check ENX.Sharing.Uses.mesh
#print axioms ENX.Sharing.Uses.mesh
#check ENX.Sharing.Uses.isolated
#print axioms ENX.Sharing.Uses.isolated
#check ENX.Sharing.Holds.keep
#print axioms ENX.Sharing.Holds.keep
#check ENX.Sharing.raised_fits
#print axioms ENX.Sharing.raised_fits
#check ENX.Sharing.insertGate
#print axioms ENX.Sharing.insertGate
#check ENX.Sharing.Uses.raiseOne
#print axioms ENX.Sharing.Uses.raiseOne
#check ENX.Sharing.Uses.successors
#print axioms ENX.Sharing.Uses.successors
#check ENX.Sharing.Build.mono
#print axioms ENX.Sharing.Build.mono
#check ENX.Sharing.Build.thenDo
#print axioms ENX.Sharing.Build.thenDo
#check ENX.Sharing.Holds.fusion
#print axioms ENX.Sharing.Holds.fusion
#check ENX.Sharing.Holds.wall
#print axioms ENX.Sharing.Holds.wall
#check ENX.Sharing.single
#print axioms ENX.Sharing.single
#check ENX.Sharing.isolated_back
#print axioms ENX.Sharing.isolated_back
#check ENX.Sharing.Back.extend
#print axioms ENX.Sharing.Back.extend
#check ENX.Sharing.Back.initial
#print axioms ENX.Sharing.Back.initial
#check ENX.Sharing.Back.finish
#print axioms ENX.Sharing.Back.finish
#check ENX.Sharing.tail_le
#print axioms ENX.Sharing.tail_le
#check ENX.Sharing.shifted
#print axioms ENX.Sharing.shifted
#check ENX.Sharing.Back.limitStep
#print axioms ENX.Sharing.Back.limitStep
#check ENX.Sharing.Back.isolatedStep
#print axioms ENX.Sharing.Back.isolatedStep
#check ENX.Sharing.Back.lastStep
#print axioms ENX.Sharing.Back.lastStep
#check ENX.Sharing.Ready.keep
#print axioms ENX.Sharing.Ready.keep
#check ENX.Sharing.Ready.holds
#print axioms ENX.Sharing.Ready.holds
#check ENX.Sharing.Ready.par
#print axioms ENX.Sharing.Ready.par
#check ENX.Sharing.Ready.live
#print axioms ENX.Sharing.Ready.live
#check ENX.Sharing.whole_ready
#print axioms ENX.Sharing.whole_ready
#check ENX.Sharing.carry_ready
#print axioms ENX.Sharing.carry_ready
#check ENX.Sharing.doPlan
#print axioms ENX.Sharing.doPlan
#check ENX.Sharing.complete
#print axioms ENX.Sharing.complete
#check ENX.Sharing.works
#print axioms ENX.Sharing.works
#check ENX.Sharing.shared_prefix
#print axioms ENX.Sharing.shared_prefix
#check ENX.Sharing.shared_representation
#print axioms ENX.Sharing.shared_representation
#check ENX.Sharing.Exec.zero
#print axioms ENX.Sharing.Exec.zero
#check ENX.Sharing.Exec.size
#print axioms ENX.Sharing.Exec.size
#check ENX.Sharing.Exec.bounds
#print axioms ENX.Sharing.Exec.bounds
#check ENX.Sharing.compile
#print axioms ENX.Sharing.compile
#check ENX.Sharing.Exec.translate
#print axioms ENX.Sharing.Exec.translate
#check ENX.Sharing.allowance_eq
#print axioms ENX.Sharing.allowance_eq
#check ENX.Sharing.shared_code
#print axioms ENX.Sharing.shared_code
#check ENX.Sharing.small_program
#print axioms ENX.Sharing.small_program
#check ENX.Sharing.Uses.direct
#print axioms ENX.Sharing.Uses.direct
#check ENX.Sharing.prepare
#print axioms ENX.Sharing.prepare
#check ENX.Sharing.Exec.budget
#print axioms ENX.Sharing.Exec.budget
#check ENX.Sharing.Exec.tradeoff
#print axioms ENX.Sharing.Exec.tradeoff
#check ENX.Sharing.zig_step
#print axioms ENX.Sharing.zig_step
#check ENX.Sharing.zig_code
#print axioms ENX.Sharing.zig_code
#check ENX.Sharing.zig_mesh
#print axioms ENX.Sharing.zig_mesh
#check ENX.Sharing.zig_off
#print axioms ENX.Sharing.zig_off
#check ENX.Sharing.zig_optimal
#print axioms ENX.Sharing.zig_optimal
#check ENX.Sharing.separation
#print axioms ENX.Sharing.separation
#check ENX.Sharing.cap_step
#print axioms ENX.Sharing.cap_step
#check ENX.Sharing.cap_le
#print axioms ENX.Sharing.cap_le
#check ENX.Sharing.Exec.envelope
#print axioms ENX.Sharing.Exec.envelope
#check ENX.Sharing.Exec.frontier
#print axioms ENX.Sharing.Exec.frontier
#check ENX.Sharing.Exec.halves
#print axioms ENX.Sharing.Exec.halves
#check ENX.Sharing.sharp_cap
#print axioms ENX.Sharing.sharp_cap
#check ENX.Sharing.mem_rest
#print axioms ENX.Sharing.mem_rest
#check ENX.Sharing.rest_lt
#print axioms ENX.Sharing.rest_lt
#check ENX.Sharing.Exec.producer
#print axioms ENX.Sharing.Exec.producer
#check ENX.Sharing.Exec.room
#print axioms ENX.Sharing.Exec.room
#check ENX.Sharing.addresses
#print axioms ENX.Sharing.addresses
#check ENX.Sharing.candidate_ok
#print axioms ENX.Sharing.candidate_ok
#check ENX.Sharing.next_gate
#print axioms ENX.Sharing.next_gate
#check ENX.Sharing.seek_sound
#print axioms ENX.Sharing.seek_sound
#check ENX.Sharing.seek_complete
#print axioms ENX.Sharing.seek_complete
#check ENX.Sharing.trySize_iff
#print axioms ENX.Sharing.trySize_iff
#check ENX.Sharing.deepen_ok
#print axioms ENX.Sharing.deepen_ok
#check ENX.Sharing.shortest_correct
#print axioms ENX.Sharing.shortest_correct
#check ENX.Sharing.zig_pair
#print axioms ENX.Sharing.zig_pair
#check ENX.Sharing.zig_formula
#print axioms ENX.Sharing.zig_formula
#check ENX.Sharing.peak_base
#print axioms ENX.Sharing.peak_base
#check ENX.Sharing.peak_extend
#print axioms ENX.Sharing.peak_extend
#check ENX.Sharing.peak_program
#print axioms ENX.Sharing.peak_program
#check ENX.Sharing.Emit.Route.keep
#print axioms ENX.Sharing.Emit.Route.keep
#check ENX.Sharing.Emit.Route.mesh
#print axioms ENX.Sharing.Emit.Route.mesh
#check ENX.Sharing.Emit.seen
#print axioms ENX.Sharing.Emit.seen
#check ENX.Sharing.Emit.address
#print axioms ENX.Sharing.Emit.address
#check ENX.Sharing.Emit.ValidPath.old
#print axioms ENX.Sharing.Emit.ValidPath.old
#check ENX.Sharing.Emit.add_ok
#print axioms ENX.Sharing.Emit.add_ok
#check ENX.Sharing.Emit.table_ok
#print axioms ENX.Sharing.Emit.table_ok
#check ENX.Sharing.Emit.path_ok
#print axioms ENX.Sharing.Emit.path_ok
#check ENX.Sharing.Emit.Made.mono
#print axioms ENX.Sharing.Emit.Made.mono
#check ENX.Sharing.Emit.Made.next
#print axioms ENX.Sharing.Emit.Made.next
#check ENX.Sharing.Emit.one
#print axioms ENX.Sharing.Emit.one
#check ENX.Sharing.Emit.ladder_ok
#print axioms ENX.Sharing.Emit.ladder_ok
#check ENX.Sharing.Emit.Route.copy_ok
#print axioms ENX.Sharing.Emit.Route.copy_ok
#check ENX.Sharing.Emit.prepare_ok
#print axioms ENX.Sharing.Emit.prepare_ok
#check ENX.Sharing.Emit.wall_ok
#print axioms ENX.Sharing.Emit.wall_ok
#check ENX.Sharing.Emit.Back.extend
#print axioms ENX.Sharing.Emit.Back.extend
#check ENX.Sharing.Emit.Back.initial
#print axioms ENX.Sharing.Emit.Back.initial
#check ENX.Sharing.Emit.Back.endAt
#print axioms ENX.Sharing.Emit.Back.endAt
#check ENX.Sharing.Emit.Back.limitStep
#print axioms ENX.Sharing.Emit.Back.limitStep
#check ENX.Sharing.Emit.Back.isolatedStep
#print axioms ENX.Sharing.Emit.Back.isolatedStep
#check ENX.Sharing.Emit.Back.lastStep
#print axioms ENX.Sharing.Emit.Back.lastStep
#check ENX.Sharing.Emit.Ready.keep
#print axioms ENX.Sharing.Emit.Ready.keep
#check ENX.Sharing.Emit.Ready.holds
#print axioms ENX.Sharing.Emit.Ready.holds
#check ENX.Sharing.Emit.Ready.par
#print axioms ENX.Sharing.Emit.Ready.par
#check ENX.Sharing.Emit.Ready.live
#print axioms ENX.Sharing.Emit.Ready.live
#check ENX.Sharing.Emit.whole_ready
#print axioms ENX.Sharing.Emit.whole_ready
#check ENX.Sharing.Emit.carry_ready
#print axioms ENX.Sharing.Emit.carry_ready
#check ENX.Sharing.Emit.doPlan
#print axioms ENX.Sharing.Emit.doPlan
#check ENX.Sharing.Emit.complete
#print axioms ENX.Sharing.Emit.complete
#check ENX.Sharing.Emit.works
#print axioms ENX.Sharing.Emit.works
#check ENX.Sharing.Emit.produce_ok
#print axioms ENX.Sharing.Emit.produce_ok
#check ENX.Sharing.Emit.local_ok
#print axioms ENX.Sharing.Emit.local_ok
#check ENX.Sharing.Emit.assemble_ok
#print axioms ENX.Sharing.Emit.assemble_ok
#check ENX.Sharing.Emit.move_ok
#print axioms ENX.Sharing.Emit.move_ok
#check ENX.Sharing.Emit.construct_ok
#print axioms ENX.Sharing.Emit.construct_ok
#check ENX.Sharing.Emit.generate_ok
#print axioms ENX.Sharing.Emit.generate_ok
#check ENX.Sharing.Emit.replay_exact
#print axioms ENX.Sharing.Emit.replay_exact
#check ENX.Sharing.Emit.roundtrip
#print axioms ENX.Sharing.Emit.roundtrip
#check ENX.Sharing.Emit.trim_ok
#print axioms ENX.Sharing.Emit.trim_ok
#check ENX.Sharing.Emit.shrink_ok
#print axioms ENX.Sharing.Emit.shrink_ok
#check ENX.Sharing.Emit.build_ok
#print axioms ENX.Sharing.Emit.build_ok
#check ENX.Sharing.Emit.Compact.head
#print axioms ENX.Sharing.Emit.Compact.head
#check ENX.Sharing.Emit.code_ok
#print axioms ENX.Sharing.Emit.code_ok
#check ENX.Sharing.initial_slow
#print axioms ENX.Sharing.initial_slow
#check ENX.Sharing.Peel.step
#print axioms ENX.Sharing.Peel.step
#check ENX.Sharing.Slow.step
#print axioms ENX.Sharing.Slow.step
#check ENX.Sharing.seek_peel
#print axioms ENX.Sharing.seek_peel
#check ENX.Sharing.save_gate
#print axioms ENX.Sharing.save_gate
#check ENX.Sharing.Exec.half_step
#print axioms ENX.Sharing.Exec.half_step
#check ENX.Sharing.Optimal.next
#print axioms ENX.Sharing.Optimal.next
#check ENX.Sharing.Optimal.ray
#print axioms ENX.Sharing.Optimal.ray
#check ENX.Sharing.Optimal.head
#print axioms ENX.Sharing.Optimal.head
#check ENX.Sharing.Optimal.bound
#print axioms ENX.Sharing.Optimal.bound
#check ENX.Sharing.cutoff_le
#print axioms ENX.Sharing.cutoff_le
#check ENX.Sharing.stable_grid
#print axioms ENX.Sharing.stable_grid
#check ENX.Sharing.probe_ok
#print axioms ENX.Sharing.probe_ok
#check ENX.Sharing.probe_exists
#print axioms ENX.Sharing.probe_exists
#check ENX.Sharing.packed_ok
#print axioms ENX.Sharing.packed_ok
#check ENX.Sharing.Exec.indices
#print axioms ENX.Sharing.Exec.indices
#check ENX.Sharing.Exec.fits
#print axioms ENX.Sharing.Exec.fits
#check ENX.Sharing.Exec.width
#print axioms ENX.Sharing.Exec.width
#check ENX.Sharing.check_sound
#print axioms ENX.Sharing.check_sound
#check ENX.Sharing.Best.accept
#print axioms ENX.Sharing.Best.accept
#check ENX.Sharing.certificate_iff
#print axioms ENX.Sharing.certificate_iff
#check ENX.Sharing.allowance_mono
#print axioms ENX.Sharing.allowance_mono
#check ENX.Sharing.certificate_bounds
#print axioms ENX.Sharing.certificate_bounds
#check ENX.Sharing.finite_reduction
#print axioms ENX.Sharing.finite_reduction
#check ENX.Binary.plus_ok
#print axioms ENX.Binary.plus_ok
#check ENX.Binary.area_le
#print axioms ENX.Binary.area_le
#check ENX.Binary.times_ok
#print axioms ENX.Binary.times_ok
#check ENX.Sharing.Grid.total_dvd
#print axioms ENX.Sharing.Grid.total_dvd
#check ENX.Sharing.Grid.safe
#print axioms ENX.Sharing.Grid.safe
#check ENX.Sharing.Grid.scaled_one
#print axioms ENX.Sharing.Grid.scaled_one
#check ENX.Sharing.Grid.legal
#print axioms ENX.Sharing.Grid.legal
#check ENX.Sharing.Grid.average
#print axioms ENX.Sharing.Grid.average
#check ENX.Sharing.Grid.gate_exact
#print axioms ENX.Sharing.Grid.gate_exact
#check ENX.Sharing.Grid.run_exact
#print axioms ENX.Sharing.Grid.run_exact
#check ENX.Sharing.Grid.cancel_pos
#print axioms ENX.Sharing.Grid.cancel_pos
#check ENX.Sharing.Grid.cross
#print axioms ENX.Sharing.Grid.cross
#check ENX.Sharing.Grid.verify_eq
#print axioms ENX.Sharing.Grid.verify_eq
#check ENX.Sharing.Grid.verify_iff
#print axioms ENX.Sharing.Grid.verify_iff
#check ENX.Sharing.Grid.take_put
#print axioms ENX.Sharing.Grid.take_put
#check ENX.Sharing.Grid.take_ok
#print axioms ENX.Sharing.Grid.take_ok
#check ENX.Sharing.Grid.load_serialize
#print axioms ENX.Sharing.Grid.load_serialize
#check ENX.Sharing.Grid.load_ok
#print axioms ENX.Sharing.Grid.load_ok
#check ENX.Sharing.Grid.parse_ok
#print axioms ENX.Sharing.Grid.parse_ok
#check ENX.Sharing.Grid.wire_ok
#print axioms ENX.Sharing.Grid.wire_ok
#check ENX.Sharing.Grid.language
#print axioms ENX.Sharing.Grid.language
#check ENX.Sharing.Grid.field
#print axioms ENX.Sharing.Grid.field
#check ENX.Sharing.Grid.sum_width
#print axioms ENX.Sharing.Grid.sum_width
#check ENX.Sharing.Grid.product_ok
#print axioms ENX.Sharing.Grid.product_ok
#check ENX.Sharing.Grid.finish_ok
#print axioms ENX.Sharing.Grid.finish_ok
#check ENX.Sharing.Grid.lookup_spec
#print axioms ENX.Sharing.Grid.lookup_spec
#check ENX.Sharing.Grid.execute_ok
#print axioms ENX.Sharing.Grid.execute_ok
#check ENX.Sharing.Grid.unpack_ok
#print axioms ENX.Sharing.Grid.unpack_ok
#check ENX.Sharing.Grid.work_ok
#print axioms ENX.Sharing.Grid.work_ok
#check ENX.Sharing.Grid.meter_ok
#print axioms ENX.Sharing.Grid.meter_ok
#check ENX.Sharing.Grid.cap_le
#print axioms ENX.Sharing.Grid.cap_le
#check ENX.Sharing.Grid.input_bounds
#print axioms ENX.Sharing.Grid.input_bounds
#check ENX.Sharing.Grid.cost_bound
#print axioms ENX.Sharing.Grid.cost_bound
#check ENX.Sharing.Grid.gate_bits
#print axioms ENX.Sharing.Grid.gate_bits
#check ENX.Sharing.Grid.cross_bits
#print axioms ENX.Sharing.Grid.cross_bits
#check ENX.Sharing.Grid.bounded_verifier
#print axioms ENX.Sharing.Grid.bounded_verifier
#check ENX.Sharing.Grid.bounded_prefix
#print axioms ENX.Sharing.Grid.bounded_prefix
#check ENX.Stretch.shell
#print axioms ENX.Stretch.shell
#check ENX.Stretch.tower_limit
#print axioms ENX.Stretch.tower_limit
#check ENX.Stretch.exact_shell
#print axioms ENX.Stretch.exact_shell
#check ENX.Stretch.approach
#print axioms ENX.Stretch.approach
#check ENX.Stretch.wall_step
#print axioms ENX.Stretch.wall_step
#check ENX.tip_mem
#print axioms ENX.tip_mem
#check ENX.tip_mesh
#print axioms ENX.tip_mesh
#check ENX.tip_rises
#print axioms ENX.tip_rises
#check ENX.tip_depth
#print axioms ENX.tip_depth
#check ENX.coarse_cap
#print axioms ENX.coarse_cap
#check ENX.tip_strict
#print axioms ENX.tip_strict
#check ENX.grid_minimum
#print axioms ENX.grid_minimum
#check ENX.tip_two
#print axioms ENX.tip_two
#check ENX.wall_exact
#print axioms ENX.wall_exact
#check ENX.tip_mono
#print axioms ENX.tip_mono
#check ENX.tip_switch
#print axioms ENX.tip_switch
#check ENX.tip_cross
#print axioms ENX.tip_cross
#check ENX.runner_up
#print axioms ENX.runner_up
#check ENX.grid_second
#print axioms ENX.grid_second
#check ENX.closed_grid_minimum
#print axioms ENX.closed_grid_minimum
#check ENX.tip_chain
#print axioms ENX.tip_chain
#check ENX.tip_rank
#print axioms ENX.tip_rank
#check ENX.tip_target
#print axioms ENX.tip_target
#check ENX.tip_upper
#print axioms ENX.tip_upper
#check ENX.grid_gap_bounds
#print axioms ENX.grid_gap_bounds
#check ENX.adjacent_gap_bounds
#print axioms ENX.adjacent_gap_bounds
#check ENX.Scan.answer_precision
#print axioms ENX.Scan.answer_precision
#check ENX.Scan.miss_precision
#print axioms ENX.Scan.miss_precision
#check ENX.Scan.peak_precision
#print axioms ENX.Scan.peak_precision
#check ENX.Scan.second_precision
#print axioms ENX.Scan.second_precision
#check ENX.Scan.Flat.last_query
#print axioms ENX.Scan.Flat.last_query
#check ENX.Stretch.Pays.above
#print axioms ENX.Stretch.Pays.above
#check ENX.Stretch.Pays.step
#print axioms ENX.Stretch.Pays.step
#check ENX.Stretch.shifted_limit
#print axioms ENX.Stretch.shifted_limit
#check ENX.Stretch.Pays.jump
#print axioms ENX.Stretch.Pays.jump
#check ENX.Stretch.Pays.band
#print axioms ENX.Stretch.Pays.band
#check ENX.Stretch.Pays.bands
#print axioms ENX.Stretch.Pays.bands
#check ENX.Stretch.Pays.lower
#print axioms ENX.Stretch.Pays.lower
#check ENX.Stretch.Rich.pays
#print axioms ENX.Stretch.Rich.pays
#check ENX.Stretch.Pays.height
#print axioms ENX.Stretch.Pays.height
#check ENX.Stretch.direct_lower
#print axioms ENX.Stretch.direct_lower
#check ENX.Stretch.sharp_wall
#print axioms ENX.Stretch.sharp_wall
#check ENX.Stretch.diagonal_height
#print axioms ENX.Stretch.diagonal_height
#check ENX.two_shift_bounds
#print axioms ENX.two_shift_bounds
#check ENX.Stretch.Pass.thenPass
#print axioms ENX.Stretch.Pass.thenPass
#check ENX.Stretch.Copy.liftLimit
#print axioms ENX.Stretch.Copy.liftLimit
#check ENX.Stretch.Copy.limitTop
#print axioms ENX.Stretch.Copy.limitTop
#check ENX.Stretch.Copy.limitShell
#print axioms ENX.Stretch.Copy.limitShell
#check ENX.Stretch.Copy.shellSite
#print axioms ENX.Stretch.Copy.shellSite
#check ENX.Stretch.Copy.walk
#print axioms ENX.Stretch.Copy.walk
#check ENX.Stretch.Copy.enterShell
#print axioms ENX.Stretch.Copy.enterShell
#check ENX.Stretch.fast_ge
#print axioms ENX.Stretch.fast_ge
#check ENX.Stretch.Copy.relay
#print axioms ENX.Stretch.Copy.relay
#check ENX.Stretch.Copy.leaveShell
#print axioms ENX.Stretch.Copy.leaveShell
#check ENX.Stretch.Rich.positive
#print axioms ENX.Stretch.Rich.positive
#check ENX.Stretch.Copy.start
#print axioms ENX.Stretch.Copy.start
#check ENX.Stretch.Rich.amplify
#print axioms ENX.Stretch.Rich.amplify
#check ENX.Stretch.transfer
#print axioms ENX.Stretch.transfer
#check ENX.Stretch.next_height
#print axioms ENX.Stretch.next_height
#check ENX.Stretch.one_shift
#print axioms ENX.Stretch.one_shift
#check ENX.one_shift_bounds
#print axioms ENX.one_shift_bounds
#check ENX.grid_level
#print axioms ENX.grid_level
#check ENX.Ord.fast_multiple
#print axioms ENX.Ord.fast_multiple
#check ENX.strict_reciprocal
#print axioms ENX.strict_reciprocal
#check ENX.diagonal_cut
#print axioms ENX.diagonal_cut
#check ENX.Ord.retain
#print axioms ENX.Ord.retain
#check ENX.Ord.tower_child_norm
#print axioms ENX.Ord.tower_child_norm
#check ENX.Stretch.Copy.firstChild
#print axioms ENX.Stretch.Copy.firstChild
#check ENX.Stretch.Rich.linear
#print axioms ENX.Stretch.Rich.linear
#check ENX.Stretch.unitCopy
#print axioms ENX.Stretch.unitCopy
#check ENX.Stretch.unitPass
#print axioms ENX.Stretch.unitPass
#check ENX.Stretch.additive
#print axioms ENX.Stretch.additive
#check ENX.grid_additive
#print axioms ENX.grid_additive
#check ENX.Ord.fast_one_arg
#print axioms ENX.Ord.fast_one_arg
#check ENX.Ord.tower_arg
#print axioms ENX.Ord.tower_arg
#check ENX.Ord.twice
#print axioms ENX.Ord.twice
#check ENX.Ord.double_input
#print axioms ENX.Ord.double_input
#check ENX.Ord.tower_double
#print axioms ENX.Ord.tower_double
#check ENX.Ord.tower_floor
#print axioms ENX.Ord.tower_floor
#check ENX.grid_reserve
#print axioms ENX.grid_reserve
#check ENX.grid_pair
#print axioms ENX.grid_pair
#check ENX.Ord.tower_nonzero
#print axioms ENX.Ord.tower_nonzero
#check ENX.Ord.two_steps
#print axioms ENX.Ord.two_steps
#check ENX.Ord.iter_two_le
#print axioms ENX.Ord.iter_two_le
#check ENX.Ord.tower_jump
#print axioms ENX.Ord.tower_jump
#check ENX.height_margin
#print axioms ENX.height_margin
#check ENX.carry_gap
#print axioms ENX.carry_gap
#check ENX.input_two
#print axioms ENX.input_two
#check ENX.successor_two
#print axioms ENX.successor_two
#check ENX.gap_input_cut
#print axioms ENX.gap_input_cut
#check ENX.diagonal_from_three
#print axioms ENX.diagonal_from_three
#check ENX.Ord.Near.lt
#print axioms ENX.Ord.Near.lt
#check ENX.Ord.near_small
#print axioms ENX.Ord.near_small
#check ENX.Ord.near_step
#print axioms ENX.Ord.near_step
#check ENX.Ord.near_visit
#print axioms ENX.Ord.near_visit
#check ENX.Ord.near_down
#print axioms ENX.Ord.near_down
#check ENX.Ord.H_strict
#print axioms ENX.Ord.H_strict
#check ENX.Ord.fast_mono
#print axioms ENX.Ord.fast_mono
#check ENX.Ord.compare_fast
#print axioms ENX.Ord.compare_fast
#check ENX.Ord.finite_large
#print axioms ENX.Ord.finite_large
#check ENX.Ord.succ_tower_norm
#print axioms ENX.Ord.succ_tower_norm
#check ENX.lower_wall
#print axioms ENX.lower_wall
#check ENX.narrow_band
#print axioms ENX.narrow_band
#check ENX.index_above
#print axioms ENX.index_above
#check ENX.index_below
#print axioms ENX.index_below
#check ENX.index_cut
#print axioms ENX.index_cut
#check ENX.finite_counter
#print axioms ENX.finite_counter
#check ENX.tip_test_one
#print axioms ENX.tip_test_one
#check ENX.tip_height_one
#print axioms ENX.tip_height_one
#check ENX.height_two
#print axioms ENX.height_two
#check ENX.omega_two
#print axioms ENX.omega_two
#check ENX.third_wall
#print axioms ENX.third_wall
#check ENX.second_wall
#print axioms ENX.second_wall
#check ENX.Mesh.first_step
#print axioms ENX.Mesh.first_step
#check ENX.Mesh.later
#print axioms ENX.Mesh.later
#check ENX.Mesh.full_iff
#print axioms ENX.Mesh.full_iff
#check ENX.Mesh.seek_spec
#print axioms ENX.Mesh.seek_spec
#check ENX.Mesh.capacity
#print axioms ENX.Mesh.capacity
#check ENX.Mesh.start_iff
#print axioms ENX.Mesh.start_iff
#check ENX.Mesh.start_le
#print axioms ENX.Mesh.start_le
#check ENX.Mesh.exact_tail
#print axioms ENX.Mesh.exact_tail
#check ENX.Mesh.inverse_band
#print axioms ENX.Mesh.inverse_band
#check ENX.Mesh.one_hole
#print axioms ENX.Mesh.one_hole
#check ENX.Mesh.both_ends
#print axioms ENX.Mesh.both_ends
#check ENX.Mesh.translate_iff
#print axioms ENX.Mesh.translate_iff
#check ENX.Sharing.extra_eq
#print axioms ENX.Sharing.extra_eq
#check ENX.Sharing.extra_le
#print axioms ENX.Sharing.extra_le
#check ENX.Sharing.Emit.reduceAt_ok
#print axioms ENX.Sharing.Emit.reduceAt_ok
#check ENX.Sharing.Emit.adaptive_ok
#print axioms ENX.Sharing.Emit.adaptive_ok
#check ENX.Sharing.Optimal.adaptive_bound
#print axioms ENX.Sharing.Optimal.adaptive_bound
#check ENX.Sharing.onset_spec
#print axioms ENX.Sharing.onset_spec
#check ENX.Sharing.optimal_tail
#print axioms ENX.Sharing.optimal_tail
#check ENX.Sharing.Exec.start_bound
#print axioms ENX.Sharing.Exec.start_bound
#check ENX.Sharing.exactPlan_ok
#print axioms ENX.Sharing.exactPlan_ok
#check ENX.Sharing.direct_ok
#print axioms ENX.Sharing.direct_ok
#check ENX.Sharing.smaller_certificate
#print axioms ENX.Sharing.smaller_certificate
#check ENX.Sharing.Emit.links_live
#print axioms ENX.Sharing.Emit.links_live
#check ENX.Sharing.Emit.links_dead
#print axioms ENX.Sharing.Emit.links_dead
#check ENX.Sharing.Emit.links_top
#print axioms ENX.Sharing.Emit.links_top
#check ENX.Sharing.Emit.Balanced.size
#print axioms ENX.Sharing.Emit.Balanced.size
#check ENX.Sharing.Emit.Balanced.par
#print axioms ENX.Sharing.Emit.Balanced.par
#check ENX.Sharing.Emit.Balanced.live
#print axioms ENX.Sharing.Emit.Balanced.live
#check ENX.Sharing.Emit.balanced_whole
#print axioms ENX.Sharing.Emit.balanced_whole
#check ENX.Sharing.Emit.Balanced.carry
#print axioms ENX.Sharing.Emit.Balanced.carry
#check ENX.Sharing.Emit.line_len
#print axioms ENX.Sharing.Emit.line_len
#check ENX.Sharing.Emit.last_len
#print axioms ENX.Sharing.Emit.last_len
#check ENX.Sharing.Emit.carry_charge
#print axioms ENX.Sharing.Emit.carry_charge
#check ENX.Sharing.Emit.charge
#print axioms ENX.Sharing.Emit.charge
#check ENX.Sharing.Emit.bill_step
#print axioms ENX.Sharing.Emit.bill_step
#check ENX.Sharing.Emit.ledger
#print axioms ENX.Sharing.Emit.ledger
#check ENX.Sharing.Emit.produce_bound
#print axioms ENX.Sharing.Emit.produce_bound
#check ENX.Sharing.Emit.local_bound
#print axioms ENX.Sharing.Emit.local_bound
#check ENX.Sharing.Emit.bill_mono
#print axioms ENX.Sharing.Emit.bill_mono
#check ENX.Sharing.Emit.bill_simple
#print axioms ENX.Sharing.Emit.bill_simple
#check ENX.Sharing.overhead_bounds
#print axioms ENX.Sharing.overhead_bounds
#check ENX.Sharing.Emit.move_bound
#print axioms ENX.Sharing.Emit.move_bound
#check ENX.Sharing.Emit.reduce_bound
#print axioms ENX.Sharing.Emit.reduce_bound
#check ENX.Sharing.Emit.reduced_cost
#print axioms ENX.Sharing.Emit.reduced_cost
#check ENX.Sharing.Emit.adaptive_quadratic
#print axioms ENX.Sharing.Emit.adaptive_quadratic
#check ENX.Sharing.Emit.code_quadratic
#print axioms ENX.Sharing.Emit.code_quadratic
#check ENX.Sharing.Optimal.quadratic
#print axioms ENX.Sharing.Optimal.quadratic
#check ENX.Sharing.base_bounds
#print axioms ENX.Sharing.base_bounds
#check ENX.Sharing.Optimal.tail
#print axioms ENX.Sharing.Optimal.tail
#check ENX.Sharing.tight_ok
#print axioms ENX.Sharing.tight_ok
#check ENX.Sharing.quadratic_certificate
#print axioms ENX.Sharing.quadratic_certificate
#check ENX.Scan.carry_conservation
#print axioms ENX.Scan.carry_conservation
#check ENX.Scan.work_linear
#print axioms ENX.Scan.work_linear
#check ENX.Scan.budget_prefix
#print axioms ENX.Scan.budget_prefix
#check ENX.Scan.strict_square
#print axioms ENX.Scan.strict_square
#check ENX.Scan.weak_square
#print axioms ENX.Scan.weak_square
#check ENX.Scan.Flat.cost_square
#print axioms ENX.Scan.Flat.cost_square
#check ENX.Scan.Flat.visits_quartic
#print axioms ENX.Scan.Flat.visits_quartic
#check ENX.Scan.Flat.trace_quartic
#print axioms ENX.Scan.Flat.trace_quartic
#check ENX.Scan.Flat.bit_quintic
#print axioms ENX.Scan.Flat.bit_quintic
#check ENX.Scan.Flat.degree_five
#print axioms ENX.Scan.Flat.degree_five
#check ENX.Scan.Flat.quintic_mono
#print axioms ENX.Scan.Flat.quintic_mono
#check ENX.Scan.Flat.binary_quintic
#print axioms ENX.Scan.Flat.binary_quintic
#check ENX.Scan.Flat.Counted.algorithms_quintic
#print axioms ENX.Scan.Flat.Counted.algorithms_quintic
#check ENX.Scan.Flat.link_drop
#print axioms ENX.Scan.Flat.link_drop
#check ENX.Scan.Flat.scan_depth
#print axioms ENX.Scan.Flat.scan_depth
#check ENX.Scan.Flat.allocation_depth
#print axioms ENX.Scan.Flat.allocation_depth
#check ENX.Scan.Flat.allocated_meter
#print axioms ENX.Scan.Flat.allocated_meter
#check ENX.Scan.Flat.dense_prefix
#print axioms ENX.Scan.Flat.dense_prefix
#check ENX.Scan.Flat.dense_price
#print axioms ENX.Scan.Flat.dense_price
#check ENX.Scan.Flat.dense_input
#print axioms ENX.Scan.Flat.dense_input
#check ENX.Scan.Flat.dense_path
#print axioms ENX.Scan.Flat.dense_path
#check ENX.Scan.Flat.quintic_lower
#print axioms ENX.Scan.Flat.quintic_lower
#check ENX.Scan.Flat.dense_member
#print axioms ENX.Scan.Flat.dense_member
#check ENX.Scan.Flat.sharp_list
#print axioms ENX.Scan.Flat.sharp_list
#check ENX.Scan.Flat.strict_hole
#print axioms ENX.Scan.Flat.strict_hole
#check ENX.Scan.Flat.strict_log
#print axioms ENX.Scan.Flat.strict_log
#check ENX.Scan.Flat.short_rows
#print axioms ENX.Scan.Flat.short_rows
#check ENX.Scan.Flat.short_reads
#print axioms ENX.Scan.Flat.short_reads
#check ENX.Scan.Flat.short_visits
#print axioms ENX.Scan.Flat.short_visits
#check ENX.Scan.Flat.log_le
#print axioms ENX.Scan.Flat.log_le
#check ENX.Scan.Flat.short_trace
#print axioms ENX.Scan.Flat.short_trace
#check ENX.Scan.Flat.Fast.skip_iff
#print axioms ENX.Scan.Flat.Fast.skip_iff
#check ENX.Scan.Flat.Fast.skip_mem
#print axioms ENX.Scan.Flat.Fast.skip_mem
#check ENX.Scan.Flat.Fast.strict_small
#print axioms ENX.Scan.Flat.Fast.strict_small
#check ENX.Scan.Flat.Fast.grid_small
#print axioms ENX.Scan.Flat.Fast.grid_small
#check ENX.Scan.Flat.Fast.fallback_small
#print axioms ENX.Scan.Flat.Fast.fallback_small
#check ENX.Scan.Flat.Fast.spec
#print axioms ENX.Scan.Flat.Fast.spec
#check ENX.Scan.Flat.Fast.choice_eq
#print axioms ENX.Scan.Flat.Fast.choice_eq
#check ENX.Scan.Flat.Fast.bound_mono
#print axioms ENX.Scan.Flat.Fast.bound_mono
#check ENX.Scan.Flat.Fast.majorant
#print axioms ENX.Scan.Flat.Fast.majorant
#check ENX.Scan.Flat.Fast.price
#print axioms ENX.Scan.Flat.Fast.price
#check ENX.Scan.Flat.Fast.algorithms
#print axioms ENX.Scan.Flat.Fast.algorithms
#check ENX.Scan.Flat.Jump.frozen
#print axioms ENX.Scan.Flat.Jump.frozen
#check ENX.Scan.Flat.Jump.hop_eq
#print axioms ENX.Scan.Flat.Jump.hop_eq
#check ENX.Scan.Flat.Jump.cache_eq
#print axioms ENX.Scan.Flat.Jump.cache_eq
#check ENX.Scan.Flat.Jump.live_addr
#print axioms ENX.Scan.Flat.Jump.live_addr
#check ENX.Scan.Flat.Jump.plan_eq
#print axioms ENX.Scan.Flat.Jump.plan_eq
#check ENX.Scan.Flat.Jump.insert_eq
#print axioms ENX.Scan.Flat.Jump.insert_eq
#check ENX.Scan.Flat.Jump.base_eq
#print axioms ENX.Scan.Flat.Jump.base_eq
#check ENX.Scan.Flat.Jump.tick_data
#print axioms ENX.Scan.Flat.Jump.tick_data
#check ENX.Scan.Flat.Jump.tick_cost
#print axioms ENX.Scan.Flat.Jump.tick_cost
#check ENX.Scan.Flat.Jump.walk_eq
#print axioms ENX.Scan.Flat.Jump.walk_eq
#check ENX.Scan.Flat.Jump.cursor_eq
#print axioms ENX.Scan.Flat.Jump.cursor_eq
#check ENX.Scan.Flat.Jump.tariff_mono
#print axioms ENX.Scan.Flat.Jump.tariff_mono
#check ENX.Scan.Flat.Jump.walk_cost
#print axioms ENX.Scan.Flat.Jump.walk_cost
#check ENX.Scan.Flat.Jump.stop_iff
#print axioms ENX.Scan.Flat.Jump.stop_iff
#check ENX.Scan.Flat.Jump.strict_eq
#print axioms ENX.Scan.Flat.Jump.strict_eq
#check ENX.Scan.Flat.Jump.grid_eq
#print axioms ENX.Scan.Flat.Jump.grid_eq
#check ENX.Scan.Flat.Jump.solve_eq
#print axioms ENX.Scan.Flat.Jump.solve_eq
#check ENX.Scan.Flat.Jump.choice_eq
#print axioms ENX.Scan.Flat.Jump.choice_eq
#check ENX.Scan.Flat.Jump.bound_mono
#print axioms ENX.Scan.Flat.Jump.bound_mono
#check ENX.Scan.Flat.Jump.majorant
#print axioms ENX.Scan.Flat.Jump.majorant
#check ENX.Scan.Flat.Jump.event_bound
#print axioms ENX.Scan.Flat.Jump.event_bound
#check ENX.Scan.Flat.Jump.price
#print axioms ENX.Scan.Flat.Jump.price
#check ENX.Scan.Flat.Jump.algorithms
#print axioms ENX.Scan.Flat.Jump.algorithms
#check ENX.Scan.Flat.Jump.chase_fits
#print axioms ENX.Scan.Flat.Jump.chase_fits
#check ENX.Scan.Flat.Jump.memo_fits
#print axioms ENX.Scan.Flat.Jump.memo_fits
#check ENX.Scan.Flat.Jump.walk_fits
#print axioms ENX.Scan.Flat.Jump.walk_fits
#check ENX.Scan.Flat.Jump.calls_le
#print axioms ENX.Scan.Flat.Jump.calls_le
#check ENX.Scan.Flat.Jump.insert_growth
#print axioms ENX.Scan.Flat.Jump.insert_growth
#check ENX.Scan.Flat.Jump.allowance_le
#print axioms ENX.Scan.Flat.Jump.allowance_le
#check ENX.Scan.gap_depth
#print axioms ENX.Scan.gap_depth
#check ENX.Scan.bracket
#print axioms ENX.Scan.bracket
#check ENX.Scan.least_depth
#print axioms ENX.Scan.least_depth
#check ENX.Scan.miss_lt
#print axioms ENX.Scan.miss_lt
#check ENX.Scan.chain_bounds
#print axioms ENX.Scan.chain_bounds
#check ENX.Scan.depth_range
#print axioms ENX.Scan.depth_range
#check ENX.Scan.miss_spectrum
#print axioms ENX.Scan.miss_spectrum
#check ENX.Scan.denominator_test
#print axioms ENX.Scan.denominator_test
#check ENX.Scan.one_less
#print axioms ENX.Scan.one_less

#check ENX.Mesh.shrink
#print axioms ENX.Mesh.shrink
#check ENX.Mesh.ladder_ge
#print axioms ENX.Mesh.ladder_ge
#check ENX.Mesh.depth_iff
#print axioms ENX.Mesh.depth_iff
#check ENX.Mesh.depth_mono
#print axioms ENX.Mesh.depth_mono
#check ENX.Mesh.depth_le
#print axioms ENX.Mesh.depth_le
#check ENX.Mesh.raised
#print axioms ENX.Mesh.raised
#check ENX.Mesh.reservoir
#print axioms ENX.Mesh.reservoir
#check ENX.Mesh.cutoff_ok
#print axioms ENX.Mesh.cutoff_ok
#check ENX.Mesh.cutoff_le
#print axioms ENX.Mesh.cutoff_le
#check ENX.Mesh.strict_cut
#print axioms ENX.Mesh.strict_cut
#check ENX.Scan.Flat.Star.limit_mono
#print axioms ENX.Scan.Flat.Star.limit_mono
#check ENX.Scan.Flat.Star.skip_iff
#print axioms ENX.Scan.Flat.Star.skip_iff
#check ENX.Scan.Flat.Star.skip_mem
#print axioms ENX.Scan.Flat.Star.skip_mem
#check ENX.Scan.Flat.Star.strict_small
#print axioms ENX.Scan.Flat.Star.strict_small
#check ENX.Scan.Flat.Star.grid_small
#print axioms ENX.Scan.Flat.Star.grid_small
#check ENX.Scan.Flat.Star.fallback_small
#print axioms ENX.Scan.Flat.Star.fallback_small
#check ENX.Scan.Flat.Star.spec
#print axioms ENX.Scan.Flat.Star.spec
#check ENX.Scan.Flat.Star.rows_le
#print axioms ENX.Scan.Flat.Star.rows_le
#check ENX.Scan.Flat.Star.walk_cost
#print axioms ENX.Scan.Flat.Star.walk_cost
#check ENX.Scan.Flat.Star.precheck_budget
#print axioms ENX.Scan.Flat.Star.precheck_budget
#check ENX.Scan.Flat.Star.choice_eq
#print axioms ENX.Scan.Flat.Star.choice_eq
#check ENX.Scan.Flat.Star.bound_mono
#print axioms ENX.Scan.Flat.Star.bound_mono
#check ENX.Scan.Flat.Star.majorant
#print axioms ENX.Scan.Flat.Star.majorant
#check ENX.Scan.Flat.Star.event_bound
#print axioms ENX.Scan.Flat.Star.event_bound
#check ENX.Scan.Flat.Star.price
#print axioms ENX.Scan.Flat.Star.price
#check ENX.Scan.Flat.Star.algorithms
#print axioms ENX.Scan.Flat.Star.algorithms
#check ENX.Scan.Flat.Packed.storage
#print axioms ENX.Scan.Flat.Packed.storage
#check ENX.Scan.Flat.Packed.log_cube
#print axioms ENX.Scan.Flat.Packed.log_cube
#check ENX.Scan.Flat.Packed.log_budget
#print axioms ENX.Scan.Flat.Packed.log_budget
#check ENX.Scan.Flat.Packed.visits
#print axioms ENX.Scan.Flat.Packed.visits
#check ENX.Scan.Flat.Packed.majorant
#print axioms ENX.Scan.Flat.Packed.majorant
#check ENX.Scan.Flat.Packed.bound_mono
#print axioms ENX.Scan.Flat.Packed.bound_mono
#check ENX.Scan.Flat.Packed.same
#print axioms ENX.Scan.Flat.Packed.same
#check ENX.Scan.Flat.Packed.price
#print axioms ENX.Scan.Flat.Packed.price
#check ENX.Scan.Flat.Packed.algorithms
#print axioms ENX.Scan.Flat.Packed.algorithms
#check ENX.Scan.Fibres.interior
#print axioms ENX.Scan.Fibres.interior
#check ENX.Scan.Fibres.order
#print axioms ENX.Scan.Fibres.order
#check ENX.Scan.Fibres.scale
#print axioms ENX.Scan.Fibres.scale
#check ENX.Scan.Fibres.mesh_tick
#print axioms ENX.Scan.Fibres.mesh_tick
#check ENX.Scan.Fibres.index
#print axioms ENX.Scan.Fibres.index
#check ENX.Scan.Fibres.on_grid
#print axioms ENX.Scan.Fibres.on_grid
#check ENX.Scan.Fibres.count
#print axioms ENX.Scan.Fibres.count
#check ENX.Scan.Fibres.even
#print axioms ENX.Scan.Fibres.even
#check ENX.Scan.Fibres.even_den
#print axioms ENX.Scan.Fibres.even_den
#check ENX.Scan.Fibres.odd_den
#print axioms ENX.Scan.Fibres.odd_den
#check ENX.Scan.Fibres.exact_count
#print axioms ENX.Scan.Fibres.exact_count
#check ENX.Scan.Flat.Packed.fib_step
#print axioms ENX.Scan.Flat.Packed.fib_step
#check ENX.Scan.Flat.Packed.fib_bounds
#print axioms ENX.Scan.Flat.Packed.fib_bounds
#check ENX.Scan.Flat.Packed.fib_scale
#print axioms ENX.Scan.Flat.Packed.fib_scale
#check ENX.Scan.Flat.Packed.remainder
#print axioms ENX.Scan.Flat.Packed.remainder
#check ENX.Scan.Flat.Packed.reduced
#print axioms ENX.Scan.Flat.Packed.reduced
#check ENX.Scan.Flat.Packed.long_divisions
#print axioms ENX.Scan.Flat.Packed.long_divisions
#check ENX.Scan.Flat.Packed.input_size
#print axioms ENX.Scan.Flat.Packed.input_size
#check ENX.Scan.Flat.Packed.reduction_floor
#print axioms ENX.Scan.Flat.Packed.reduction_floor
#check ENX.Scan.Flat.Packed.witness
#print axioms ENX.Scan.Flat.Packed.witness
#check ENX.Scan.Flat.Packed.ratio
#print axioms ENX.Scan.Flat.Packed.ratio
#check ENX.Scan.Flat.Packed.answers
#print axioms ENX.Scan.Flat.Packed.answers
#check ENX.Scan.Flat.Packed.small_output
#print axioms ENX.Scan.Flat.Packed.small_output
#check ENX.Scan.Flat.Packed.sharp
#print axioms ENX.Scan.Flat.Packed.sharp
#check ENX.Scan.Flat.Packed.live_width
#print axioms ENX.Scan.Flat.Packed.live_width
#check ENX.Binary.Stein.cancel
#print axioms ENX.Binary.Stein.cancel
#check ENX.Binary.Stein.step_ok
#print axioms ENX.Binary.Stein.step_ok
#check ENX.Binary.Stein.loop_ok
#print axioms ENX.Binary.Stein.loop_ok
#check ENX.Binary.Stein.reduce_ok
#print axioms ENX.Binary.Stein.reduce_ok
#check ENX.Scan.Flat.Quick.signed_eq
#print axioms ENX.Scan.Flat.Quick.signed_eq
#check ENX.Scan.Flat.Quick.read_ok
#print axioms ENX.Scan.Flat.Quick.read_ok
#check ENX.Scan.Flat.Quick.last_ok
#print axioms ENX.Scan.Flat.Quick.last_ok
#check ENX.Scan.Flat.Quick.strict_ok
#print axioms ENX.Scan.Flat.Quick.strict_ok
#check ENX.Scan.Flat.Quick.grid_ok
#print axioms ENX.Scan.Flat.Quick.grid_ok
#check ENX.Scan.Flat.Quick.cert
#print axioms ENX.Scan.Flat.Quick.cert
#check ENX.Scan.Flat.Quick.factor_mono
#print axioms ENX.Scan.Flat.Quick.factor_mono
#check ENX.Scan.Flat.Quick.bound_mono
#print axioms ENX.Scan.Flat.Quick.bound_mono
#check ENX.Scan.Flat.Quick.visits
#print axioms ENX.Scan.Flat.Quick.visits
#check ENX.Scan.Flat.Quick.quadratic
#print axioms ENX.Scan.Flat.Quick.quadratic
#check ENX.Scan.Flat.Quick.majorant
#print axioms ENX.Scan.Flat.Quick.majorant
#check ENX.Scan.Flat.Quick.global_bound
#print axioms ENX.Scan.Flat.Quick.global_bound
#check ENX.Scan.Flat.Quick.local_events
#print axioms ENX.Scan.Flat.Quick.local_events
#check ENX.Scan.Flat.Quick.detailed
#print axioms ENX.Scan.Flat.Quick.detailed
#check ENX.Scan.Flat.Quick.price
#print axioms ENX.Scan.Flat.Quick.price
#check ENX.Scan.Flat.Quick.algorithms
#print axioms ENX.Scan.Flat.Quick.algorithms
#check ENX.Scan.Flat.Quick.live_width
#print axioms ENX.Scan.Flat.Quick.live_width
#check ENX.Scan.Flat.Quick.absorb
#print axioms ENX.Scan.Flat.Quick.absorb
#check ENX.Scan.Flat.Quick.beats
#print axioms ENX.Scan.Flat.Quick.beats
#check ENX.Scan.Flat.Quick.overhead
#print axioms ENX.Scan.Flat.Quick.overhead
#check ENX.Scan.Flat.Quick.near
#print axioms ENX.Scan.Flat.Quick.near
#check ENX.Scan.Flat.Quick.floor_price
#print axioms ENX.Scan.Flat.Quick.floor_price
#check ENX.Scan.Flat.Quick.fits
#print axioms ENX.Scan.Flat.Quick.fits
#check ENX.Scan.Flat.Quick.exponent
#print axioms ENX.Scan.Flat.Quick.exponent
#check ENX.Scan.Flat.Quick.odd_den
#print axioms ENX.Scan.Flat.Quick.odd_den
#check ENX.Scan.Flat.Quick.nonpower
#print axioms ENX.Scan.Flat.Quick.nonpower
#check ENX.Scan.Flat.Quick.short
#print axioms ENX.Scan.Flat.Quick.short
#check ENX.Scan.Flat.Quick.separation
#print axioms ENX.Scan.Flat.Quick.separation
#check ENX.Binary.Stein.round_count
#print axioms ENX.Binary.Stein.round_count
#check ENX.Binary.Stein.exact_cost
#print axioms ENX.Binary.Stein.exact_cost
#check ENX.Scan.Flat.Quick.round_reserve
#print axioms ENX.Scan.Flat.Quick.round_reserve
#check ENX.Scan.Flat.Quick.finish_balance
#print axioms ENX.Scan.Flat.Quick.finish_balance
#check ENX.Scan.Flat.Quick.grid_balance
#print axioms ENX.Scan.Flat.Quick.grid_balance
#check ENX.Scan.Flat.Quick.strict_balance
#print axioms ENX.Scan.Flat.Quick.strict_balance
#check ENX.Scan.Flat.Quick.choose_balance
#print axioms ENX.Scan.Flat.Quick.choose_balance
#check ENX.Scan.Flat.Quick.receipt
#print axioms ENX.Scan.Flat.Quick.receipt
#check ENX.Scan.Flat.Quick.grow
#print axioms ENX.Scan.Flat.Quick.grow
#check ENX.Scan.Flat.Quick.suffix
#print axioms ENX.Scan.Flat.Quick.suffix
#check ENX.Scan.Flat.Quick.ticks_mono
#print axioms ENX.Scan.Flat.Quick.ticks_mono
#check ENX.Scan.Flat.Quick.row_lower
#print axioms ENX.Scan.Flat.Quick.row_lower
#check ENX.Scan.Flat.Quick.second_floor
#print axioms ENX.Scan.Flat.Quick.second_floor
#check ENX.Scan.Flat.Quick.pair_len
#print axioms ENX.Scan.Flat.Quick.pair_len
#check ENX.Scan.Flat.Quick.path
#print axioms ENX.Scan.Flat.Quick.path
#check ENX.Scan.Flat.Quick.long_price
#print axioms ENX.Scan.Flat.Quick.long_price
#check ENX.Scan.Flat.Quick.family
#print axioms ENX.Scan.Flat.Quick.family
#check ENX.Scan.Flat.Quick.compare_log
#print axioms ENX.Scan.Flat.Quick.compare_log
#check ENX.Scan.Flat.Quick.superquadratic
#print axioms ENX.Scan.Flat.Quick.superquadratic
#check ENX.Scan.Flat.Quick.no_quadratic
#print axioms ENX.Scan.Flat.Quick.no_quadratic
#check ENX.Scan.Flat.Quick.Compact.rows_le
#print axioms ENX.Scan.Flat.Quick.Compact.rows_le
#check ENX.Scan.Flat.Quick.Compact.walk_cost
#print axioms ENX.Scan.Flat.Quick.Compact.walk_cost
#check ENX.Scan.Flat.Quick.Compact.estimate
#print axioms ENX.Scan.Flat.Quick.Compact.estimate
#check ENX.Scan.Flat.Quick.Compact.upper
#print axioms ENX.Scan.Flat.Quick.Compact.upper
#check ENX.Scan.Flat.Quick.Compact.sharp
#print axioms ENX.Scan.Flat.Quick.Compact.sharp
