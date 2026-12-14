#!/bin/sh
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/roots.ndjson"; rmdir "$dir"' EXIT
set -- $(awk '$1=="#print" && $2=="axioms" {print $3}' Audit.lean)
test "$#" -eq 1011
echo "Exporting $# named proofs and their dependencies"
lake env leanexport Results -- "$@" > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"

echo "Separate single-root export of Pilot.conjecture71"
lake env leanexport Pilot -- Pilot.conjecture71 > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
echo "Both replays passed, including Pilot.conjecture71 as the sole root."

echo "Separate single-root export of ENX.every_fusible_is_meek"
lake env leanexport Pilot -- ENX.every_fusible_is_meek > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
echo "Finite-tree formulation replay passed."

echo "Separate single-root export of Pilot.model_eq_meek"
lake env leanexport Pilot -- Pilot.model_eq_meek > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
echo "Model and meek tree equality replay passed."
for root in ENX.largest_gap ENX.height_interval ENX.maximum_height ENX.representation_heights ENX.Scan.member_iff ENX.Scan.successors ENX.Scan.strict_budget ENX.Scan.weak_budget ENX.Cuts.exact_cut ENX.Cuts.final_segment ENX.integer_chain ENX.Ord.visit ENX.Rank.profile ENX.hardy_upper ENX.inverse_gap_upper ENX.Cuts.integer_cut ENX.largest_gap_upper ENX.Search.dyadic_calls ENX.Search.binary_calls ENX.Search.searches ENX.Search.memo_calls ENX.Recursive.recursive_iff ENX.Search.register_size ENX.Search.strict_calls ENX.Search.paper_bound ENX.Scan.Flat.flat_algorithms ENX.Scan.Flat.output_bounds ENX.Binary.reduce_ok ENX.Scan.Flat.width_ok ENX.Scan.Flat.binary_algorithms ENX.Search.memo_arithmetic ENX.inverse_gap_lower ENX.largest_gap_bounds ENX.paper_gap_bounds ENX.Scan.Flat.Counted.algorithms ENX.Search.memo_words ENX.Sharing.small_program ENX.Sharing.Exec.tradeoff ENX.Sharing.separation ENX.Sharing.sharp_cap ENX.Sharing.peak_program ENX.Sharing.shortest_correct ENX.Sharing.Emit.roundtrip ENX.Sharing.Emit.generate_ok ENX.Sharing.Emit.code_ok ENX.Sharing.Optimal.ray ENX.Sharing.packed_ok ENX.Sharing.certificate_iff ENX.Sharing.certificate_bounds ENX.Sharing.finite_reduction ENX.Sharing.Grid.run_exact ENX.Sharing.Grid.language ENX.Sharing.Grid.bounded_verifier ENX.grid_second ENX.closed_grid_minimum ENX.grid_gap_bounds ENX.adjacent_gap_bounds ENX.Scan.Flat.last_query ENX.Scan.second_precision ENX.Stretch.direct_lower ENX.Stretch.diagonal_height ENX.two_shift_bounds ENX.Stretch.Rich.amplify ENX.Stretch.one_shift ENX.grid_level ENX.one_shift_bounds ENX.diagonal_cut ENX.Stretch.additive ENX.grid_additive ENX.index_cut ENX.finite_counter ENX.Ord.H_strict ENX.gap_input_cut ENX.diagonal_from_three ENX.narrow_band ENX.third_wall ENX.second_wall ENX.Mesh.exact_tail ENX.Mesh.one_hole ENX.Mesh.inverse_band ENX.Mesh.both_ends ENX.Mesh.translate_iff ENX.Sharing.Emit.adaptive_ok ENX.Sharing.optimal_tail ENX.Sharing.direct_ok ENX.Sharing.smaller_certificate ENX.Sharing.Emit.adaptive_quadratic ENX.Sharing.Emit.code_quadratic ENX.Sharing.Optimal.quadratic ENX.Sharing.tight_ok ENX.Sharing.quadratic_certificate ENX.Scan.strict_square ENX.Scan.weak_square ENX.Scan.Flat.Counted.algorithms_quintic ENX.Scan.Flat.quintic_lower ENX.Scan.Flat.sharp_list ENX.Scan.Flat.Fast.algorithms ENX.Scan.Flat.Jump.algorithms ENX.Scan.Flat.Jump.walk_fits ENX.Scan.Flat.Jump.allowance_le ENX.Scan.miss_spectrum ENX.Scan.denominator_test ENX.Scan.one_less ENX.Scan.least_depth ENX.Mesh.depth_iff ENX.Mesh.cutoff_ok ENX.Scan.Flat.Star.algorithms ENX.Scan.Flat.Packed.storage ENX.Scan.Flat.Packed.algorithms ENX.Scan.Fibres.count ENX.Scan.Fibres.exact_count ENX.Scan.Flat.Packed.sharp ENX.Scan.Flat.Packed.live_width ENX.Scan.Flat.Packed.small_output ENX.Binary.Stein.loop_ok ENX.Binary.Stein.reduce_ok ENX.Scan.Flat.Quick.algorithms ENX.Scan.Flat.Quick.live_width ENX.Scan.Flat.Quick.exponent ENX.Scan.Flat.Quick.separation ENX.Scan.Flat.Quick.receipt ENX.Scan.Flat.Quick.round_reserve ENX.Scan.Flat.Quick.family ENX.Scan.Flat.Quick.superquadratic ENX.Scan.Flat.Quick.no_quadratic ENX.Scan.Flat.Quick.Compact.sharp; do
  echo "Separate single-root export of $root"
  lake env leanexport Results -- "$root" > "$dir/roots.ndjson"
  test -s "$dir/roots.ndjson"
  lake env leanchecker --from-export "$dir/roots.ndjson"
  lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
  echo "$root replay passed."
done
