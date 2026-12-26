#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
lake build SumFree
bin="$(lean --print-prefix)/bin"
dir=.lake/verification
mkdir -p "$dir"
targets=(KLS.Reflection.rational_interval KLS.Reflection.open_interval
         KLS.Reflection.fixed_interval KLS.Reflection.sumset_bound
         KLS.Reflection.reflection_sum KLS.Reflection.cancellation
         KLS.Reflection.indicator_identity KLS.han_zhong_spacing
         KLS.Extrema.interval_max KLS.Extrema.minmax)
file="$dir/theorems.ndjson"
lake env "$bin/leanexport" SumFree -- "${targets[@]}" > "$file"
printf -v names '"%s",' "${targets[@]}"
cat > "$dir/axioms.json" <<JSON
{
  "use_stdin": true,
  "permitted_axioms": ["propext","Classical.choice","Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_declars": [${names%,}],
  "pp_options": {"proofs":false,"width":110},
  "pp_to_stdout": true
}
JSON
"$bin/nanoda_bin" "$dir/axioms.json" < "$file" | tee "$dir/checked.txt"
for decl in "${targets[@]}"; do
  grep -Fq "theorem $decl " "$dir/checked.txt"
done
"$bin/leanchecker" --from-export "$file"
if [[ "${1:-}" == "--all" ]]; then
  "$bin/leanchecker-paranoid" --from-export "$file"
  "$bin/lean4lean" --import "$file"
  "$bin/con-leche" --verified --jobs=2 "$file"
  "$bin/con-ron" --verified --jobs=2 "$file"
fi
echo "All requested replays passed for ${#targets[@]} targets."
