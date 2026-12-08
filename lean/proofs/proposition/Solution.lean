-- trureturing-ref: 16ce4fe3b8422b0542e46736327f4bcae9168545
import Target
import D5.S3.Combinatorics.Nonnesting.NonnestingRoyalLow

open PowerSeries
open D5.S3.Combinatorics

private theorem elizaldeLuoContains_iff (pattern word : List ℕ)
    (ranks : ∀ i, 1 ≤ i → i ≤ pattern.foldr max 0 → i ∈ pattern) :
    elizaldeLuoContains pattern word ↔ Nonnesting.NonnestingDefs.Occurs pattern word := by
  change elizaldeLuoContains pattern word ↔
    ArrowWilfDefs.Contains pattern [] (pattern.foldr max 0) word
  constructor
  · rintro ⟨letter, increasing, subseq⟩
    refine ⟨letter, increasing, ?_, subseq, by simp⟩
    intro i lower upper
    exact subseq.subset (List.mem_map_of_mem (ranks i lower upper))
  · rintro ⟨letter, increasing, _, subseq, _⟩
    exact ⟨letter, increasing, subseq⟩

private theorem elizaldeLuoAvoiders_eq (n : ℕ) :
    elizaldeLuoAvoiders n =
      Nonnesting.NonnestingDefs.avoiders n [[1, 1, 3, 2], [2, 2, 1, 3]] := by
  ext word
  unfold elizaldeLuoAvoiders Nonnesting.NonnestingDefs.avoiders
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  rw [elizaldeLuoContains_iff, elizaldeLuoContains_iff, elizaldeLuoContains_iff,
    elizaldeLuoContains_iff] <;> simp <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  have series_eq :
      elizaldeLuoOGF = Nonnesting.NonnestingDefs.gf [[1, 1, 3, 2], [2, 2, 1, 3]] := by
    simp only [elizaldeLuoOGF, Nonnesting.NonnestingDefs.gf, elizaldeLuoAvoiders_eq]
  have equation :
      X * elizaldeLuoOGF ^ 2 - (1 - X) ^ 2 * elizaldeLuoOGF + (1 - X) ^ 2 = 0 := by
    rw [series_eq]
    exact Nonnesting.NonnestingRoyalLow.result
  refine ⟨?_, equation⟩
  have at_zero := congrArg (constantCoeff (R := ℤ)) equation
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, constantCoeff_X,
    zero_mul, sub_zero, one_pow, one_mul, zero_sub] at at_zero
  omega
