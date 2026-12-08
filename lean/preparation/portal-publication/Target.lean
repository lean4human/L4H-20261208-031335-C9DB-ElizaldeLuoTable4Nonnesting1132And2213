import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic

open PowerSeries

/-- A classical occurrence is a sublist obtained by replacing the ranks in the pattern
with strictly increasing letters. All copies of a rank are replaced by the same letter. -/
def elizaldeLuoContains (pattern word : List ℕ) : Prop :=
  ∃ letter : ℕ → ℕ,
    (∀ i, 1 ≤ i → i < pattern.foldr max 0 → letter i < letter (i + 1)) ∧
    (pattern.map letter).Sublist word

/-- Doubled permutations avoiding the two nesting patterns and the two patterns of Table 4, row 2. -/
def elizaldeLuoAvoiders (n : ℕ) : Set (List ℕ) :=
  {word | word.Perm ((List.range' 1 n).flatMap fun a => [a, a]) ∧
    ¬ elizaldeLuoContains [1, 2, 2, 1] word ∧
    ¬ elizaldeLuoContains [2, 1, 1, 2] word ∧
    ¬ elizaldeLuoContains [1, 1, 3, 2] word ∧
    ¬ elizaldeLuoContains [2, 2, 1, 3] word}

/-- The coefficient of degree n counts the words on n distinct letters. -/
noncomputable def elizaldeLuoOGF : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((elizaldeLuoAvoiders n).ncard : ℤ)

/-- The quadratic form of the conjectured OGF, including the empty word at degree zero. -/
def wishpool_target_prop : Prop :=
  constantCoeff elizaldeLuoOGF = 1 ∧
    X * elizaldeLuoOGF ^ 2 - (1 - X) ^ 2 * elizaldeLuoOGF + (1 - X) ^ 2 = 0
