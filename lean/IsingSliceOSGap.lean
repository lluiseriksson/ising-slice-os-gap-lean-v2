import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# IsingSliceOSGap: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained machine-checked verification of:
1. Finite-dimensional Euclidean inner-product geometry (Cauchy-Schwarz, Pythagoras)
   over an arbitrary ordered field `F` on `Fin m -> F`.
2. Osterwalder-Schrader site/bond forms, `sqrt(w)` unitary boundary dressing,
   forced transfer operator `T_OS = D_w K`, exact Gibbs path-sum and partition
   identities, doubly-extended bulk Gibbs identities, and the sharp `beta < 0`
   bond reflection-positivity obstruction.
3. Abstract `VacuumTransfer` spectral-gap clustering (including `n = 0`), contraction
   of `T^N`, and division-free six-term connected correlation bounds.
4. Entrywise positive-cone propagation and `N`-uniform diagonal/off-diagonal
   denominator floors resolving odd-`N` spectral sign obstructions, yielding
   normalised Gibbs clustering and boundary-independent `N -> infty` limit state.
5. Doob `h`-transform reversible Markov chain (`pi = Omega^2`), `L`-uniform
   stationary clustering, summed susceptibility bound, and quantitative doubly-extended
   bulk Gibbs convergence to the stationary Markov state.
6. Self-contained Dobrushin single-site oscillation contraction, sharp spectral
   rate `r_* = 2 t_beta / (1 - 2 t_gamma) <= alpha`, geometric series ceiling,
   and rational interacting non-vacuity witness (`beta = gamma = 1/10`, `r_* <= 2/7`).

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-1PEAQQ7JWA8X19W4 (v2)
License: MIT
-/

namespace IsingSliceOSGap

open Lean.Grind

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

attribute [local instance] Classical.propDecidable

private theorem ite_true_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_false_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp [h]

/-- Canonical embedding of Nat into an ordered field F. -/
def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

/-- Natural-number power in an ordered field F. -/
def fpow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => a * fpow a n

/-- Ordered-field absolute value. -/
noncomputable def fabs (x : F) : F :=
  if (0 : F) ≤ x then x else -x

theorem fabs_nonneg (x : F) : (0 : F) ≤ fabs x := by
  unfold fabs
  by_cases h : (0 : F) ≤ x
  · rw [ite_true_of h]; exact h
  · rw [ite_false_of h]; grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fabs_eq_self {x : F} (hx : (0 : F) ≤ x) : fabs x = x := by
  unfold fabs; rw [ite_true_of hx]

theorem fabs_neg (x : F) : fabs (-x) = fabs x := by
  unfold fabs
  by_cases h : (0 : F) ≤ x
  · by_cases h2 : (0 : F) ≤ -x
    · rw [ite_true_of h2, ite_true_of h]; grind
    · rw [ite_false_of h2, ite_true_of h]; grind
  · have h2 : (0 : F) ≤ -x := by grind
    rw [ite_true_of h2, ite_false_of h]

theorem fabs_le_iff {x b : F} : fabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold fabs
  by_cases h : (0 : F) ≤ x
  · rw [ite_true_of h]; constructor <;> intro h1 <;> grind
  · rw [ite_false_of h]; constructor <;> intro h1 <;> grind

theorem le_fabs_self (x : F) : x ≤ fabs x := by
  unfold fabs
  by_cases h : (0 : F) ≤ x
  · rw [ite_true_of h]; grind
  · rw [ite_false_of h]; grind

theorem neg_le_fabs (x : F) : -x ≤ fabs x := by
  unfold fabs
  by_cases h : (0 : F) ≤ x
  · rw [ite_true_of h]; grind
  · rw [ite_false_of h]; grind

theorem fabs_add_le (x y : F) : fabs (x + y) ≤ fabs x + fabs y := by
  rw [fabs_le_iff]
  have hx1 := le_fabs_self x
  have hx2 := neg_le_fabs x
  have hy1 := le_fabs_self y
  have hy2 := neg_le_fabs y
  grind

theorem fabs_sub_le (x y : F) : fabs (x - y) ≤ fabs x + fabs y := by
  have h : x - y = x + (-y) := by grind
  rw [h, ← fabs_neg y]
  exact fabs_add_le x (-y)

theorem fabs_mul (x y : F) : fabs (x * y) = fabs x * fabs y := by
  unfold fabs
  by_cases hx : (0 : F) ≤ x
  · by_cases hy : (0 : F) ≤ y
    · have hxy : (0 : F) ≤ x * y := OrderedRing.mul_nonneg hx hy
      rw [ite_true_of hxy, ite_true_of hx, ite_true_of hy]
    · have hy' : (0 : F) ≤ -y := by grind
      have hxy' : (0 : F) ≤ x * (-y) := OrderedRing.mul_nonneg hx hy'
      by_cases hxy : (0 : F) ≤ x * y
      · rw [ite_true_of hxy, ite_true_of hx, ite_false_of hy]; grind
      · rw [ite_false_of hxy, ite_true_of hx, ite_false_of hy]; grind
  · have hx' : (0 : F) ≤ -x := by grind
    by_cases hy : (0 : F) ≤ y
    · have hxy' : (0 : F) ≤ (-x) * y := OrderedRing.mul_nonneg hx' hy
      by_cases hxy : (0 : F) ≤ x * y
      · rw [ite_true_of hxy, ite_false_of hx, ite_true_of hy]; grind
      · rw [ite_false_of hxy, ite_false_of hx, ite_true_of hy]; grind
    · have hy' : (0 : F) ≤ -y := by grind
      have hxy : (0 : F) ≤ (-x) * (-y) := OrderedRing.mul_nonneg hx' hy'
      have hxy2 : (0 : F) ≤ x * y := by grind
      rw [ite_true_of hxy2, ite_false_of hx, ite_false_of hy]; grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fabs_sq (x : F) : fabs x * fabs x = x * x := by
  unfold fabs
  by_cases h : (0 : F) ≤ x
  · rw [ite_true_of h]
  · rw [ite_false_of h]; grind

theorem sq_nonneg (x : F) : (0 : F) ≤ x * x := by
  by_cases h : (0 : F) ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have h' : (0 : F) ≤ -x := by grind
    have h2 := OrderedRing.mul_nonneg h' h'
    grind

theorem fabs_le_of_sq_le {x b : F} (hb : (0 : F) ≤ b) (hsq : x * x ≤ b * b) :
    fabs x ≤ b := by
  have habs_nn : (0 : F) ≤ fabs x := fabs_nonneg x
  by_cases hlt : b < fabs x
  · have h1 : (0 : F) < fabs x - b := by grind
    have h2 : (0 : F) < fabs x + b := by grind
    have h3 : (0 : F) < (fabs x - b) * (fabs x + b) := OrderedRing.mul_pos h1 h2
    have h4 : (fabs x - b) * (fabs x + b) = x * x - b * b := by
      have hs := fabs_sq x
      grind
    grind
  · grind

theorem mul_le_mul_of_nonneg {a b c d : F} (ha : (0 : F) ≤ a) (hc : (0 : F) ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have hb : (0 : F) ≤ b := by grind
  have h1 : (0 : F) ≤ (b - a) * c := OrderedRing.mul_nonneg (by grind) hc
  have h2 : (0 : F) ≤ b * (d - c) := OrderedRing.mul_nonneg hb (by grind)
  grind

theorem mul_le_mul_left_nn {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : (0 : F) ≤ c * (b - a) := OrderedRing.mul_nonneg hc (by grind)
  grind

theorem mul_le_mul_right_nn {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h : (0 : F) ≤ (b - a) * c := OrderedRing.mul_nonneg (by grind) hc
  grind

theorem div_pos_of_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) :
    (0 : F) < a / b := by
  have hinv : (0 : F) < b⁻¹ := by
    by_cases h : (0 : F) < b⁻¹
    · exact h
    · have hle : b⁻¹ ≤ 0 := by grind
      have hm : b * b⁻¹ ≤ b * 0 := mul_le_mul_left_nn (by grind) hle
      have hne : b ≠ 0 := by grind
      have h1 : b * b⁻¹ = 1 := Field.mul_inv_cancel hne
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      grind
  have hdef : a / b = a * b⁻¹ := by grind
  rw [hdef]
  exact OrderedRing.mul_pos ha hinv

theorem div_nonneg_of_nonneg_pos {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  have hinv : (0 : F) < b⁻¹ := by
    have h1 := div_pos_of_pos OrderedRing.zero_lt_one hb
    have h2 : (1 : F) / b = b⁻¹ := by grind
    grind
  have hdef : a / b = a * b⁻¹ := by grind
  rw [hdef]
  exact OrderedRing.mul_nonneg ha (by grind)

theorem div_le_div_right_pos {a b c : F} (hc : (0 : F) < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  have hinv : (0 : F) < c⁻¹ := by
    have h1 := div_pos_of_pos OrderedRing.zero_lt_one hc
    have h2 : (1 : F) / c = c⁻¹ := by grind
    grind
  have ha : a / c = a * c⁻¹ := by grind
  have hb : b / c = b * c⁻¹ := by grind
  rw [ha, hb]
  exact mul_le_mul_right_nn (by grind) hab

theorem div_le_div_left_pos {a b c : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : (0 : F) < c := by grind
  have hprod : (0 : F) < b * c := OrderedRing.mul_pos hb hc
  have hnum : (0 : F) ≤ a * (c - b) := OrderedRing.mul_nonneg ha (by grind)
  have hdiff : a / b - a / c = (a * (c - b)) / (b * c) := by
    have hbn : b ≠ 0 := by grind
    have hcn : c ≠ 0 := by grind
    grind
  have hnn := div_nonneg_of_nonneg_pos hnum hprod
  grind

theorem fabs_div_pos {a b : F} (hb : (0 : F) < b) :
    fabs (a / b) = fabs a / b := by
  have hinv_pos : (0 : F) < b⁻¹ := by
    have h1 := div_pos_of_pos OrderedRing.zero_lt_one hb
    have h2 : (1 : F) / b = b⁻¹ := by grind
    grind
  have h1 : a / b = a * b⁻¹ := by grind
  have h2 : fabs a / b = fabs a * b⁻¹ := by grind
  have hinv_nn : (0 : F) ≤ b⁻¹ := by grind
  rw [h1, h2, fabs_mul, fabs_eq_self hinv_nn]

theorem fpow_nonneg {a : F} (ha : (0 : F) ≤ a) : ∀ n : Nat, (0 : F) ≤ fpow a n
  | 0 => by unfold fpow; have := OrderedRing.zero_lt_one (R := F); grind
  | n + 1 => by unfold fpow; exact OrderedRing.mul_nonneg ha (fpow_nonneg ha n)

omit [Std.LawfulOrderLT F] in
theorem fpow_pos {a : F} (ha : (0 : F) < a) : ∀ n : Nat, (0 : F) < fpow a n
  | 0 => by unfold fpow; exact OrderedRing.zero_lt_one
  | n + 1 => by unfold fpow; exact OrderedRing.mul_pos ha (fpow_pos ha n)

theorem fpow_ne_zero {a : F} (ha : a ≠ 0) : ∀ n : Nat, fpow a n ≠ 0
  | 0 => by
    unfold fpow
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  | n + 1 => by
    unfold fpow
    have ih := fpow_ne_zero ha n
    intro h
    have h2 : a⁻¹ * (a * fpow a n) = a⁻¹ * 0 := by rw [h]
    have h3 : a⁻¹ * a = 1 := Field.inv_mul_cancel ha
    grind

theorem fpow_le_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) : ∀ n : Nat, fpow a n ≤ 1
  | 0 => by unfold fpow; grind
  | n + 1 => by
    unfold fpow
    have ih := fpow_le_one ha0 ha1 n
    have hnn := fpow_nonneg ha0 n
    have h1 := mul_le_mul_of_nonneg ha0 hnn ha1 ih
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = fpow a m * fpow a n := by
  induction m with
  | zero => simp [fpow]; grind
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h]
    simp only [fpow, ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fpow_mul_sq (a : F) (n : Nat) : fpow a n * fpow a n = fpow a (2 * n) := by
  have h : 2 * n = n + n := by omega
  rw [h, fpow_add]

/-! ### Finite sums over `Fin m` without Mathlib -/

/-- Finite sum of `f : Fin m -> F` over `{0, ..., m-1}`. -/
def finSum : (m : Nat) → (Fin m → F) → F
  | 0, _ => 0
  | m + 1, f => finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_zero (m : Nat) : finSum m (fun _ : Fin m => (0 : F)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_congr {m : Nat} {f g : Fin m → F} (h : ∀ i, f i = g i) :
    finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_add {m : Nat} (f g : Fin m → F) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_sub {m : Nat} (f g : Fin m → F) :
    finSum m (fun i => f i - g i) = finSum m f - finSum m g := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_mul_left {m : Nat} (c : F) (f : Fin m → F) :
    finSum m (fun i => c * f i) = c * finSum m f := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_mul_right {m : Nat} (f : Fin m → F) (c : F) :
    finSum m (fun i => f i * c) = finSum m f * c := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_nonneg {m : Nat} {f : Fin m → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finSum m f := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem finSum_pos_of_pos {m : Nat} (hm : 0 < m) {f : Fin m → F} (h : ∀ i, (0 : F) < f i) :
    (0 : F) < finSum m f := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [finSum]
    have h1 : (0 : F) ≤ finSum k (fun i => f i.castSucc) :=
      finSum_nonneg (fun i => by have := h i.castSucc; grind)
    have h2 : (0 : F) < f ⟨k, Nat.lt_succ_self k⟩ := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem finSum_le_finSum {m : Nat} {f g : Fin m → F} (h : ∀ i, f i ≤ g i) :
    finSum m f ≤ finSum m g := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem fabs_finSum_le {m : Nat} (f : Fin m → F) :
    fabs (finSum m f) ≤ finSum m (fun i => fabs (f i)) := by
  induction m with
  | zero =>
    simp only [finSum]
    have h0 : fabs (0 : F) = 0 := fabs_eq_self (by grind)
    grind
  | succ k ih =>
    simp only [finSum]
    have htri := fabs_add_le (finSum k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)
    grind

/-- Finite minimum of a nonempty `Fin (m+1) -> F` function. -/
noncomputable def finMin : (m : Nat) → (Fin (m + 1) → F) → F
  | 0, f => f ⟨0, Nat.lt_succ_self 0⟩
  | m + 1, f =>
    let prev := finMin m (fun i => f i.castSucc)
    let last := f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    if prev ≤ last then prev else last

theorem finMin_le : ∀ (m : Nat) (f : Fin (m + 1) → F) (i : Fin (m + 1)), finMin m f ≤ f i
  | 0, f, ⟨0, _⟩ => by simp [finMin]
  | m + 1, f, i => by
    simp only [finMin]
    by_cases hi : i.val < m + 1
    · have ih := finMin_le m (fun j => f j.castSucc) ⟨i.val, hi⟩
      have heq : f (Fin.castSucc ⟨i.val, hi⟩) = f i := by
        congr 1
      rw [heq] at ih
      by_cases hcmp : finMin m (fun j => f j.castSucc) ≤ f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      · rw [ite_true_of hcmp]; exact ih
      · rw [ite_false_of hcmp]; grind
    · have hlt := i.isLt; have heq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
      by_cases hcmp : finMin m (fun j => f j.castSucc) ≤ f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      · rw [ite_true_of hcmp]; exact hcmp
      · rw [ite_false_of hcmp]; grind

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finMin_pos : ∀ (m : Nat) (f : Fin (m + 1) → F),
    (∀ i, (0 : F) < f i) → (0 : F) < finMin m f
  | 0, f, hf => hf ⟨0, Nat.lt_succ_self 0⟩
  | m + 1, f, hf => by
    simp only [finMin]
    have h1 := finMin_pos m (fun j => f j.castSucc) (fun j => hf j.castSucc)
    have h2 := hf ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    by_cases hcmp : finMin m (fun j => f j.castSucc) ≤ f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    · rw [ite_true_of hcmp]; exact h1
    · rw [ite_false_of hcmp]; exact h2

/-! ## Section 1: Finite-Dimensional Euclidean Geometry (`Vec F m`, `Mat F m`) -/

abbrev Vec (F : Type) (m : Nat) := Fin m → F
abbrev Mat (F : Type) (m : Nat) := Fin m → Fin m → F

/-- Euclidean inner product on `Fin m -> F`. -/
def dot {m : Nat} (u v : Vec F m) : F :=
  finSum m (fun i => u i * v i)

/-- Matrix-vector product `(M v)_i = sum_j M_{i,j} v_j`. -/
def matVec {m : Nat} (M : Mat F m) (v : Vec F m) : Vec F m :=
  fun i => finSum m (fun j => M i j * v j)

/-- Matrix multiplication `(A B)_{i,k} = sum_j A_{i,j} B_{j,k}`. -/
def matMul {m : Nat} (A B : Mat F m) : Mat F m :=
  fun i k => finSum m (fun j => A i j * B j k)

/-- Identity matrix on `Fin m`. -/
def matId (m : Nat) : Mat F m :=
  fun i j => if i = j then 1 else 0

/-- Matrix power `M^n`. -/
def matPow {m : Nat} (M : Mat F m) : Nat → Mat F m
  | 0 => matId m
  | n + 1 => matMul M (matPow M n)

/-- Scalar multiple, addition, subtraction, pointwise product, constant-1 vector. -/
def vsmul {m : Nat} (c : F) (v : Vec F m) : Vec F m := fun i => c * v i
def vadd {m : Nat} (u v : Vec F m) : Vec F m := fun i => u i + v i
def vsub {m : Nat} (u v : Vec F m) : Vec F m := fun i => u i - v i
def vmul {m : Nat} (u v : Vec F m) : Vec F m := fun i => u i * v i
def constOne (m : Nat) : Vec F m := fun _ => 1

/-- Orthogonal projection of `v` onto `Omega^perp`. -/
def orthProj {m : Nat} (Ω v : Vec F m) : Vec F m :=
  vsub v (vsmul (dot Ω v) Ω)

/-- Projected transfer matrix `S_{i,j} = T_{i,j} - Omega_i Omega_j`. -/
def projectedOp {m : Nat} (T : Mat F m) (Ω : Vec F m) : Mat F m :=
  fun i j => T i j - Ω i * Ω j

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_comm {m : Nat} (u v : Vec F m) : dot u v = dot v u := by
  unfold dot; exact finSum_congr (fun i => by grind)

theorem dot_nonneg {m : Nat} (u : Vec F m) : (0 : F) ≤ dot u u := by
  unfold dot; exact finSum_nonneg (fun i => sq_nonneg (u i))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_add_left {m : Nat} (u v w : Vec F m) :
    dot (vadd u v) w = dot u w + dot v w := by
  unfold dot vadd; rw [← finSum_add]; exact finSum_congr (fun i => by grind)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_add_right {m : Nat} (u v w : Vec F m) :
    dot u (vadd v w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_sub_right {m : Nat} (u v w : Vec F m) :
    dot u (vsub v w) = dot u v - dot u w := by
  unfold dot vsub; rw [← finSum_sub]; exact finSum_congr (fun i => by grind)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_smul_left {m : Nat} (c : F) (u v : Vec F m) :
    dot (vsmul c u) v = c * dot u v := by
  unfold dot vsmul; rw [← finSum_mul_left]; exact finSum_congr (fun i => by grind)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_smul_right {m : Nat} (c : F) (u v : Vec F m) :
    dot u (vsmul c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matVec_id {m : Nat} (v : Vec F m) : matVec (matId (F := F) m) v = v := by
  funext i
  unfold matVec matId
  induction m with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum]
    by_cases hi : i.val < k
    · have hne : i ≠ ⟨k, Nat.lt_succ_self k⟩ := by intro h; rw [h] at hi; exact Nat.lt_irrefl k hi
      rw [ite_false_of hne]
      have hsub : finSum k (fun j : Fin k => (if i = j.castSucc then (1 : F) else 0) * v j.castSucc) =
          v i := by
        have h1 := ih (fun j : Fin k => v j.castSucc) ⟨i.val, hi⟩
        have hcongr : finSum k (fun j : Fin k => (if i = j.castSucc then (1 : F) else 0) * v j.castSucc) =
            finSum k (fun j : Fin k => (if (⟨i.val, hi⟩ : Fin k) = j then (1 : F) else 0) * v j.castSucc) := by
          apply finSum_congr; intro j
          by_cases he : (⟨i.val, hi⟩ : Fin k) = j
          · have he2 : i = j.castSucc := Fin.ext (by cases he; rfl)
            rw [ite_true_of he2, ite_true_of he]
          · have he2 : i ≠ j.castSucc := by
              intro h2; apply he; exact Fin.ext (by have := congrArg Fin.val h2; exact this)
            rw [ite_false_of he2, ite_false_of he]
        rw [hcongr, h1]
        congr 1
      rw [hsub]; grind
    · have hlt := i.isLt; have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, ite_true_of rfl]
      have hzero : finSum k (fun j : Fin k => (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then (1 : F) else 0) * v j.castSucc) = 0 := by
        have hstep : finSum k (fun j : Fin k => (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then (1 : F) else 0) * v j.castSucc) =
            finSum k (fun _ : Fin k => (0 : F)) := by
          apply finSum_congr; intro j
          have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; exact Nat.ne_of_gt j.isLt this
          simp only [hne, ↓reduceIte]; grind
        exact Eq.trans hstep (finSum_zero k)
      rw [hzero]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matVec_mul {m : Nat} (A B : Mat F m) (v : Vec F m) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  have h1 : finSum m (fun k => finSum m (fun j => A i j * B j k) * v k) =
      finSum m (fun k => finSum m (fun j => A i j * B j k * v k)) := by
    apply finSum_congr; intro k; rw [← finSum_mul_right]
  rw [h1, finSum_swap]
  apply finSum_congr; intro j
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matVec_pow_succ {m : Nat} (M : Mat F m) (n : Nat) (v : Vec F m) :
    matVec (matPow M (n + 1)) v = matVec M (matVec (matPow M n) v) := by
  simp only [matPow]; exact matVec_mul M (matPow M n) v

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matVec_add {m : Nat} (M : Mat F m) (u v : Vec F m) :
    matVec M (vadd u v) = vadd (matVec M u) (matVec M v) := by
  funext i; unfold matVec vadd; rw [← finSum_add]; exact finSum_congr (fun j => by grind)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matVec_smul {m : Nat} (M : Mat F m) (c : F) (v : Vec F m) :
    matVec M (vsmul c v) = vsmul c (matVec M v) := by
  funext i; unfold matVec vsmul; rw [← finSum_mul_left]; exact finSum_congr (fun j => by grind)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem dot_matVec_symm {m : Nat} {M : Mat F m} (hM : ∀ i j, M i j = M j i) (u v : Vec F m) :
    dot u (matVec M v) = dot (matVec M u) v := by
  unfold dot matVec
  have h1 : finSum m (fun i => u i * finSum m (fun j => M i j * v j)) =
      finSum m (fun i => finSum m (fun j => u i * (M i j * v j))) := by
    apply finSum_congr; intro i; rw [← finSum_mul_left]
  have h2 : finSum m (fun j => finSum m (fun i => M j i * u i) * v j) =
      finSum m (fun j => finSum m (fun i => (M j i * u i) * v j)) := by
    apply finSum_congr; intro j; rw [← finSum_mul_right]
  rw [h1, h2, finSum_swap]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  rw [hM i j]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matPow_symm {m : Nat} {M : Mat F m} (hM : ∀ i j, M i j = M j i) :
    ∀ k i j, matPow M k i j = matPow M k j i := by
  intro k
  induction k with
  | zero =>
    intro i j; simp only [matPow, matId]
    by_cases h : i = j
    · subst h; rfl
    · have h2 : j ≠ i := fun h' => h h'.symm
      rw [ite_false_of h, ite_false_of h2]
  | succ r ih =>
    intro i j
    have hcomm : ∀ a b, matMul M (matPow M r) a b = matMul (matPow M r) M a b := by
      clear i j ih
      induction r with
      | zero =>
        intro a b; simp only [matPow]
        have hL : matMul M (matId (F := F) m) a b = M a b := by
          unfold matMul matId
          have h1 : finSum m (fun j => M a j * (if j = b then 1 else 0)) =
              finSum m (fun j => (if b = j then 1 else 0) * M a j) := by
            apply finSum_congr; intro j
            by_cases h : j = b
            · subst h; simp; grind
            · have h2 : b ≠ j := fun h' => h h'.symm
              rw [ite_false_of h, ite_false_of h2]; grind
          rw [h1]
          exact congrFun (matVec_id (F := F) (fun j => M a j)) b
        have hR : matMul (matId (F := F) m) M a b = M a b := by
          unfold matMul matId
          exact congrFun (matVec_id (F := F) (fun j => M j b)) a
        rw [hL, hR]
      | succ s ihs =>
        intro a b
        simp only [matPow]
        unfold matMul
        have hstep : finSum m (fun j => M a j * finSum m (fun k => M j k * matPow M s k b)) =
            finSum m (fun j => M a j * finSum m (fun k => matPow M s j k * M k b)) := by
          apply finSum_congr; intro j; have hjb := ihs j b; unfold matMul at hjb; rw [hjb]
        rw [hstep]
        have h1 : finSum m (fun j => M a j * finSum m (fun k => matPow M s j k * M k b)) =
            finSum m (fun j => finSum m (fun k => M a j * (matPow M s j k * M k b))) := by
          apply finSum_congr; intro j; rw [← finSum_mul_left]
        have h2 : finSum m (fun k => finSum m (fun j => M a j * matPow M s j k) * M k b) =
            finSum m (fun k => finSum m (fun j => (M a j * matPow M s j k) * M k b)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
        rw [h1, h2, finSum_swap]
        apply finSum_congr; intro k
        apply finSum_congr; intro j; grind
    simp only [matPow]
    rw [hcomm j i]
    unfold matMul
    apply finSum_congr; intro k
    rw [hM i k, ih k j]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matVec_pow_add {m : Nat} (M : Mat F m) (a b : Nat) (v : Vec F m) :
    matVec (matPow M (a + b)) v = matVec (matPow M a) (matVec (matPow M b) v) := by
  induction a with
  | zero =>
    have h0 : 0 + b = b := by omega
    rw [h0]; simp only [matPow, matVec_id]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1, matVec_pow_succ, ih, ← matVec_pow_succ]

/-- Theorem 1: Finite-dimensional Cauchy-Schwarz inequality over an arbitrary ordered field F. -/
theorem finSum_cauchy_schwarz {m : Nat} (u v : Vec F m) :
    dot u v * dot u v ≤ dot u u * dot v v := by
  let a := dot u u
  let b := dot u v
  let c := dot v v
  have hc : (0 : F) ≤ c := dot_nonneg v
  by_cases hc0 : c = 0
  · have hv0 : ∀ i : Fin m, v i = 0 := by
      intro i
      by_cases hvi : v i = 0
      · exact hvi
      · exfalso
        have hsq_pos : (0 : F) < v i * v i := by
          by_cases hp : (0 : F) < v i
          · exact OrderedRing.mul_pos hp hp
          · have hn : (0 : F) < -v i := by grind
            have h2 := OrderedRing.mul_pos hn hn; grind
        have hge : v i * v i ≤ finSum m (fun j => v j * v j) := by
          clear hc hc0 hvi hsq_pos a b c u
          induction m with
          | zero => exact Fin.elim0 i
          | succ k ih =>
            simp only [finSum]
            by_cases hi : i.val < k
            · have hsub := ih (fun j => v j.castSucc) ⟨i.val, hi⟩
              have heq : v (Fin.castSucc ⟨i.val, hi⟩) = v i := by congr 1
              rw [heq] at hsub
              have hlast := sq_nonneg (v ⟨k, Nat.lt_succ_self k⟩)
              grind
            · have hlt := i.isLt; have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
              rw [heq]
              have hprev : (0 : F) ≤ finSum k (fun j => v j.castSucc * v j.castSucc) :=
                finSum_nonneg (fun j => sq_nonneg (v j.castSucc))
              grind
        have : dot v v = finSum m (fun j => v j * v j) := rfl
        grind
    have hb0 : dot u v = 0 := by
      unfold dot
      rw [← finSum_zero (F := F) m]
      exact finSum_congr (fun i => by rw [hv0 i]; grind)
    have hu0 := dot_nonneg u; change dot u v * dot u v ≤ dot u u * c; rw [hb0, hc0]; grind
  · have hcpos : (0 : F) < c := by grind
    let w : Vec F m := vsub (vsmul c u) (vsmul b v)
    have hwnn : (0 : F) ≤ dot w w := dot_nonneg w
    have hexp : dot w w = c * (a * c - b * b) := by
      have h1 : dot w w = dot (vsmul c u) (vsmul c u) - dot (vsmul c u) (vsmul b v) -
          dot (vsmul b v) (vsmul c u) + dot (vsmul b v) (vsmul b v) := by
        unfold w
        rw [dot_sub_right]
        rw [dot_comm (vsub (vsmul c u) (vsmul b v)) (vsmul c u), dot_sub_right]
        rw [dot_comm (vsub (vsmul c u) (vsmul b v)) (vsmul b v), dot_sub_right]
        rw [dot_comm (vsmul b v) (vsmul c u)]
        grind
      rw [h1]
      rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
          dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
      rw [dot_comm v u]
      grind
    rw [hexp] at hwnn
    have hdiv := div_nonneg_of_nonneg_pos hwnn hcpos
    have hcancel : c * (a * c - b * b) / c = a * c - b * b := by grind
    grind

/-- Theorem 2: Cauchy-Schwarz absolute-value bound from squared-norm certificates. -/
theorem abs_dot_le_of_norm_bounds {m : Nat} {u v : Vec F m} {nu nv : F}
    (hnu : (0 : F) ≤ nu) (hnv : (0 : F) ≤ nv)
    (hu : dot u u ≤ nu * nu) (hv : dot v v ≤ nv * nv) :
    fabs (dot u v) ≤ nu * nv := by
  have hcs := finSum_cauchy_schwarz u v
  have hprod := mul_le_mul_of_nonneg (dot_nonneg u) (dot_nonneg v) hu hv
  have hsq : dot u v * dot u v ≤ (nu * nv) * (nu * nv) := by grind
  exact fabs_le_of_sq_le (OrderedRing.mul_nonneg hnu hnv) hsq

/-- Theorem 3: Pythagoras orthogonal decomposition for a unit vector Omega (`dot Omega Omega = 1`). -/
theorem pythagoras_orth_decomp {m : Nat} {Ω v : Vec F m} (hΩ : dot Ω Ω = 1) :
    dot Ω (orthProj Ω v) = 0 ∧
    dot v v = dot (orthProj Ω v) (orthProj Ω v) + dot Ω v * dot Ω v ∧
    dot (orthProj Ω v) (orthProj Ω v) ≤ dot v v := by
  have horth : dot Ω (orthProj Ω v) = 0 := by
    unfold orthProj
    rw [dot_sub_right, dot_smul_right, hΩ]; grind
  have hpyth : dot v v = dot (orthProj Ω v) (orthProj Ω v) + dot Ω v * dot Ω v := by
    have hdecomp : v = vadd (orthProj Ω v) (vsmul (dot Ω v) Ω) := by
      funext i; unfold vadd orthProj vsub vsmul; grind
    conv => lhs; rw [hdecomp]
    rw [dot_add_left, dot_add_right, dot_add_right]
    rw [dot_smul_right, dot_smul_left, dot_smul_left, dot_smul_right]
    rw [dot_comm (orthProj Ω v) Ω, horth, hΩ]; grind
  have hsq := sq_nonneg (dot Ω v)
  exact ⟨horth, hpyth, by grind⟩

/-! ## Section 2: Osterwalder-Schrader Site/Bond Forms, Dressing Unitary, & Exact Gibbs Identities -/

/-- Boundary dressing operator `(qEmbed sw u)_i = sw_i * u_i` where `w_i = sw_i^2 > 0`. -/
def qEmbed {m : Nat} (sw : Vec F m) (u : Vec F m) : Vec F m :=
  fun i => sw i * u i

/-- Site bilinear form `siteForm sw u v = sum_i (u_i * v_i) / w_i` with `w_i = sw_i^2`. -/
def siteForm {m : Nat} (sw : Vec F m) (u v : Vec F m) : F :=
  finSum m (fun i => (u i * v i) / (sw i * sw i))

/-- Bond bilinear form `bondForm K u v = sum_{i,j} u_i K_{i,j} v_j`. -/
def bondForm {m : Nat} (K : Mat F m) (u v : Vec F m) : F :=
  dot u (matVec K v)

/-- Forced OS transfer operator `T_OS = D_w K`, `(transferOp sw K v)_i = w_i * (K v)_i`. -/
def transferOp {m : Nat} (sw : Vec F m) (K : Mat F m) : Mat F m :=
  fun i j => (sw i * sw i) * K i j

/-- Symmetrised kernel `S_{i,j} = sw_i * K_{i,j} * sw_j`. -/
def symKernel {m : Nat} (sw : Vec F m) (K : Mat F m) : Mat F m :=
  fun i j => sw i * K i j * sw j

/-- Perron-rescaled (tilted) transfer kernel `T_hat_{i,j} = S_{i,j} / lam`. -/
def tiltKernel {m : Nat} (sw : Vec F m) (K : Mat F m) (lam : F) : Mat F m :=
  fun i j => symKernel sw K i j / lam

/-- Raw unnormalised Gibbs path vector and path sum `S_N(A, B)`. -/
def gibbsPathVec {m : Nat} (sw : Vec F m) (K : Mat F m) : Nat → Vec F m → Vec F m
  | 0, B => fun i => (sw i * sw i) * B i
  | N + 1, B => fun i => (sw i * sw i) * finSum m (fun j => K i j * gibbsPathVec sw K N B j)

def gibbsPathSum {m : Nat} (sw : Vec F m) (K : Mat F m) (N : Nat) (A B : Vec F m) : F :=
  dot A (gibbsPathVec sw K N B)

/-- Raw Gibbs partition function `Z_N = S_N(1, 1)`. -/
def gibbsPartition {m : Nat} (sw : Vec F m) (K : Mat F m) (N : Nat) : F :=
  gibbsPathSum sw K N (constOne m) (constOne m)

/-- Doubly-extended finite-slab Gibbs two-point sum on `{-M1, ..., N + M2}` with free temporal boundaries. -/
def bulkGibbsSum {m : Nat} (sw : Vec F m) (K : Mat F m) (M1 N M2 : Nat) (f g : Vec F m) : F :=
  let rightVec : Vec F m := gibbsPathVec sw K M2 (constOne m)
  let midVec : Vec F m := gibbsPathVec sw K N (fun j => g j * (rightVec j / (sw j * sw j)))
  gibbsPathSum sw K M1 (constOne m) (fun i => f i * (midVec i / (sw i * sw i)))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 4 (A1): Unitary isometry of `sqrt(w)` boundary dressing between Euclidean `dot` and `siteForm`. -/
theorem siteForm_qEmbed {m : Nat} {sw : Vec F m} (hsw : ∀ i, sw i ≠ 0) (u v : Vec F m) :
    siteForm sw (qEmbed sw u) (qEmbed sw v) = dot u v := by
  unfold siteForm qEmbed dot
  apply finSum_congr; intro i
  have hi := hsw i
  have hsq : sw i * sw i ≠ 0 := by
    intro h
    have h2 : (sw i)⁻¹ * (sw i * sw i) = (sw i)⁻¹ * 0 := by rw [h]
    have h3 : (sw i)⁻¹ * sw i = 1 := Field.inv_mul_cancel hi
    grind
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 5: Forced transfer operator `T_OS = D_w K` satisfies `siteForm u (T_OS v) = bondForm K u v`
    and is self-adjoint for `siteForm` whenever `K` is symmetric. -/
theorem transferOp_unique_and_selfAdjoint {m : Nat} {sw : Vec F m} (hsw : ∀ i, sw i ≠ 0)
    (K : Mat F m) (u v : Vec F m) :
    siteForm sw u (matVec (transferOp sw K) v) = bondForm K u v ∧
    ((∀ i j, K i j = K j i) →
      siteForm sw (matVec (transferOp sw K) u) v = siteForm sw u (matVec (transferOp sw K) v)) := by
  have hforce : ∀ x y : Vec F m, siteForm sw x (matVec (transferOp sw K) y) = bondForm K x y := by
    intro x y
    unfold siteForm bondForm dot matVec transferOp
    apply finSum_congr; intro i
    have hi := hsw i
    have hsq : sw i * sw i ≠ 0 := by
      intro h
      have h2 : (sw i)⁻¹ * (sw i * sw i) = (sw i)⁻¹ * 0 := by rw [h]
      have h3 : (sw i)⁻¹ * sw i = 1 := Field.inv_mul_cancel hi
      grind
    have hcongr : finSum m (fun j => sw i * sw i * K i j * y j) =
        finSum m (fun j => sw i * sw i * (K i j * y j)) :=
      finSum_congr (fun j => by grind)
    rw [hcongr, finSum_mul_left]
    grind
  refine ⟨hforce u v, ?_⟩
  intro hK
  have h1 := hforce u v
  have h2 := hforce v u
  have hsym_site : ∀ x y : Vec F m, siteForm sw x y = siteForm sw y x := by
    intro x y; unfold siteForm; exact finSum_congr (fun i => by grind)
  rw [hsym_site, h2, h1]
  unfold bondForm
  rw [dot_comm, dot_matVec_symm hK]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 6 (A2): Exact one-step intertwining `T_OS (Q u) = Q (S u)`. -/
theorem transferOp_qEmbed {m : Nat} (sw : Vec F m) (K : Mat F m) (u : Vec F m) :
    matVec (transferOp sw K) (qEmbed sw u) = qEmbed sw (matVec (symKernel sw K) u) := by
  funext i
  unfold matVec transferOp qEmbed symKernel
  rw [← finSum_mul_left]
  apply finSum_congr; intro j; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 7 (A3): Exact `n`-step iterated intertwining `T_OS^n (Q u) = Q (S^n u)`. -/
theorem transferOp_iterate_qEmbed {m : Nat} (sw : Vec F m) (K : Mat F m) (n : Nat) (u : Vec F m) :
    matVec (matPow (transferOp sw K) n) (qEmbed sw u) =
      qEmbed sw (matVec (matPow (symKernel sw K) n) u) := by
  induction n with
  | zero => simp only [matPow, matVec_id]
  | succ k ih =>
    rw [matVec_pow_succ, ih, transferOp_qEmbed, ← matVec_pow_succ]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 8 (B0): Exact Perron scalar factoring `S^N u = lam^N * T_hat^N u` for `lam != 0`. -/
theorem symKernel_pow_eq_smul_tiltKernel_pow {m : Nat} (sw : Vec F m) (K : Mat F m)
    {lam : F} (hlam : lam ≠ 0) (N : Nat) (u : Vec F m) :
    matVec (matPow (symKernel sw K) N) u =
      vsmul (fpow lam N) (matVec (matPow (tiltKernel sw K lam) N) u) := by
  induction N with
  | zero =>
    simp only [matPow, matVec_id, fpow]
    funext i; unfold vsmul; grind
  | succ k ih =>
    rw [matVec_pow_succ, ih, matVec_smul, matVec_pow_succ]
    funext i; unfold vsmul matVec tiltKernel; simp only [fpow]
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro j; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Helper: `gibbsPathVec sw K N B = qEmbed sw (matVec (matPow (symKernel sw K) N) (qEmbed sw B))`. -/
theorem gibbsPathVec_eq_qEmbed_symPow {m : Nat} (sw : Vec F m) (K : Mat F m) (N : Nat) (B : Vec F m) :
    gibbsPathVec sw K N B =
      qEmbed sw (matVec (matPow (symKernel sw K) N) (qEmbed sw B)) := by
  induction N with
  | zero =>
    funext i
    simp only [gibbsPathVec, matPow, matVec_id, qEmbed]; grind
  | succ k ih =>
    funext i
    simp only [gibbsPathVec]
    rw [ih, matVec_pow_succ]
    unfold qEmbed matVec symKernel
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro j; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 9 (B1): Exact identification of the unnormalised Gibbs two-point path sum against `T_hat^N`. -/
theorem gibbsPathSum_eq_inner_pow {m : Nat} (sw : Vec F m) (K : Mat F m)
    {lam : F} (hlam : lam ≠ 0) (N : Nat) (A B : Vec F m) :
    gibbsPathSum sw K N A B =
      fpow lam N * dot (qEmbed sw A) (matVec (matPow (tiltKernel sw K lam) N) (qEmbed sw B)) := by
  unfold gibbsPathSum
  rw [gibbsPathVec_eq_qEmbed_symPow, symKernel_pow_eq_smul_tiltKernel_pow sw K hlam]
  unfold dot qEmbed vsmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 10 (B2): Exact identification of the unnormalised Gibbs partition function against `T_hat^N`. -/
theorem gibbsPartition_eq_inner_pow {m : Nat} (sw : Vec F m) (K : Mat F m)
    {lam : F} (hlam : lam ≠ 0) (N : Nat) :
    gibbsPartition sw K N =
      fpow lam N * dot (qEmbed sw (constOne m))
        (matVec (matPow (tiltKernel sw K lam) N) (qEmbed sw (constOne m))) :=
  gibbsPathSum_eq_inner_pow sw K hlam N (constOne m) (constOne m)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 11: Exact doubly-extended finite-slab Gibbs identity connecting bulk slabs to `T_hat`. -/
theorem bulkGibbs_exact_identity {m : Nat} {sw : Vec F m} (hsw : ∀ i, sw i ≠ 0)
    (K : Mat F m) (hK : ∀ i j, K i j = K j i) {lam : F} (hlam : lam ≠ 0)
    (M1 N M2 : Nat) (f g : Vec F m) :
    let T := tiltKernel sw K lam
    let q1 := qEmbed sw (constOne m)
    bulkGibbsSum sw K M1 N M2 f g =
      fpow lam (M1 + N + M2) *
        dot (matVec (matPow T M1) q1)
          (vmul f (matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)))) := by
  intro T q1
  have hT_symm : ∀ i j, T i j = T j i := by
    intro i j; unfold T tiltKernel symKernel; rw [hK i j]; grind
  have hcancel : ∀ (i : Fin m) (x : F), sw i * ((sw i * x) / (sw i * sw i)) = x := by
    intro i x
    have hi := hsw i
    have hsq : sw i * sw i ≠ 0 := by
      intro h
      have h2 : (sw i)⁻¹ * (sw i * sw i) = (sw i)⁻¹ * 0 := by rw [h]
      have h3 : (sw i)⁻¹ * sw i = 1 := Field.inv_mul_cancel hi
      grind
    grind
  unfold bulkGibbsSum
  rw [gibbsPathSum_eq_inner_pow sw K hlam]
  have hright : qEmbed sw (fun j => g j * (gibbsPathVec sw K M2 (constOne m) j / (sw j * sw j))) =
      vsmul (fpow lam M2) (vmul g (matVec (matPow T M2) q1)) := by
    funext j
    rw [gibbsPathVec_eq_qEmbed_symPow, symKernel_pow_eq_smul_tiltKernel_pow sw K hlam]
    change sw j * (g j * (sw j * (fpow lam M2 * matVec (matPow T M2) q1 j) / (sw j * sw j))) =
      fpow lam M2 * (g j * matVec (matPow T M2) q1 j)
    have hc := hcancel j (fpow lam M2 * matVec (matPow T M2) q1 j)
    have h1 : sw j * (g j * (sw j * (fpow lam M2 * matVec (matPow T M2) q1 j) / (sw j * sw j))) =
        g j * (sw j * (sw j * (fpow lam M2 * matVec (matPow T M2) q1 j) / (sw j * sw j))) := by grind
    rw [h1, hc]; grind
  have hmid : qEmbed sw (fun i => f i * (gibbsPathVec sw K N (fun j => g j * (gibbsPathVec sw K M2 (constOne m) j / (sw j * sw j))) i / (sw i * sw i))) =
      vsmul (fpow lam (N + M2)) (vmul f (matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)))) := by
    funext i
    rw [gibbsPathVec_eq_qEmbed_symPow, symKernel_pow_eq_smul_tiltKernel_pow sw K hlam, hright, matVec_smul]
    change sw i * (f i * (sw i * (fpow lam N * (fpow lam M2 * matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)) i)) / (sw i * sw i))) =
      fpow lam (N + M2) * (f i * matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)) i)
    have hc := hcancel i (fpow lam N * (fpow lam M2 * matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)) i))
    have h1 : sw i * (f i * (sw i * (fpow lam N * (fpow lam M2 * matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)) i)) / (sw i * sw i))) =
        f i * (sw i * (sw i * (fpow lam N * (fpow lam M2 * matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)) i)) / (sw i * sw i))) := by grind
    rw [h1, hc, fpow_add]; grind
  rw [hmid, matVec_smul, dot_smul_right]
  change fpow lam M1 * (fpow lam (N + M2) * dot q1 (matVec (matPow T M1) (vmul f (matVec (matPow T N) (vmul g (matVec (matPow T M2) q1)))))) =
    fpow lam (M1 + N + M2) * dot (matVec (matPow T M1) q1) (vmul f (matVec (matPow T N) (vmul g (matVec (matPow T M2) q1))))
  rw [dot_matVec_symm (matPow_symm hT_symm M1)]
  rw [fpow_add lam (M1 + N) M2, fpow_add lam M1 N, fpow_add lam N M2]; grind

/-- Theorem 12: Sharp reflection-positivity dichotomy on the 2-state (`L = 1`) temporal kernel
    `K = [[a, b], [b, a]]` (`a = exp(beta), b = exp(-beta)`): bond reflection positivity holds
    if and only if `a >= b` (`beta >= 0`), and fails strictly at `u = (1, -1)` whenever `a < b` (`beta < 0`). -/
theorem bondForm_beta_neg_obstruction_L1 (a b : F) :
    let K : Mat F 2 := fun i j => if i = j then a else b
    let uMinus : Vec F 2 := fun i => if i.val = 0 then 1 else -1
    bondForm K uMinus uMinus = (1 + 1) * (a - b) ∧
    (a < b → bondForm K uMinus uMinus < 0) ∧
    ((0 : F) ≤ a + b → b ≤ a → ∀ u : Vec F 2, (0 : F) ≤ bondForm K u u) := by
  intro K uMinus
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2pos : (0 : F) < (1 : F) + 1 := by grind
  have hexpand : ∀ u : Vec F 2,
      bondForm K u u = a * (u ⟨0, by omega⟩ * u ⟨0, by omega⟩ + u ⟨1, by omega⟩ * u ⟨1, by omega⟩) +
        (1 + 1) * b * (u ⟨0, by omega⟩ * u ⟨1, by omega⟩) := by
    intro u
    unfold bondForm dot matVec K
    simp only [finSum]
    have hneq01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by decide
    have hneq10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by decide
    have hcast0 : (⟨0, by omega⟩ : Fin 1).castSucc = (⟨0, by omega⟩ : Fin 2) := rfl
    simp only [hcast0, ↓reduceIte, ite_false_of hneq01, ite_false_of hneq10]
    grind
  have hval : bondForm K uMinus uMinus = (1 + 1) * (a - b) := by
    rw [hexpand uMinus]
    have hu0 : uMinus ⟨0, by omega⟩ = 1 := rfl
    have hu1 : uMinus ⟨1, by omega⟩ = -1 := rfl
    rw [hu0, hu1]; grind
  refine ⟨hval, ?_, ?_⟩
  · intro hab
    rw [hval]
    have hneg : (0 : F) < b - a := by grind
    have hp := OrderedRing.mul_pos h2pos hneg
    grind
  · intro hsum hba u
    rw [hexpand u]
    let x := u ⟨0, by omega⟩
    let y := u ⟨1, by omega⟩
    have hsq1 : (0 : F) ≤ (x + y) * (x + y) := sq_nonneg (x + y)
    have hsq2 : (0 : F) ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have ht1 : (0 : F) ≤ (a + b) * ((x + y) * (x + y)) := OrderedRing.mul_nonneg hsum hsq1
    have ht2 : (0 : F) ≤ (a - b) * ((x - y) * (x - y)) := OrderedRing.mul_nonneg (by grind) hsq2
    have hid : (1 + 1) * (a * (x * x + y * y) + (1 + 1) * b * (x * y)) =
        (a + b) * ((x + y) * (x + y)) + (a - b) * ((x - y) * (x - y)) := by grind
    have htot : (0 : F) ≤ (1 + 1) * (a * (x * x + y * y) + (1 + 1) * b * (x * y)) := by grind
    have hdiv := div_nonneg_of_nonneg_pos htot h2pos
    have hcancel : (1 + 1) * (a * (x * x + y * y) + (1 + 1) * b * (x * y)) / (1 + 1) =
        a * (x * x + y * y) + (1 + 1) * b * (x * y) := by grind
    grind

/-! ## Section 3: Abstract `VacuumTransfer` Spectral-Gap & Six-Term Connected Algebra -/

/-- Explicit bundled structure for a finite-dimensional self-adjoint vacuum transfer operator. -/
structure VacuumTransfer (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] (m : Nat) where
  T : Mat F m
  Ω : Vec F m
  symm : ∀ i j, T i j = T j i
  unit : dot Ω Ω = 1
  fix : matVec T Ω = Ω

theorem projectedOp_apply {m : Nat} (vt : VacuumTransfer F m) (v : Vec F m) :
    matVec (projectedOp vt.T vt.Ω) v = vsub (matVec vt.T v) (vsmul (dot vt.Ω v) vt.Ω) := by
  funext i
  unfold matVec projectedOp vsub vsmul dot
  have h1 : finSum m (fun j => (vt.T i j - vt.Ω i * vt.Ω j) * v j) =
      finSum m (fun j => vt.T i j * v j - vt.Ω i * (vt.Ω j * v j)) :=
    finSum_congr (fun j => by grind)
  rw [h1, finSum_sub, finSum_mul_left]; grind

theorem projectedOp_on_orth {m : Nat} (vt : VacuumTransfer F m) {v : Vec F m}
    (hv : dot vt.Ω v = 0) :
    matVec (projectedOp vt.T vt.Ω) v = matVec vt.T v ∧ dot vt.Ω (matVec vt.T v) = 0 := by
  have h1 : matVec (projectedOp vt.T vt.Ω) v = matVec vt.T v := by
    rw [projectedOp_apply, hv]
    funext i; unfold vsub vsmul; grind
  have h2 : dot vt.Ω (matVec vt.T v) = 0 := by
    rw [dot_matVec_symm vt.symm, vt.fix, hv]
  exact ⟨h1, h2⟩

/-- Theorem 13: Spectral decomposition of `T^n v = <Omega, v> Omega + S^n v_perp` for all `n >= 0`. -/
theorem projected_pow_intertwine {m : Nat} (vt : VacuumTransfer F m) (v : Vec F m) :
    ∀ n : Nat,
      matVec (matPow vt.T n) v =
        vadd (vsmul (dot vt.Ω v) vt.Ω) (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) ∧
      dot vt.Ω (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) = 0 := by
  intro n
  induction n with
  | zero =>
    simp only [matPow, matVec_id]
    refine ⟨?_, (pythagoras_orth_decomp vt.unit).1⟩
    funext i; simp only [vadd, vsmul, orthProj, vsub]; grind
  | succ k ih =>
    rcases ih with ⟨hdec, horth⟩
    rw [matVec_pow_succ, hdec, matVec_add, matVec_smul, vt.fix, matVec_pow_succ]
    have hstep := projectedOp_on_orth vt horth
    rw [hstep.1]
    exact ⟨rfl, hstep.2⟩

/-- Theorem 14: Iterated operator-norm bound `‖S^n w‖^2 <= r^{2n} ‖w‖^2` and contraction `‖T^n w‖^2 <= ‖w‖^2`. -/
theorem projected_pow_normSq_le {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
      (r * r) * dot w w) :
    (∀ (n : Nat) (w : Vec F m),
      dot (matVec (matPow (projectedOp vt.T vt.Ω) n) w) (matVec (matPow (projectedOp vt.T vt.Ω) n) w) ≤
        (fpow r n * fpow r n) * dot w w) ∧
    (r ≤ 1 → ∀ (n : Nat) (w : Vec F m),
      dot (matVec (matPow vt.T n) w) (matVec (matPow vt.T n) w) ≤ dot w w) := by
  have hS : ∀ (n : Nat) (w : Vec F m),
      dot (matVec (matPow (projectedOp vt.T vt.Ω) n) w) (matVec (matPow (projectedOp vt.T vt.Ω) n) w) ≤
        (fpow r n * fpow r n) * dot w w := by
    intro n
    induction n with
    | zero =>
      intro w; simp only [matPow, matVec_id, fpow]; grind
    | succ k ih =>
      intro w
      rw [matVec_pow_succ]
      have h1 := hgap (matVec (matPow (projectedOp vt.T vt.Ω) k) w)
      have h2 := ih w
      have hr2 : (0 : F) ≤ r * r := OrderedRing.mul_nonneg hr hr
      have h3 := mul_le_mul_left_nn hr2 h2
      have h4 : fpow r (k + 1) * fpow r (k + 1) = (r * r) * (fpow r k * fpow r k) := by
        simp only [fpow]; grind
      rw [h4]; grind
  refine ⟨hS, ?_⟩
  intro hr1 n w
  rcases projected_pow_intertwine vt w n with ⟨hdec, horth⟩
  rw [hdec]
  have hpyth_out : dot (vadd (vsmul (dot vt.Ω w) vt.Ω) (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω w)))
      (vadd (vsmul (dot vt.Ω w) vt.Ω) (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω w))) =
      dot vt.Ω w * dot vt.Ω w +
      dot (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω w))
        (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω w)) := by
    rw [dot_add_left, dot_add_right, dot_add_right]
    rw [dot_smul_left, dot_smul_right, vt.unit, dot_smul_left, dot_smul_right]
    rw [dot_comm _ vt.Ω, horth]; grind
  rw [hpyth_out]
  have hSn := hS n (orthProj vt.Ω w)
  have hrn_le1 : fpow r n ≤ 1 := fpow_le_one hr hr1 n
  have hrn_nn : (0 : F) ≤ fpow r n := fpow_nonneg hr n
  have hrn2_le1 : fpow r n * fpow r n ≤ 1 := by
    have := mul_le_mul_of_nonneg hrn_nn hrn_nn hrn_le1 hrn_le1; grind
  have hwnn : (0 : F) ≤ dot (orthProj vt.Ω w) (orthProj vt.Ω w) := dot_nonneg _
  have hle_perp : (fpow r n * fpow r n) * dot (orthProj vt.Ω w) (orthProj vt.Ω w) ≤
      dot (orthProj vt.Ω w) (orthProj vt.Ω w) := by
    have := mul_le_mul_right_nn hwnn hrn2_le1; grind
  have hpyth_in := (pythagoras_orth_decomp vt.unit (v := w)).2.1
  grind

/-- Theorem 15: Mixed connected-correlator bound for ALL `n >= 0` including `n = 0`. -/
theorem mixed_connCorr_bound {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
      (r * r) * dot w w)
    {u v : Vec F m} {nu nv : F} (hnu : (0 : F) ≤ nu) (hnv : (0 : F) ≤ nv)
    (hu : dot u u ≤ nu * nu) (hv : dot v v ≤ nv * nv) (n : Nat) :
    fabs (dot u (matVec (matPow vt.T n) v) - dot vt.Ω u * dot vt.Ω v) ≤
      nu * nv * fpow r n := by
  rcases projected_pow_intertwine vt v n with ⟨hdec, horth⟩
  have hid : dot u (matVec (matPow vt.T n) v) - dot vt.Ω u * dot vt.Ω v =
      dot (orthProj vt.Ω u) (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) := by
    rw [hdec, dot_add_right, dot_smul_right, dot_comm u vt.Ω]
    have hu_dec : dot u (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) =
        dot (orthProj vt.Ω u) (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) := by
      let w := matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)
      have hw : dot vt.Ω w = 0 := horth
      show dot u w = dot (orthProj vt.Ω u) w
      unfold orthProj
      rw [dot_comm (vsub u (vsmul (dot vt.Ω u) vt.Ω)) w, dot_sub_right, dot_smul_right,
          dot_comm w vt.Ω, hw, dot_comm w u]
      grind
    rw [hu_dec]; grind
  rw [hid]
  have hu_perp : dot (orthProj vt.Ω u) (orthProj vt.Ω u) ≤ nu * nu := by
    have := (pythagoras_orth_decomp vt.unit (v := u)).2.2; grind
  have hv_perp : dot (orthProj vt.Ω v) (orthProj vt.Ω v) ≤ nv * nv := by
    have := (pythagoras_orth_decomp vt.unit (v := v)).2.2; grind
  have hSn := (projected_pow_normSq_le vt hr hgap).1 n (orthProj vt.Ω v)
  have hrn_nn : (0 : F) ≤ fpow r n := fpow_nonneg hr n
  have hSn_bound : dot (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v))
      (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) ≤
      (nv * fpow r n) * (nv * fpow r n) := by
    have hrn2_nn : (0 : F) ≤ fpow r n * fpow r n := OrderedRing.mul_nonneg hrn_nn hrn_nn
    have h1 := mul_le_mul_left_nn hrn2_nn hv_perp
    grind
  have hcs := abs_dot_le_of_norm_bounds hnu (OrderedRing.mul_nonneg hnv hrn_nn) hu_perp hSn_bound
  grind

/-- Theorem 16: Division-free six-term connected correlation bound on a generic finite Hilbert space. -/
theorem six_term_connected_bound {m : Nat} (vt : VacuumTransfer F m) {r : F}
    (hr0 : (0 : F) ≤ r) (hr1 : r ≤ 1)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
      (r * r) * dot w w)
    {qA qB q1 : Vec F m} {nA nB n1 : F}
    (hnA : (0 : F) ≤ nA) (hnB : (0 : F) ≤ nB) (hn1 : (0 : F) ≤ n1)
    (hA : dot qA qA ≤ nA * nA) (hB : dot qB qB ≤ nB * nB) (h1 : dot q1 q1 ≤ n1 * n1)
    (N : Nat) :
    let Fop := fun u v => dot u (matVec (matPow vt.T N) v)
    fabs (Fop q1 q1 * Fop qA qB - Fop qA q1 * Fop q1 qB) ≤
      nc 6 * nA * nB * (n1 * n1) * fpow r N := by
  intro Fop
  let a := dot vt.Ω qA
  let b := dot vt.Ω qB
  let c := dot vt.Ω q1
  let e11 := Fop q1 q1 - c * c
  let eAB := Fop qA qB - a * b
  let eA1 := Fop qA q1 - a * c
  let e1B := Fop q1 qB - c * b
  have hring : Fop q1 q1 * Fop qA qB - Fop qA q1 * Fop q1 qB =
      (c * c) * eAB + (a * b) * e11 + e11 * eAB - (c * b) * eA1 - (a * c) * e1B - eA1 * e1B := by
    grind
  rw [hring]
  have hΩ1 : dot vt.Ω vt.Ω ≤ (1 : F) * 1 := by rw [vt.unit]; grind
  have h01 : (0 : F) ≤ (1 : F) := by have := OrderedRing.zero_lt_one (R := F); grind
  have ha : fabs a ≤ nA := by
    have := abs_dot_le_of_norm_bounds h01 hnA hΩ1 hA; grind
  have hb : fabs b ≤ nB := by
    have := abs_dot_le_of_norm_bounds h01 hnB hΩ1 hB; grind
  have hc : fabs c ≤ n1 := by
    have := abs_dot_le_of_norm_bounds h01 hn1 hΩ1 h1; grind
  have he11 : fabs e11 ≤ n1 * n1 * fpow r N := mixed_connCorr_bound vt hr0 hgap hn1 hn1 h1 h1 N
  have heAB : fabs eAB ≤ nA * nB * fpow r N := mixed_connCorr_bound vt hr0 hgap hnA hnB hA hB N
  have heA1 : fabs eA1 ≤ nA * n1 * fpow r N := mixed_connCorr_bound vt hr0 hgap hnA hn1 hA h1 N
  have he1B : fabs e1B ≤ n1 * nB * fpow r N := mixed_connCorr_bound vt hr0 hgap hn1 hnB h1 hB N
  have hrN_nn : (0 : F) ≤ fpow r N := fpow_nonneg hr0 N
  have hrN_le1 : fpow r N ≤ 1 := fpow_le_one hr0 hr1 N
  let B := nA * nB * (n1 * n1) * fpow r N
  have ht1 : fabs ((c * c) * eAB) ≤ B := by
    rw [fabs_mul, fabs_mul]
    have hcc := mul_le_mul_of_nonneg (fabs_nonneg c) (fabs_nonneg c) hc hc
    have h := mul_le_mul_of_nonneg (OrderedRing.mul_nonneg (fabs_nonneg c) (fabs_nonneg c)) (fabs_nonneg eAB) hcc heAB
    grind
  have ht2 : fabs ((a * b) * e11) ≤ B := by
    rw [fabs_mul, fabs_mul]
    have hab := mul_le_mul_of_nonneg (fabs_nonneg a) (fabs_nonneg b) ha hb
    have h := mul_le_mul_of_nonneg (OrderedRing.mul_nonneg (fabs_nonneg a) (fabs_nonneg b)) (fabs_nonneg e11) hab he11
    grind
  have ht3 : fabs (e11 * eAB) ≤ B := by
    rw [fabs_mul]
    have h := mul_le_mul_of_nonneg (fabs_nonneg e11) (fabs_nonneg eAB) he11 heAB
    have h1n : (0 : F) ≤ nA * nB * (n1 * n1) * fpow r N :=
      OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hnA hnB) (OrderedRing.mul_nonneg hn1 hn1)) hrN_nn
    have hle := mul_le_mul_left_nn h1n hrN_le1
    grind
  have ht4 : fabs ((c * b) * eA1) ≤ B := by
    rw [fabs_mul, fabs_mul]
    have hcb := mul_le_mul_of_nonneg (fabs_nonneg c) (fabs_nonneg b) hc hb
    have h := mul_le_mul_of_nonneg (OrderedRing.mul_nonneg (fabs_nonneg c) (fabs_nonneg b)) (fabs_nonneg eA1) hcb heA1
    grind
  have ht5 : fabs ((a * c) * e1B) ≤ B := by
    rw [fabs_mul, fabs_mul]
    have hac := mul_le_mul_of_nonneg (fabs_nonneg a) (fabs_nonneg c) ha hc
    have h := mul_le_mul_of_nonneg (OrderedRing.mul_nonneg (fabs_nonneg a) (fabs_nonneg c)) (fabs_nonneg e1B) hac he1B
    grind
  have ht6 : fabs (eA1 * e1B) ≤ B := by
    rw [fabs_mul]
    have h := mul_le_mul_of_nonneg (fabs_nonneg eA1) (fabs_nonneg e1B) heA1 he1B
    have h1n : (0 : F) ≤ nA * nB * (n1 * n1) * fpow r N :=
      OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hnA hnB) (OrderedRing.mul_nonneg hn1 hn1)) hrN_nn
    have hle := mul_le_mul_left_nn h1n hrN_le1
    grind
  have htri1 := fabs_sub_le ((c * c) * eAB + (a * b) * e11 + e11 * eAB - (c * b) * eA1 - (a * c) * e1B) (eA1 * e1B)
  have htri2 := fabs_sub_le ((c * c) * eAB + (a * b) * e11 + e11 * eAB - (c * b) * eA1) ((a * c) * e1B)
  have htri3 := fabs_sub_le ((c * c) * eAB + (a * b) * e11 + e11 * eAB) ((c * b) * eA1)
  have htri4 := fabs_add_le ((c * c) * eAB + (a * b) * e11) (e11 * eAB)
  have htri5 := fabs_add_le ((c * c) * eAB) ((a * b) * e11)
  have hnc6 : (nc 6 : F) = 1 + 1 + 1 + 1 + 1 + 1 := by simp [nc]; grind
  rw [hnc6]; grind

/-- Theorem 17: Raw Gibbs-level division-free connected correlation bound. -/
theorem gibbs_six_term_connected_uniform {m : Nat} (sw : Vec F m) (K : Mat F m)
    (hK : ∀ i j, K i j = K j i) {lam : F} (hlam : (0 : F) < lam)
    {Ω : Vec F m} (hΩ_unit : dot Ω Ω = 1)
    (hΩ_fix : matVec (tiltKernel sw K lam) Ω = Ω)
    {r : F} (hr0 : (0 : F) ≤ r) (hr1 : r ≤ 1)
    (hgap : ∀ w : Vec F m,
      dot (matVec (projectedOp (tiltKernel sw K lam) Ω) w)
          (matVec (projectedOp (tiltKernel sw K lam) Ω) w) ≤ (r * r) * dot w w)
    {A B : Vec F m} {nA nB n1 : F}
    (hnA : (0 : F) ≤ nA) (hnB : (0 : F) ≤ nB) (hn1 : (0 : F) ≤ n1)
    (hA : dot (qEmbed sw A) (qEmbed sw A) ≤ nA * nA)
    (hB : dot (qEmbed sw B) (qEmbed sw B) ≤ nB * nB)
    (h1 : dot (qEmbed sw (constOne m)) (qEmbed sw (constOne m)) ≤ n1 * n1)
    (N : Nat) :
    fabs (gibbsPartition sw K N * gibbsPathSum sw K N A B -
      gibbsPathSum sw K N A (constOne m) * gibbsPathSum sw K N (constOne m) B) ≤
      fpow lam (2 * N) * (nc 6 * nA * nB * (n1 * n1) * fpow r N) := by
  have hlam_ne : lam ≠ 0 := by grind
  rw [gibbsPartition_eq_inner_pow sw K hlam_ne N,
      gibbsPathSum_eq_inner_pow sw K hlam_ne N A B,
      gibbsPathSum_eq_inner_pow sw K hlam_ne N A (constOne m),
      gibbsPathSum_eq_inner_pow sw K hlam_ne N (constOne m) B]
  let vt : VacuumTransfer F m := {
    T := tiltKernel sw K lam
    Ω := Ω
    symm := fun i j => by unfold tiltKernel symKernel; rw [hK i j]; grind
    unit := hΩ_unit
    fix := hΩ_fix
  }
  have hsix := six_term_connected_bound vt hr0 hr1 hgap hnA hnB hn1 hA hB h1 N
  have hfac : fpow lam N * dot (qEmbed sw (constOne m)) (matVec (matPow vt.T N) (qEmbed sw (constOne m))) *
        (fpow lam N * dot (qEmbed sw A) (matVec (matPow vt.T N) (qEmbed sw B))) -
        fpow lam N * dot (qEmbed sw A) (matVec (matPow vt.T N) (qEmbed sw (constOne m))) *
        (fpow lam N * dot (qEmbed sw (constOne m)) (matVec (matPow vt.T N) (qEmbed sw B))) =
      fpow lam (2 * N) *
        (dot (qEmbed sw (constOne m)) (matVec (matPow vt.T N) (qEmbed sw (constOne m))) *
          dot (qEmbed sw A) (matVec (matPow vt.T N) (qEmbed sw B)) -
         dot (qEmbed sw A) (matVec (matPow vt.T N) (qEmbed sw (constOne m))) *
          dot (qEmbed sw (constOne m)) (matVec (matPow vt.T N) (qEmbed sw B))) := by
    rw [← fpow_mul_sq]; grind
  rw [hfac, fabs_mul]
  have hlam2N_nn : (0 : F) ≤ fpow lam (2 * N) := fpow_nonneg (by grind) (2 * N)
  rw [fabs_eq_self hlam2N_nn]
  exact mul_le_mul_left_nn hlam2N_nn hsix

/-! ## Section 4: Positive-Cone Denominator Floors, Normalised Gibbs Decay, & Infinite-Time Limit State -/

/-- Theorem 18: Entrywise positive-cone propagation `c * Omega <= M^n v` for ALL `n` (even and odd). -/
theorem cone_propagation {m : Nat} {M : Mat F m} (hM : ∀ i j, (0 : F) ≤ M i j)
    {Ω v : Vec F m} (hfix : matVec M Ω = Ω) {c : F}
    (hc : ∀ i, c * Ω i ≤ v i) :
    ∀ (n : Nat) (i : Fin m), c * Ω i ≤ matVec (matPow M n) v i := by
  intro n
  induction n with
  | zero =>
    intro i; simp only [matPow, matVec_id]; exact hc i
  | succ k ih =>
    intro i
    rw [matVec_pow_succ]
    have hstep : matVec M (vsmul c Ω) i ≤ matVec M (matVec (matPow M k) v) i := by
      unfold matVec vsmul
      apply finSum_le_finSum; intro j
      exact mul_le_mul_left_nn (hM i j) (ih j)
    rw [matVec_smul, hfix] at hstep
    exact hstep

/-- Theorem 19: Diagonal positive-cone denominator floor `0 < f <= <M^n v, v>` uniform in `n`. -/
theorem inner_pow_floor_diag {m : Nat} {M : Mat F (m + 1)} (hM : ∀ i j, (0 : F) ≤ M i j)
    {Ω v : Vec F (m + 1)} (hfix : matVec M Ω = Ω) (hunit : dot Ω Ω = 1)
    (hΩ_pos : ∀ i, (0 : F) < Ω i) (hv_pos : ∀ i, (0 : F) < v i) :
    let c := finMin m (fun i => v i / Ω i)
    (0 : F) < c * c ∧ ∀ n : Nat, c * c ≤ dot (matVec (matPow M n) v) v := by
  intro c
  have hc_pos : (0 : F) < c := finMin_pos m (fun i => v i / Ω i) (fun i => div_pos_of_pos (hv_pos i) (hΩ_pos i))
  have hc_le : ∀ i, c * Ω i ≤ v i := by
    intro i
    have hle := finMin_le m (fun j => v j / Ω j) i
    have hΩnn : (0 : F) ≤ Ω i := by have := hΩ_pos i; grind
    have hmul := mul_le_mul_right_nn hΩnn hle
    have hne : Ω i ≠ 0 := by have := hΩ_pos i; grind
    have hcancel : (v i / Ω i) * Ω i = v i := by grind
    grind
  refine ⟨OrderedRing.mul_pos hc_pos hc_pos, ?_⟩
  intro n
  have hprop := cone_propagation hM hfix hc_le n
  have h1 : dot (vsmul c Ω) (vsmul c Ω) ≤ dot (matVec (matPow M n) v) v := by
    unfold dot vsmul
    apply finSum_le_finSum; intro i
    have hnn : (0 : F) ≤ c * Ω i := OrderedRing.mul_nonneg (by grind) (by have := hΩ_pos i; grind)
    exact mul_le_mul_of_nonneg hnn hnn (hprop i) (hc_le i)
  rw [dot_smul_left, dot_smul_right, hunit] at h1
  grind

/-- Theorem 20: Off-diagonal positive-cone denominator floor `0 < c * <Omega, v> <= <M^n u, v>` uniform in `n`. -/
theorem inner_pow_floor_offdiag {m : Nat} {M : Mat F (m + 1)} (hM : ∀ i j, (0 : F) ≤ M i j)
    {Ω u v : Vec F (m + 1)} (hfix : matVec M Ω = Ω)
    (hΩ_pos : ∀ i, (0 : F) < Ω i) (hu_pos : ∀ i, (0 : F) < u i) (hv_pos : ∀ i, (0 : F) < v i) :
    let c := finMin m (fun i => u i / Ω i)
    (0 : F) < c * dot Ω v ∧ ∀ n : Nat, c * dot Ω v ≤ dot (matVec (matPow M n) u) v := by
  intro c
  have hc_pos : (0 : F) < c := finMin_pos m (fun i => u i / Ω i) (fun i => div_pos_of_pos (hu_pos i) (hΩ_pos i))
  have hc_le : ∀ i, c * Ω i ≤ u i := by
    intro i
    have hle := finMin_le m (fun j => u j / Ω j) i
    have hΩnn : (0 : F) ≤ Ω i := by have := hΩ_pos i; grind
    have hmul := mul_le_mul_right_nn hΩnn hle
    have hne : Ω i ≠ 0 := by have := hΩ_pos i; grind
    have hcancel : (u i / Ω i) * Ω i = u i := by grind
    grind
  have hdot_pos : (0 : F) < dot Ω v :=
    finSum_pos_of_pos (Nat.succ_pos m) (fun i => OrderedRing.mul_pos (hΩ_pos i) (hv_pos i))
  refine ⟨OrderedRing.mul_pos hc_pos hdot_pos, ?_⟩
  intro n
  have hprop := cone_propagation hM hfix hc_le n
  have h1 : dot (vsmul c Ω) v ≤ dot (matVec (matPow M n) u) v := by
    unfold dot vsmul
    apply finSum_le_finSum; intro i
    exact mul_le_mul_right_nn (by have := hv_pos i; grind) (hprop i)
  rw [dot_smul_left] at h1
  exact h1

/-- Theorem 21: Normalised Gibbs connected two-point clustering at every time depth `N` (even and odd). -/
theorem normalised_gibbs_clustering {m : Nat} (sw : Vec F (m + 1)) (K : Mat F (m + 1))
    (hK : ∀ i j, K i j = K j i) (hK_nn : ∀ i j, (0 : F) ≤ K i j)
    (hsw_pos : ∀ i, (0 : F) < sw i) {lam : F} (hlam : (0 : F) < lam)
    {Ω : Vec F (m + 1)} (hΩ_pos : ∀ i, (0 : F) < Ω i) (hΩ_unit : dot Ω Ω = 1)
    (hΩ_fix : matVec (tiltKernel sw K lam) Ω = Ω)
    {r : F} (hr0 : (0 : F) ≤ r) (hr1 : r ≤ 1)
    (hgap : ∀ w : Vec F (m + 1),
      dot (matVec (projectedOp (tiltKernel sw K lam) Ω) w)
          (matVec (projectedOp (tiltKernel sw K lam) Ω) w) ≤ (r * r) * dot w w)
    {A B : Vec F (m + 1)} {nA nB n1 : F}
    (hnA : (0 : F) ≤ nA) (hnB : (0 : F) ≤ nB) (hn1 : (0 : F) ≤ n1)
    (hA : dot (qEmbed sw A) (qEmbed sw A) ≤ nA * nA)
    (hB : dot (qEmbed sw B) (qEmbed sw B) ≤ nB * nB)
    (h1 : dot (qEmbed sw (constOne (m + 1))) (qEmbed sw (constOne (m + 1))) ≤ n1 * n1) :
    let q1 := qEmbed sw (constOne (m + 1))
    let f := finMin m (fun i => q1 i / Ω i) * finMin m (fun i => q1 i / Ω i)
    (0 : F) < f ∧
    ∀ N : Nat,
      (0 : F) < gibbsPartition sw K N ∧
      fabs (gibbsPathSum sw K N A B / gibbsPartition sw K N -
        (gibbsPathSum sw K N A (constOne (m + 1)) / gibbsPartition sw K N) *
        (gibbsPathSum sw K N (constOne (m + 1)) B / gibbsPartition sw K N)) ≤
        (nc 6 * nA * nB * (n1 * n1) / (f * f)) * fpow r N := by
  intro q1 f
  have hT_nn : ∀ i j, (0 : F) ≤ tiltKernel sw K lam i j := by
    intro i j; unfold tiltKernel symKernel
    exact div_nonneg_of_nonneg_pos
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by have := hsw_pos i; grind) (hK_nn i j))
        (by have := hsw_pos j; grind)) hlam
  have hq1_pos : ∀ i, (0 : F) < q1 i := by
    intro i; unfold q1 qEmbed constOne; have := hsw_pos i; grind
  have hfloor := inner_pow_floor_diag hT_nn hΩ_fix hΩ_unit hΩ_pos hq1_pos
  refine ⟨hfloor.1, ?_⟩
  intro N
  have hlam_ne : lam ≠ 0 := by grind
  have hlamN_pos : (0 : F) < fpow lam N := fpow_pos hlam N
  have hZN_eq := gibbsPartition_eq_inner_pow sw K hlam_ne N
  have hT_symm : ∀ i j, tiltKernel sw K lam i j = tiltKernel sw K lam j i := by
    intro i j; unfold tiltKernel symKernel; rw [hK i j]; grind
  have hden_ge : f ≤ dot q1 (matVec (matPow (tiltKernel sw K lam) N) q1) := by
    rw [dot_comm]; exact hfloor.2 N
  have hden_pos : (0 : F) < dot q1 (matVec (matPow (tiltKernel sw K lam) N) q1) := by
    have := hfloor.1; grind
  have hZN_pos : (0 : F) < gibbsPartition sw K N := by
    rw [hZN_eq]; exact OrderedRing.mul_pos hlamN_pos hden_pos
  refine ⟨hZN_pos, ?_⟩
  have hZN_ne : gibbsPartition sw K N ≠ 0 := by grind
  have hquot : gibbsPathSum sw K N A B / gibbsPartition sw K N -
      (gibbsPathSum sw K N A (constOne (m + 1)) / gibbsPartition sw K N) *
      (gibbsPathSum sw K N (constOne (m + 1)) B / gibbsPartition sw K N) =
      (gibbsPartition sw K N * gibbsPathSum sw K N A B -
        gibbsPathSum sw K N A (constOne (m + 1)) * gibbsPathSum sw K N (constOne (m + 1)) B) /
        (gibbsPartition sw K N * gibbsPartition sw K N) := by grind
  rw [hquot, fabs_div_pos (OrderedRing.mul_pos hZN_pos hZN_pos)]
  have hsix := gibbs_six_term_connected_uniform sw K hK hlam hΩ_unit hΩ_fix hr0 hr1 hgap hnA hnB hn1 hA hB h1 N
  have hZN2_ge : fpow lam (2 * N) * (f * f) ≤ gibbsPartition sw K N * gibbsPartition sw K N := by
    rw [hZN_eq, ← fpow_mul_sq]
    have hff := mul_le_mul_of_nonneg (by have := hfloor.1; grind) (by have := hfloor.1; grind) hden_ge hden_ge
    have hlam2_nn : (0 : F) ≤ fpow lam N * fpow lam N := OrderedRing.mul_nonneg (by grind) (by grind)
    have hm := mul_le_mul_left_nn hlam2_nn hff
    grind
  have hstep1 := div_le_div_right_pos (OrderedRing.mul_pos hZN_pos hZN_pos) hsix
  have hnum_nn : (0 : F) ≤ fpow lam (2 * N) * (nc 6 * nA * nB * (n1 * n1) * fpow r N) := by
    have hnc6 : (0 : F) ≤ nc 6 := by simp [nc]; have := OrderedRing.zero_lt_one (R := F); grind
    exact OrderedRing.mul_nonneg (fpow_nonneg (by grind) (2 * N))
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hnc6 hnA) hnB)
        (OrderedRing.mul_nonneg hn1 hn1)) (fpow_nonneg hr0 N))
  have hstep2 := div_le_div_left_pos hnum_nn
    (OrderedRing.mul_pos (fpow_pos hlam (2 * N)) (OrderedRing.mul_pos hfloor.1 hfloor.1)) hZN2_ge
  have hcancel : fpow lam (2 * N) * (nc 6 * nA * nB * (n1 * n1) * fpow r N) /
      (fpow lam (2 * N) * (f * f)) = (nc 6 * nA * nB * (n1 * n1) / (f * f)) * fpow r N := by
    have hl2 : fpow lam (2 * N) ≠ 0 := fpow_ne_zero hlam_ne (2 * N)
    have hf2 : f * f ≠ 0 := by have := OrderedRing.mul_pos hfloor.1 hfloor.1; grind
    grind
  grind

/-- Theorem 22: Generic ratio approximation and boundary-independent `N -> infty` vacuum limit state. -/
theorem inner_ratio_approx {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr0 : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
      (r * r) * dot w w)
    {qA qB q1 : Vec F m} {nA nB n1 d : F}
    (hnA : (0 : F) ≤ nA) (hnB : (0 : F) ≤ nB) (hn1 : (0 : F) ≤ n1)
    (hA : dot qA qA ≤ nA * nA) (hB : dot qB qB ≤ nB * nB) (h1 : dot q1 q1 ≤ n1 * n1)
    (hd : (0 : F) < d) (hΩ1 : (0 : F) < dot vt.Ω q1)
    (N : Nat) (hden : d ≤ dot q1 (matVec (matPow vt.T N) qB)) :
    fabs (dot qA (matVec (matPow vt.T N) qB) / dot q1 (matVec (matPow vt.T N) qB) -
      dot vt.Ω qA / dot vt.Ω q1) ≤
      (nc 2 * nA * nB * n1 / (d * dot vt.Ω q1)) * fpow r N := by
  let num := dot qA (matVec (matPow vt.T N) qB)
  let den := dot q1 (matVec (matPow vt.T N) qB)
  let a := dot vt.Ω qA
  let b := dot vt.Ω qB
  let c := dot vt.Ω q1
  have hden_pos : (0 : F) < den := by grind
  have hden_ne : den ≠ 0 := by grind
  have hc_ne : c ≠ 0 := by grind
  have hdiff : num / den - a / c = (c * (num - a * b) - a * (den - c * b)) / (den * c) := by grind
  rw [hdiff, fabs_div_pos (OrderedRing.mul_pos hden_pos hΩ1)]
  have hΩ1_norm : dot vt.Ω vt.Ω ≤ (1 : F) * 1 := by rw [vt.unit]; grind
  have h01 : (0 : F) ≤ (1 : F) := by have := OrderedRing.zero_lt_one (R := F); grind
  have ha : fabs a ≤ nA := by have := abs_dot_le_of_norm_bounds h01 hnA hΩ1_norm hA; grind
  have hc : fabs c ≤ n1 := by have := abs_dot_le_of_norm_bounds h01 hn1 hΩ1_norm h1; grind
  have heAB : fabs (num - a * b) ≤ nA * nB * fpow r N := mixed_connCorr_bound vt hr0 hgap hnA hnB hA hB N
  have he1B : fabs (den - c * b) ≤ n1 * nB * fpow r N := mixed_connCorr_bound vt hr0 hgap hn1 hnB h1 hB N
  have htri := fabs_sub_le (c * (num - a * b)) (a * (den - c * b))
  have ht1 : fabs (c * (num - a * b)) ≤ nA * nB * n1 * fpow r N := by
    rw [fabs_mul]
    have h := mul_le_mul_of_nonneg (fabs_nonneg c) (fabs_nonneg (num - a * b)) hc heAB
    grind
  have ht2 : fabs (a * (den - c * b)) ≤ nA * nB * n1 * fpow r N := by
    rw [fabs_mul]
    have h := mul_le_mul_of_nonneg (fabs_nonneg a) (fabs_nonneg (den - c * b)) ha he1B
    grind
  have hnc2 : (nc 2 : F) = 1 + 1 := by simp [nc]; grind
  have hnum_le : fabs (c * (num - a * b) - a * (den - c * b)) ≤ nc 2 * nA * nB * n1 * fpow r N := by
    rw [hnc2]; grind
  have hstep1 := div_le_div_right_pos (OrderedRing.mul_pos hden_pos hΩ1) hnum_le
  have hnum_nn : (0 : F) ≤ nc 2 * nA * nB * n1 * fpow r N := by
    have h2nn : (0 : F) ≤ nc 2 := by rw [hnc2]; grind
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h2nn hnA) hnB) hn1) (fpow_nonneg hr0 N)
  have hden_c_ge : d * c ≤ den * c := mul_le_mul_right_nn (by grind) hden
  have hstep2 := div_le_div_left_pos hnum_nn (OrderedRing.mul_pos hd hΩ1) hden_c_ge
  have hrearr : nc 2 * nA * nB * n1 * fpow r N / (d * c) = (nc 2 * nA * nB * n1 / (d * c)) * fpow r N := by
    have hdc : d * c ≠ 0 := by have := OrderedRing.mul_pos hd hΩ1; grind
    grind
  grind

/-! ## Section 5: Doob `h`-Transform Reversible Markov Chain, Volume-Uniform Stationary Clustering, & Bulk Limit -/

/-- Doob `h`-transform Markov kernel `P_{i,j} = T_{i,j} * Omega_j / Omega_i`. -/
def groundKernel {m : Nat} (T : Mat F m) (Ω : Vec F m) : Mat F m :=
  fun i j => T i j * Ω j / Ω i

/-- Ground-state probability measure `pi_i = Omega_i^2`. -/
def stationaryMeasure {m : Nat} (Ω : Vec F m) : Vec F m :=
  fun i => Ω i * Ω i

/-- Vacuum dressing map `(dressVac Omega f)_i = Omega_i * f_i`. -/
def dressVac {m : Nat} (Ω f : Vec F m) : Vec F m :=
  fun i => Ω i * f i

/-- Stationary expectation `E_pi[f] = sum_i pi_i f_i`. -/
def expPi {m : Nat} (Ω f : Vec F m) : F :=
  dot (stationaryMeasure Ω) f

/-- Theorem 23: The Doob `h`-transform `P` is nonnegative, stochastic, reversible for `pi = Omega^2`,
    and `pi` is a probability measure. -/
theorem groundKernel_stochastic_and_reversible {m : Nat} (vt : VacuumTransfer F m)
    (hT_nn : ∀ i j, (0 : F) ≤ vt.T i j) (hΩ_pos : ∀ i, (0 : F) < vt.Ω i) :
    (∀ i j, (0 : F) ≤ groundKernel vt.T vt.Ω i j) ∧
    (∀ i, finSum m (fun j => groundKernel vt.T vt.Ω i j) = 1) ∧
    (∀ i j, stationaryMeasure vt.Ω i * groundKernel vt.T vt.Ω i j =
      stationaryMeasure vt.Ω j * groundKernel vt.T vt.Ω j i) ∧
    finSum m (stationaryMeasure vt.Ω) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; unfold groundKernel
    exact div_nonneg_of_nonneg_pos (OrderedRing.mul_nonneg (hT_nn i j) (by have := hΩ_pos j; grind)) (hΩ_pos i)
  · intro i; unfold groundKernel
    have h1 : finSum m (fun j => vt.T i j * vt.Ω j / vt.Ω i) =
        finSum m (fun j => vt.T i j * vt.Ω j) / vt.Ω i := by
      have hne : vt.Ω i ≠ 0 := by have := hΩ_pos i; grind
      have hdef : ∀ x : F, x / vt.Ω i = x * (vt.Ω i)⁻¹ := fun x => by grind
      have hcongr : finSum m (fun j => vt.T i j * vt.Ω j / vt.Ω i) =
          finSum m (fun j => (vt.T i j * vt.Ω j) * (vt.Ω i)⁻¹) :=
        finSum_congr (fun j => hdef _)
      rw [hcongr, finSum_mul_right, ← hdef]
    rw [h1]
    have hfix_i : finSum m (fun j => vt.T i j * vt.Ω j) = vt.Ω i := congrFun vt.fix i
    rw [hfix_i]
    have hne : vt.Ω i ≠ 0 := by have := hΩ_pos i; grind
    grind
  · intro i j; unfold stationaryMeasure groundKernel
    have hi : vt.Ω i ≠ 0 := by have := hΩ_pos i; grind
    have hj : vt.Ω j ≠ 0 := by have := hΩ_pos j; grind
    rw [vt.symm i j]; grind
  · exact vt.unit

/-- Theorem 24: Exact intertwining `T^N (U_Omega f) = U_Omega (P^N f)` and stationary expectation identities. -/
theorem groundKernel_intertwining {m : Nat} (vt : VacuumTransfer F m)
    (hΩ_pos : ∀ i, (0 : F) < vt.Ω i) (f g : Vec F m) (N : Nat) :
    matVec (matPow vt.T N) (dressVac vt.Ω f) =
      dressVac vt.Ω (matVec (matPow (groundKernel vt.T vt.Ω) N) f) ∧
    expPi vt.Ω (vmul f (matVec (matPow (groundKernel vt.T vt.Ω) N) g)) =
      dot (dressVac vt.Ω f) (matVec (matPow vt.T N) (dressVac vt.Ω g)) ∧
    expPi vt.Ω f = dot vt.Ω (dressVac vt.Ω f) := by
  have hstep : ∀ u : Vec F m,
      matVec vt.T (dressVac vt.Ω u) = dressVac vt.Ω (matVec (groundKernel vt.T vt.Ω) u) := by
    intro u; funext i
    unfold matVec dressVac groundKernel
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    have hi : vt.Ω i ≠ 0 := by have := hΩ_pos i; grind
    grind
  have hpow : ∀ (k : Nat) (u : Vec F m),
      matVec (matPow vt.T k) (dressVac vt.Ω u) =
        dressVac vt.Ω (matVec (matPow (groundKernel vt.T vt.Ω) k) u) := by
    intro k
    induction k with
    | zero => intro u; simp only [matPow, matVec_id]
    | succ s ih =>
      intro u; rw [matVec_pow_succ, ih u, hstep, ← matVec_pow_succ]
  refine ⟨hpow N f, ?_, ?_⟩
  · rw [hpow N g]
    unfold expPi stationaryMeasure dot vmul dressVac
    exact finSum_congr (fun i => by grind)
  · unfold expPi stationaryMeasure dot dressVac
    exact finSum_congr (fun i => by grind)

/-- Theorem 25: Extent-independent `L^infty -> L^2(pi)` norm bound `‖U_Omega f‖^2 <= K_f^2`. -/
theorem norm_dressVac_sq_le {m : Nat} {Ω f : Vec F m} (hunit : dot Ω Ω = 1)
    {Kf : F} (_hKf : (0 : F) ≤ Kf) (hf : ∀ i, fabs (f i) ≤ Kf) :
    dot (dressVac Ω f) (dressVac Ω f) ≤ Kf * Kf := by
  have h1 : dot (dressVac Ω f) (dressVac Ω f) ≤ finSum m (fun i => (Ω i * Ω i) * (Kf * Kf)) := by
    unfold dot dressVac
    apply finSum_le_finSum; intro i
    have hf2 : f i * f i ≤ Kf * Kf := by
      have hsq := fabs_sq (f i)
      have hm := mul_le_mul_of_nonneg (fabs_nonneg (f i)) (fabs_nonneg (f i)) (hf i) (hf i)
      grind
    have hΩ2 : (0 : F) ≤ Ω i * Ω i := sq_nonneg (Ω i)
    have hmul := mul_le_mul_left_nn hΩ2 hf2
    grind
  rw [finSum_mul_right] at h1
  have hsum : finSum m (fun i => Ω i * Ω i) = 1 := hunit
  rw [hsum] at h1; grind

/-- Helper: partial geometric sum `sum_{k < M} r^k <= 1 / (1 - r)` for `0 <= r < 1`. -/
theorem geom_partial_sum_le {r : F} (hr0 : (0 : F) ≤ r) (hr1 : r < 1) :
    ∀ M : Nat, finSum M (fun k : Fin M => fpow r k.val) ≤ 1 / (1 - r) := by
  intro M
  have h1r_pos : (0 : F) < 1 - r := by grind
  have hid : (1 - r) * finSum M (fun k : Fin M => fpow r k.val) = 1 - fpow r M := by
    induction M with
    | zero => simp [finSum, fpow]; grind
    | succ k ih =>
      simp only [finSum]
      have hcast : finSum k (fun i : Fin k => fpow r i.castSucc.val) =
          finSum k (fun i : Fin k => fpow r i.val) := rfl
      rw [hcast]
      have hexp : (1 - r) * (finSum k (fun i : Fin k => fpow r i.val) + fpow r k) =
          (1 - r) * finSum k (fun i : Fin k => fpow r i.val) + (1 - r) * fpow r k := by grind
      rw [hexp, ih]
      simp only [fpow]; grind
  have hrM_nn : (0 : F) ≤ fpow r M := fpow_nonneg hr0 M
  have hle : (1 - r) * finSum M (fun k : Fin M => fpow r k.val) ≤ 1 := by grind
  have hdiv := div_le_div_right_pos h1r_pos hle
  have hcancel : (1 - r) * finSum M (fun k : Fin M => fpow r k.val) / (1 - r) =
      finSum M (fun k : Fin M => fpow r k.val) := by
    have hne : 1 - r ≠ 0 := by grind
    grind
  grind

/-- Theorem 26: Volume-uniform stationary clustering AND extent-free summed susceptibility bound. -/
theorem ground_state_clustering_and_susceptibility {m : Nat} (vt : VacuumTransfer F m)
    (hΩ_pos : ∀ i, (0 : F) < vt.Ω i)
    {r : F} (hr0 : (0 : F) ≤ r) (hr1 : r < 1)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
      (r * r) * dot w w)
    {f g : Vec F m} {Kf Kg : F} (hKf : (0 : F) ≤ Kf) (hKg : (0 : F) ≤ Kg)
    (hf : ∀ i, fabs (f i) ≤ Kf) (hg : ∀ i, fabs (g i) ≤ Kg) :
    (∀ N : Nat,
      fabs (expPi vt.Ω (vmul f (matVec (matPow (groundKernel vt.T vt.Ω) N) g)) -
        expPi vt.Ω f * expPi vt.Ω g) ≤ Kf * Kg * fpow r N) ∧
    (∀ M : Nat,
      finSum M (fun N : Fin M =>
        fabs (expPi vt.Ω (vmul f (matVec (matPow (groundKernel vt.T vt.Ω) N.val) g)) -
          expPi vt.Ω f * expPi vt.Ω g)) ≤ Kf * Kg / (1 - r)) := by
  have hclust : ∀ N : Nat,
      fabs (expPi vt.Ω (vmul f (matVec (matPow (groundKernel vt.T vt.Ω) N) g)) -
        expPi vt.Ω f * expPi vt.Ω g) ≤ Kf * Kg * fpow r N := by
    intro N
    have hint := groundKernel_intertwining vt hΩ_pos f g N
    have hint_g := groundKernel_intertwining vt hΩ_pos g f N
    rw [hint.2.1, hint.2.2, hint_g.2.2]
    exact mixed_connCorr_bound vt hr0 hgap hKf hKg
      (norm_dressVac_sq_le vt.unit hKf hf)
      (norm_dressVac_sq_le vt.unit hKg hg) N
  refine ⟨hclust, ?_⟩
  intro M
  have hsum1 : finSum M (fun N : Fin M =>
      fabs (expPi vt.Ω (vmul f (matVec (matPow (groundKernel vt.T vt.Ω) N.val) g)) -
        expPi vt.Ω f * expPi vt.Ω g)) ≤
      finSum M (fun N : Fin M => (Kf * Kg) * fpow r N.val) := by
    apply finSum_le_finSum; intro N
    have hN := hclust N.val; grind
  rw [finSum_mul_left] at hsum1
  have hgeom := geom_partial_sum_le hr0 hr1 M
  have hprod := mul_le_mul_left_nn (OrderedRing.mul_nonneg hKf hKg) hgeom
  have hrearr : (Kf * Kg) * (1 / (1 - r)) = Kf * Kg / (1 - r) := by
    have hne : 1 - r ≠ 0 := by grind
    grind
  grind

/-- Helper: pointwise multiplication norm bound `‖vmul f e‖^2 <= Kf^2 ‖e‖^2`. -/
theorem norm_vmul_sq_le {m : Nat} {f e : Vec F m} {Kf : F} (_hKf : (0 : F) ≤ Kf)
    (hf : ∀ i, fabs (f i) ≤ Kf) :
    dot (vmul f e) (vmul f e) ≤ (Kf * Kf) * dot e e := by
  have h1 : dot (vmul f e) (vmul f e) ≤ finSum m (fun i => (Kf * Kf) * (e i * e i)) := by
    unfold dot vmul
    apply finSum_le_finSum; intro i
    have hf2 : f i * f i ≤ Kf * Kf := by
      have hsq := fabs_sq (f i)
      have hm := mul_le_mul_of_nonneg (fabs_nonneg (f i)) (fabs_nonneg (f i)) (hf i) (hf i)
      grind
    have he2 : (0 : F) ≤ e i * e i := sq_nonneg (e i)
    have hm := mul_le_mul_right_nn he2 hf2
    grind
  rw [finSum_mul_left] at h1
  exact h1

/-- Theorem 27: Quantitative convergence of doubly-extended finite-slab Gibbs expectations
    `bulkGibbsSum(M1, N, M2, f, g) / bulkGibbsSum(M1, N, M2, 1, 1)` to `E_pi[f * P^N g]` as `M1, M2 -> infty`. -/
theorem bulk_gibbs_stationary_limit_bound {m : Nat} (vt : VacuumTransfer F m)
    (hΩ_pos : ∀ i, (0 : F) < vt.Ω i)
    {r : F} (hr0 : (0 : F) ≤ r) (hr1 : r ≤ 1)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
      (r * r) * dot w w)
    {q1 f g : Vec F m} {n1 Kf Kg d : F}
    (hn1 : (0 : F) ≤ n1) (hKf : (0 : F) ≤ Kf) (hKg : (0 : F) ≤ Kg) (hd : (0 : F) < d)
    (hq1 : dot q1 q1 ≤ n1 * n1)
    (hf : ∀ i, fabs (f i) ≤ Kf) (hg : ∀ i, fabs (g i) ≤ Kg)
    (M1 N M2 : Nat)
    (hden : d ≤ dot q1 (matVec (matPow vt.T (M1 + N + M2)) q1)) :
    let Num := dot (matVec (matPow vt.T M1) q1) (vmul f (matVec (matPow vt.T N) (vmul g (matVec (matPow vt.T M2) q1))))
    let Den := dot q1 (matVec (matPow vt.T (M1 + N + M2)) q1)
    let E := expPi vt.Ω (vmul f (matVec (matPow (groundKernel vt.T vt.Ω) N) g))
    fabs (Num / Den - E) ≤
      (Kf * Kg * (n1 * n1) / d) * (fpow r M1 + fpow r M2 + fpow r (M1 + M2) + fpow r (M1 + N + M2)) := by
  intro Num Den E
  let a := dot vt.Ω q1
  let e1 := matVec (matPow (projectedOp vt.T vt.Ω) M1) (orthProj vt.Ω q1)
  let e2 := matVec (matPow (projectedOp vt.T vt.Ω) M2) (orthProj vt.Ω q1)
  have hdec1 := (projected_pow_intertwine vt q1 M1).1
  have hdec2 := (projected_pow_intertwine vt q1 M2).1
  have hE_eq : E = dot (dressVac vt.Ω f) (matVec (matPow vt.T N) (dressVac vt.Ω g)) :=
    (groundKernel_intertwining vt hΩ_pos f g N).2.1
  have hvmul_f : vmul f (vadd (vsmul a vt.Ω) e1) = vadd (vsmul a (dressVac vt.Ω f)) (vmul f e1) := by
    funext i; unfold vmul vadd vsmul dressVac; grind
  have hvmul_g : vmul g (vadd (vsmul a vt.Ω) e2) = vadd (vsmul a (dressVac vt.Ω g)) (vmul g e2) := by
    funext i; unfold vmul vadd vsmul dressVac; grind
  have hdot_vmul : ∀ u v w : Vec F m, dot u (vmul v w) = dot (vmul v u) w := by
    intro u v w; unfold dot vmul; exact finSum_congr (fun i => by grind)
  have hNum_exp : Num - (a * a) * E =
      a * dot (vmul f e1) (matVec (matPow vt.T N) (dressVac vt.Ω g)) +
      a * dot (dressVac vt.Ω f) (matVec (matPow vt.T N) (vmul g e2)) +
      dot (vmul f e1) (matVec (matPow vt.T N) (vmul g e2)) := by
    unfold Num
    rw [hdot_vmul, hdec1, hdec2, hvmul_f, hvmul_g, matVec_add, matVec_smul]
    rw [dot_add_left, dot_add_right, dot_add_right]
    rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
    rw [hE_eq]; grind
  -- Norm bounds on a, e1, e2, vmul f e1, vmul g e2, dressVac f, dressVac g, T^N contractions
  have h01 : (0 : F) ≤ (1 : F) := by have := OrderedRing.zero_lt_one (R := F); grind
  have hΩ1 : dot vt.Ω vt.Ω ≤ (1 : F) * 1 := by rw [vt.unit]; grind
  have ha : fabs a ≤ n1 := by have := abs_dot_le_of_norm_bounds h01 hn1 hΩ1 hq1; grind
  have hq1_perp : dot (orthProj vt.Ω q1) (orthProj vt.Ω q1) ≤ n1 * n1 := by
    have := (pythagoras_orth_decomp vt.unit (v := q1)).2.2; grind
  have hSn := projected_pow_normSq_le vt hr0 hgap
  have hT_contr := hSn.2 hr1 N
  have hrM1_nn := fpow_nonneg hr0 M1
  have hrM2_nn := fpow_nonneg hr0 M2
  have he1_sq : dot e1 e1 ≤ (n1 * fpow r M1) * (n1 * fpow r M1) := by
    have h1 := hSn.1 M1 (orthProj vt.Ω q1)
    have h2 := mul_le_mul_left_nn (OrderedRing.mul_nonneg hrM1_nn hrM1_nn) hq1_perp
    grind
  have he2_sq : dot e2 e2 ≤ (n1 * fpow r M2) * (n1 * fpow r M2) := by
    have h1 := hSn.1 M2 (orthProj vt.Ω q1)
    have h2 := mul_le_mul_left_nn (OrderedRing.mul_nonneg hrM2_nn hrM2_nn) hq1_perp
    grind
  have hfe1_sq : dot (vmul f e1) (vmul f e1) ≤ (Kf * n1 * fpow r M1) * (Kf * n1 * fpow r M1) := by
    have h1 := norm_vmul_sq_le hKf hf (e := e1)
    have h2 := mul_le_mul_left_nn (OrderedRing.mul_nonneg hKf hKf) he1_sq
    grind
  have hge2_sq : dot (vmul g e2) (vmul g e2) ≤ (Kg * n1 * fpow r M2) * (Kg * n1 * fpow r M2) := by
    have h1 := norm_vmul_sq_le hKg hg (e := e2)
    have h2 := mul_le_mul_left_nn (OrderedRing.mul_nonneg hKg hKg) he2_sq
    grind
  have hTf_sq := norm_dressVac_sq_le vt.unit hKf hf
  have hTg_sq := norm_dressVac_sq_le vt.unit hKg hg
  have hTN_g_sq : dot (matVec (matPow vt.T N) (dressVac vt.Ω g)) (matVec (matPow vt.T N) (dressVac vt.Ω g)) ≤ Kg * Kg := by
    have := hT_contr (dressVac vt.Ω g); grind
  have hTN_ge2_sq : dot (matVec (matPow vt.T N) (vmul g e2)) (matVec (matPow vt.T N) (vmul g e2)) ≤
      (Kg * n1 * fpow r M2) * (Kg * n1 * fpow r M2) := by
    have := hT_contr (vmul g e2); grind
  have hE_abs : fabs E ≤ Kf * Kg := by
    rw [hE_eq]
    exact abs_dot_le_of_norm_bounds hKf hKg hTf_sq hTN_g_sq
  have ht1 : fabs (a * dot (vmul f e1) (matVec (matPow vt.T N) (dressVac vt.Ω g))) ≤
      Kf * Kg * (n1 * n1) * fpow r M1 := by
    rw [fabs_mul]
    have hdot := abs_dot_le_of_norm_bounds
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hKf hn1) hrM1_nn) hKg hfe1_sq hTN_g_sq
    have hm := mul_le_mul_of_nonneg (fabs_nonneg a) (fabs_nonneg _) ha hdot
    grind
  have ht2 : fabs (a * dot (dressVac vt.Ω f) (matVec (matPow vt.T N) (vmul g e2))) ≤
      Kf * Kg * (n1 * n1) * fpow r M2 := by
    rw [fabs_mul]
    have hdot := abs_dot_le_of_norm_bounds
      hKf (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hKg hn1) hrM2_nn) hTf_sq hTN_ge2_sq
    have hm := mul_le_mul_of_nonneg (fabs_nonneg a) (fabs_nonneg _) ha hdot
    grind
  have ht3 : fabs (dot (vmul f e1) (matVec (matPow vt.T N) (vmul g e2))) ≤
      Kf * Kg * (n1 * n1) * fpow r (M1 + M2) := by
    have hdot := abs_dot_le_of_norm_bounds
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hKf hn1) hrM1_nn)
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hKg hn1) hrM2_nn) hfe1_sq hTN_ge2_sq
    rw [fpow_add]; grind
  have hNum_err : fabs (Num - (a * a) * E) ≤
      Kf * Kg * (n1 * n1) * (fpow r M1 + fpow r M2 + fpow r (M1 + M2)) := by
    rw [hNum_exp]
    have htr1 := fabs_add_le (a * dot (vmul f e1) (matVec (matPow vt.T N) (dressVac vt.Ω g)) +
      a * dot (dressVac vt.Ω f) (matVec (matPow vt.T N) (vmul g e2)))
      (dot (vmul f e1) (matVec (matPow vt.T N) (vmul g e2)))
    have htr2 := fabs_add_le (a * dot (vmul f e1) (matVec (matPow vt.T N) (dressVac vt.Ω g)))
      (a * dot (dressVac vt.Ω f) (matVec (matPow vt.T N) (vmul g e2)))
    grind
  have hDen_err : fabs (Den - a * a) ≤ n1 * n1 * fpow r (M1 + N + M2) :=
    mixed_connCorr_bound vt hr0 hgap hn1 hn1 hq1 hq1 (M1 + N + M2)
  have hDen_pos : (0 : F) < Den := by grind
  have hDen_ne : Den ≠ 0 := by grind
  have hquot : Num / Den - E = ((Num - (a * a) * E) - (Den - a * a) * E) / Den := by grind
  rw [hquot, fabs_div_pos hDen_pos]
  have htr := fabs_sub_le (Num - (a * a) * E) ((Den - a * a) * E)
  have ht4 : fabs ((Den - a * a) * E) ≤ Kf * Kg * (n1 * n1) * fpow r (M1 + N + M2) := by
    rw [fabs_mul]
    have hm := mul_le_mul_of_nonneg (fabs_nonneg (Den - a * a)) (fabs_nonneg E) hDen_err hE_abs
    grind
  have htot : fabs ((Num - (a * a) * E) - (Den - a * a) * E) ≤
      Kf * Kg * (n1 * n1) * (fpow r M1 + fpow r M2 + fpow r (M1 + M2) + fpow r (M1 + N + M2)) := by
    grind
  have hstep1 := div_le_div_right_pos hDen_pos htot
  have hnum_nn : (0 : F) ≤ Kf * Kg * (n1 * n1) *
      (fpow r M1 + fpow r M2 + fpow r (M1 + M2) + fpow r (M1 + N + M2)) := by
    have hs1 : (0 : F) ≤ Kf * Kg * (n1 * n1) :=
      OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hKf hKg) (OrderedRing.mul_nonneg hn1 hn1)
    have hs2 : (0 : F) ≤ fpow r M1 + fpow r M2 + fpow r (M1 + M2) + fpow r (M1 + N + M2) := by
      have h1 := fpow_nonneg hr0 M1
      have h2 := fpow_nonneg hr0 M2
      have h3 := fpow_nonneg hr0 (M1 + M2)
      have h4 := fpow_nonneg hr0 (M1 + N + M2)
      grind
    exact OrderedRing.mul_nonneg hs1 hs2
  have hstep2 := div_le_div_left_pos hnum_nn hd hden
  have hrearr : Kf * Kg * (n1 * n1) * (fpow r M1 + fpow r M2 + fpow r (M1 + M2) + fpow r (M1 + N + M2)) / d =
      (Kf * Kg * (n1 * n1) / d) * (fpow r M1 + fpow r M2 + fpow r (M1 + M2) + fpow r (M1 + N + M2)) := by
    have hd_ne : d ≠ 0 := by grind
    grind
  grind

/-! ## Section 6: Self-Contained Dobrushin Contraction Algebra & Constructive Non-Vacuity -/

/-- Theorem 28: Exact single-site heat-bath oscillation contraction inequality (2-line algebraic identity). -/
theorem dobrushin_single_site_osc_bound {p q f1 f2 g1 g2 c dx dy : F}
    (hp0 : (0 : F) ≤ p) (hp1 : p ≤ 1)
    (hpq : fabs (p - q) ≤ c)
    (hf : fabs (f1 - f2) ≤ dy) (hg : fabs (g1 - g2) ≤ dy)
    (hfg : fabs (f2 - g2) ≤ dx) :
    fabs ((p * f1 + (1 - p) * g1) - (q * f2 + (1 - q) * g2)) ≤ dy + c * dx := by
  have hid : (p * f1 + (1 - p) * g1) - (q * f2 + (1 - q) * g2) =
      p * (f1 - f2) + (1 - p) * (g1 - g2) + (p - q) * (f2 - g2) := by grind
  rw [hid]
  have ht1 := fabs_add_le (p * (f1 - f2) + (1 - p) * (g1 - g2)) ((p - q) * (f2 - g2))
  have ht2 := fabs_add_le (p * (f1 - f2)) ((1 - p) * (g1 - g2))
  have hb1 : fabs (p * (f1 - f2)) ≤ p * dy := by
    rw [fabs_mul, fabs_eq_self hp0]; exact mul_le_mul_left_nn hp0 hf
  have hb2 : fabs ((1 - p) * (g1 - g2)) ≤ (1 - p) * dy := by
    rw [fabs_mul, fabs_eq_self (by grind)]; exact mul_le_mul_left_nn (by grind) hg
  have hb3 : fabs ((p - q) * (f2 - g2)) ≤ c * dx := by
    rw [fabs_mul]; exact mul_le_mul_of_nonneg (fabs_nonneg (p - q)) (fabs_nonneg (f2 - g2)) hpq hfg
  grind

/-- Theorem 29: Sharp Dobrushin temporal spectral rate `r_* = (2 t_beta) / (1 - 2 t_gamma) <= alpha < 1`,
    with strict improvement `r_* < alpha` whenever `t_gamma > 0`, plus weighted geometric sum bound. -/
theorem dobrushin_sharp_rate_le_alpha {tb tg alpha : F}
    (htb : (0 : F) ≤ tb) (htg : (0 : F) ≤ tg) (halpha : alpha < 1)
    (hwin : (1 + 1) * tb + (1 + 1) * tg ≤ alpha) :
    let rStar := ((1 + 1) * tb) / (1 - (1 + 1) * tg)
    (0 : F) < 1 - (1 + 1) * tg ∧
    (0 : F) ≤ rStar ∧
    rStar ≤ alpha ∧
    rStar < 1 ∧
    ((0 : F) < tg → rStar < alpha) := by
  intro rStar
  have hden_pos : (0 : F) < 1 - (1 + 1) * tg := by grind
  have hnum_nn : (0 : F) ≤ (1 + 1) * tb := by grind
  have hr_nn : (0 : F) ≤ rStar := div_nonneg_of_nonneg_pos hnum_nn hden_pos
  have hr_le : rStar ≤ alpha := by
    have h1 : (1 + 1) * tb ≤ alpha - (1 + 1) * tg := by grind
    have h2 : alpha - (1 + 1) * tg ≤ alpha * (1 - (1 + 1) * tg) := by
      have hm := OrderedRing.mul_nonneg (show (0 : F) ≤ (1 + 1) * tg by grind) (show (0 : F) ≤ 1 - alpha by grind)
      grind
    have h3 : (1 + 1) * tb ≤ alpha * (1 - (1 + 1) * tg) := by grind
    have hdiv := div_le_div_right_pos hden_pos h3
    have hcancel : alpha * (1 - (1 + 1) * tg) / (1 - (1 + 1) * tg) = alpha := by
      have hne : 1 - (1 + 1) * tg ≠ 0 := by grind
      grind
    grind
  refine ⟨hden_pos, hr_nn, hr_le, by grind, ?_⟩
  intro htg_pos
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2tg_pos : (0 : F) < (1 + 1) * tg := by grind
  have h1a_pos : (0 : F) < 1 - alpha := by grind
  have hprod := OrderedRing.mul_pos h2tg_pos h1a_pos
  have hstrict : (1 + 1) * tb < alpha * (1 - (1 + 1) * tg) := by grind
  have hdiff : alpha - rStar = (alpha * (1 - (1 + 1) * tg) - (1 + 1) * tb) / (1 - (1 + 1) * tg) := by
    have hne : 1 - (1 + 1) * tg ≠ 0 := by grind
    grind
  have hpos := div_pos_of_pos (show (0 : F) < alpha * (1 - (1 + 1) * tg) - (1 + 1) * tb by grind) hden_pos
  grind

/-- Theorem 30: Constructive decimal-free interacting non-vacuity witness at `beta = gamma = 1/10`
    (`tanh(1/10) <= 1/9`): certifies Dobrushin window `alpha = 1/2`, sharp rate `r_* <= 2/7 < 1/2`,
    and uniform susceptibility ceiling `1 / (1 - r_*) <= 7/5`. -/
theorem nonvacuity_interacting_rational_witness {tb tg : F}
    (htb0 : (0 : F) < tb) (htg0 : (0 : F) < tg)
    (htb : tb ≤ (1 : F) / nc 9) (htg : tg ≤ (1 : F) / nc 9) :
    let alpha : F := (1 : F) / nc 2
    let rStar : F := ((1 + 1) * tb) / (1 - (1 + 1) * tg)
    alpha < 1 ∧
    (0 : F) < (1 + 1) * tb + (1 + 1) * tg ∧
    (1 + 1) * tb + (1 + 1) * tg ≤ nc 4 / nc 9 ∧
    nc 4 / nc 9 < alpha ∧
    (0 : F) < rStar ∧
    rStar ≤ nc 2 / nc 7 ∧
    nc 2 / nc 7 < alpha ∧
    (1 : F) / (1 - rStar) ≤ nc 7 / nc 5 := by
  intro alpha rStar
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hnc2 : (nc 2 : F) = 1 + 1 := by simp [nc]; grind
  have hnc4 : (nc 4 : F) = 1 + 1 + 1 + 1 := by simp [nc]; grind
  have hnc5 : (nc 5 : F) = 1 + 1 + 1 + 1 + 1 := by simp [nc]; grind
  have hnc7 : (nc 7 : F) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by simp [nc]; grind
  have hnc9 : (nc 9 : F) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by simp [nc]; grind
  have h2pos : (0 : F) < nc 2 := by rw [hnc2]; grind
  have h5pos : (0 : F) < nc 5 := by rw [hnc5]; grind
  have h7pos : (0 : F) < nc 7 := by rw [hnc7]; grind
  have h9pos : (0 : F) < nc 9 := by rw [hnc9]; grind
  have h2ne : (nc 2 : F) ≠ 0 := by grind
  have h5ne : (nc 5 : F) ≠ 0 := by grind
  have h7ne : (nc 7 : F) ≠ 0 := by grind
  have h9ne : (nc 9 : F) ≠ 0 := by grind
  have halpha_lt1 : alpha < 1 := by
    have hdiff : (1 : F) - alpha = (1 : F) / nc 2 := by unfold alpha; rw [hnc2]; grind
    have hp := div_pos_of_pos h01 h2pos
    grind
  have hsum_le : (1 + 1) * tb + (1 + 1) * tg ≤ nc 4 / nc 9 := by
    have h1 := mul_le_mul_left_nn (show (0 : F) ≤ 1 + 1 by grind) htb
    have h2 := mul_le_mul_left_nn (show (0 : F) ≤ 1 + 1 by grind) htg
    have hcomb : (1 + 1) * ((1 : F) / nc 9) + (1 + 1) * ((1 : F) / nc 9) = nc 4 / nc 9 := by
      rw [hnc4, hnc9]; grind
    grind
  have h49_lt_12 : nc 4 / nc 9 < alpha := by
    have hdiff : alpha - nc 4 / nc 9 = (1 : F) / (nc 2 * nc 9) := by
      unfold alpha; rw [hnc2, hnc4, hnc9]; grind
    have hp := div_pos_of_pos h01 (OrderedRing.mul_pos h2pos h9pos)
    grind
  have hden_ge : nc 7 / nc 9 ≤ 1 - (1 + 1) * tg := by
    have h2tg := mul_le_mul_left_nn (show (0 : F) ≤ 1 + 1 by grind) htg
    have heq : (1 : F) - (1 + 1) * ((1 : F) / nc 9) = nc 7 / nc 9 := by
      rw [hnc7, hnc9]; grind
    grind
  have h79_pos : (0 : F) < nc 7 / nc 9 := div_pos_of_pos h7pos h9pos
  have hden_pos : (0 : F) < 1 - (1 + 1) * tg := by grind
  have hrStar_le : rStar ≤ nc 2 / nc 7 := by
    have hnum_le : (1 + 1) * tb ≤ nc 2 / nc 9 := by
      have h1 := mul_le_mul_left_nn (show (0 : F) ≤ 1 + 1 by grind) htb
      have heq : (1 + 1) * ((1 : F) / nc 9) = nc 2 / nc 9 := by rw [hnc2, hnc9]; grind
      grind
    have hstep1 := div_le_div_right_pos hden_pos hnum_le
    have h29_nn : (0 : F) ≤ nc 2 / nc 9 := div_nonneg_of_nonneg_pos (by grind) h9pos
    have hstep2 := div_le_div_left_pos h29_nn h79_pos hden_ge
    have hcancel : ((nc 2 : F) / nc 9) / (nc 7 / nc 9) = nc 2 / nc 7 := by grind
    grind
  have h27_lt_12 : nc 2 / nc 7 < alpha := by
    have hdiff : alpha - nc 2 / nc 7 = (1 + 1 + 1) / (nc 2 * nc 7) := by
      unfold alpha; rw [hnc2, hnc7]; grind
    have hp := div_pos_of_pos (show (0 : F) < 1 + 1 + 1 by grind) (OrderedRing.mul_pos h2pos h7pos)
    grind
  have hsusc_le : (1 : F) / (1 - rStar) ≤ nc 7 / nc 5 := by
    have h1r_ge : nc 5 / nc 7 ≤ 1 - rStar := by
      have heq : (1 : F) - nc 2 / nc 7 = nc 5 / nc 7 := by rw [hnc2, hnc5, hnc7]; grind
      grind
    have h57_pos : (0 : F) < nc 5 / nc 7 := div_pos_of_pos h5pos h7pos
    have h1nn : (0 : F) ≤ 1 := by grind
    have hstep := div_le_div_left_pos h1nn h57_pos h1r_ge
    have hcancel : (1 : F) / (nc 5 / nc 7) = nc 7 / nc 5 := by grind
    grind
  have hsum_pos : (0 : F) < (1 + 1) * tb + (1 + 1) * tg := by
    have h1 := OrderedRing.mul_pos h2pos htb0
    have h2 := OrderedRing.mul_pos h2pos htg0
    rw [hnc2] at h1 h2; grind
  have hrStar_pos : (0 : F) < rStar := by
    have hnum_pos : (0 : F) < (1 + 1) * tb := by
      have h1 := OrderedRing.mul_pos h2pos htb0
      rw [hnc2] at h1; exact h1
    exact div_pos_of_pos hnum_pos hden_pos
  exact ⟨halpha_lt1, hsum_pos, hsum_le, h49_lt_12, hrStar_pos, hrStar_le, h27_lt_12, hsusc_le⟩

end OrderedFieldCore

end IsingSliceOSGap
