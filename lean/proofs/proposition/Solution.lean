import Mathlib
import Target

private lemma psd_3x3_diag_nonneg {a b c d e f : ℝ}
    (hPSD : ∀ u v w : ℝ,
      0 ≤ a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e * u * w + 2 * f * v * w) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hPSD 1 0 0; linarith
  · have h := hPSD 0 1 0; linarith
  · have h := hPSD 0 0 1; linarith

private lemma psd_2x2_minor {a c e : ℝ}
    (hPSD : ∀ p r : ℝ, 0 ≤ a * p ^ 2 + c * r ^ 2 + 2 * e * p * r) :
    0 ≤ a ∧ e ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by have h := hPSD 1 0; linarith
  refine ⟨ha, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have he : e = 0 := by
      by_contra hne
      have h := hPSD (-(c + 1) / (2 * e)) 1
      have h1 : 2 * e * (-(c + 1) / (2 * e)) = -(c + 1) := by field_simp
      nlinarith
    rw [he]; norm_num
  · have h := hPSD (-e) a
    nlinarith

private lemma psd_3x3_minor_02 {a b c d e f : ℝ}
    (hPSD : ∀ u v w : ℝ,
      0 ≤ a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e * u * w + 2 * f * v * w) :
    e ^ 2 ≤ a * c :=
  (psd_2x2_minor (fun p r => by have h := hPSD p 0 r; linarith)).2

private lemma psd_3x3_minor_12 {a b c d e f : ℝ}
    (hPSD : ∀ u v w : ℝ,
      0 ≤ a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e * u * w + 2 * f * v * w) :
    f ^ 2 ≤ b * c :=
  (psd_2x2_minor (fun p r => by have h := hPSD 0 p r; linarith)).2

private lemma lorentz_cone_add {y0 y1 y2 z0 z1 z2 : ℝ}
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy : y2 ^ 2 ≤ 2 * y0 * y1)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz : z2 ^ 2 ≤ 2 * z0 * z1) :
    0 ≤ y0 + z0 ∧ 0 ≤ y1 + z1 ∧ (y2 + z2) ^ 2 ≤ 2 * (y0 + z0) * (y1 + z1) := by
  refine ⟨by linarith, by linarith, ?_⟩
  have h1 : (y2 * z2) ^ 2 ≤ (2 * y0 * y1) * (2 * z0 * z1) := by
    have : (y2 * z2) ^ 2 = y2 ^ 2 * z2 ^ 2 := by ring
    rw [this]
    exact mul_le_mul hy hz (sq_nonneg _) (by positivity)
  have h2 : (2 * y0 * y1) * (2 * z0 * z1) ≤ (y0 * z1 + y1 * z0) ^ 2 := by
    nlinarith [sq_nonneg (y0 * z1 - y1 * z0)]
  have hnn : 0 ≤ y0 * z1 + y1 * z0 := by positivity
  have h3 : y2 * z2 ≤ y0 * z1 + y1 * z0 := by
    nlinarith [h1, h2, hnn]
  nlinarith

private lemma rot_lorentz_det (y0 y1 y2 u v s : ℝ) (hs2 : s ^ 2 = 2) :
    2 * (u ^ 2 * y0 + v ^ 2 * y1 + (s * u * v) * y2) *
      (v ^ 2 * y0 + u ^ 2 * y1 - (s * u * v) * y2) -
      (-(s * u * v) * y0 + (s * u * v) * y1 + (u ^ 2 - v ^ 2) * y2) ^ 2 =
      (u ^ 2 + v ^ 2) ^ 2 * (2 * y0 * y1 - y2 ^ 2) := by
  linear_combination (-(y0 - y1) ^ 2 - 2 * y2 ^ 2) * u ^ 2 * v ^ 2 * hs2

private lemma zvp_singleSizeTwo_boundary {a b c d e f u v : ℝ}
    (hPSD : ∀ p q r : ℝ,
      0 ≤ a * p ^ 2 + b * q ^ 2 + c * r ^ 2 + 2 * d * p * q + 2 * e * p * r + 2 * f * q * r)
    (hd : 0 ≤ d) (hc : c ≤ 2 * d) :
    let s := Real.sqrt 2
    let x0 := u ^ 2
    let x1 := v ^ 2
    let x2 := s * u * v
    let y0 := a * x0 + d * x1 + e * x2
    let y1 := d * x0 + b * x1 + f * x2
    let y2 := e * x0 + f * x1 + c * x2
    0 ≤ y0 ∧ 0 ≤ y1 ∧ y2 ^ 2 ≤ 2 * y0 * y1 := by
  intro s x0 x1 x2 y0 y1 y2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiag := psd_3x3_diag_nonneg hPSD
  have he2 : e ^ 2 ≤ 2 * a * d := by nlinarith [psd_3x3_minor_02 hPSD, hdiag.1]
  have hf2 : f ^ 2 ≤ 2 * b * d := by nlinarith [psd_3x3_minor_12 hPSD, hdiag.2.1]
  have hy0 : 0 ≤ y0 := by
    have hsq : (e * x2) ^ 2 ≤ (a * x0 + d * x1) ^ 2 := by
      have hx2sq : x2 ^ 2 = 2 * x0 * x1 := by dsimp [x0, x1, x2]; nlinarith [hs2]
      have hprod : (e * x2) ^ 2 = e ^ 2 * x2 ^ 2 := by ring
      rw [hprod, hx2sq]
      nlinarith [sq_nonneg (a * x0 - d * x1), sq_nonneg u, sq_nonneg v]
    have hsum : 0 ≤ a * x0 + d * x1 := by dsimp [x0, x1]; nlinarith [hdiag.1, sq_nonneg u, sq_nonneg v]
    dsimp [y0]
    nlinarith [sq_nonneg (a * x0 + d * x1 + e * x2)]
  have hy1 : 0 ≤ y1 := by
    have hsq : (f * x2) ^ 2 ≤ (d * x0 + b * x1) ^ 2 := by
      have hx2sq : x2 ^ 2 = 2 * x0 * x1 := by dsimp [x0, x1, x2]; nlinarith [hs2]
      have hprod : (f * x2) ^ 2 = f ^ 2 * x2 ^ 2 := by ring
      rw [hprod, hx2sq]
      nlinarith [sq_nonneg (d * x0 - b * x1), sq_nonneg u, sq_nonneg v]
    have hsum : 0 ≤ d * x0 + b * x1 := by dsimp [x0, x1]; nlinarith [hdiag.2.1, sq_nonneg u, sq_nonneg v]
    dsimp [y1]
    nlinarith [sq_nonneg (d * x0 + b * x1 + f * x2)]
  refine ⟨hy0, hy1, ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ u ^ 2 + v ^ 2 by positivity) with huv0 | huv
  · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    simp [y0, y1, y2, x0, x1, x2, hu, hv]
  · set a' := u ^ 2 * y0 + v ^ 2 * y1 + (s * u * v) * y2
    set d' := v ^ 2 * y0 + u ^ 2 * y1 - (s * u * v) * y2
    set e' := -(s * u * v) * y0 + (s * u * v) * y1 + (u ^ 2 - v ^ 2) * y2
    set c' := a * (s * u * v) ^ 2 + b * (s * u * v) ^ 2 + c * (u ^ 2 - v ^ 2) ^ 2 -
      2 * d * (s * u * v) ^ 2 - 2 * e * (s * u * v) * (u ^ 2 - v ^ 2) +
      2 * f * (s * u * v) * (u ^ 2 - v ^ 2)
    have hPSD2 : ∀ p r : ℝ, 0 ≤ a' * p ^ 2 + c' * r ^ 2 + 2 * e' * p * r := by
      intro p r
      have h := hPSD (u ^ 2 * p - s * u * v * r) (v ^ 2 * p + s * u * v * r)
        (s * u * v * p + (u ^ 2 - v ^ 2) * r)
      have heq : a * (u ^ 2 * p - s * u * v * r) ^ 2 +
          b * (v ^ 2 * p + s * u * v * r) ^ 2 +
          c * (s * u * v * p + (u ^ 2 - v ^ 2) * r) ^ 2 +
          2 * d * (u ^ 2 * p - s * u * v * r) * (v ^ 2 * p + s * u * v * r) +
          2 * e * (u ^ 2 * p - s * u * v * r) * (s * u * v * p + (u ^ 2 - v ^ 2) * r) +
          2 * f * (v ^ 2 * p + s * u * v * r) * (s * u * v * p + (u ^ 2 - v ^ 2) * r) =
          a' * p ^ 2 + c' * r ^ 2 + 2 * e' * p * r := by
        simp only [a', c', e', y0, y1, y2, x0, x1, x2]
        ring
      linarith
    have hmin := psd_2x2_minor hPSD2
    have htrace : 2 * d' - c' = (u ^ 2 + v ^ 2) ^ 2 * (2 * d - c) := by
      simp only [c', d', y0, y1, y2, x0, x1, x2]
      linear_combination -(a + b + 2 * c - 2 * d) * u ^ 2 * v ^ 2 * hs2
    have htr_nn : 0 ≤ 2 * d' - c' := by
      rw [htrace]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have hdet_rot : 2 * a' * d' - e' ^ 2 = (u ^ 2 + v ^ 2) ^ 2 * (2 * y0 * y1 - y2 ^ 2) :=
      rot_lorentz_det y0 y1 y2 u v s hs2
    have hnn : 0 ≤ 2 * a' * d' - e' ^ 2 := by
      have hmul : 0 ≤ a' * (2 * d' - c') := mul_nonneg hmin.1 htr_nn
      linarith [hmin.2]
    have huv2 : 0 < (u ^ 2 + v ^ 2) ^ 2 := sq_pos_of_pos huv
    have hpos : 0 ≤ 2 * y0 * y1 - y2 ^ 2 := by
      by_contra hlt
      push Not at hlt
      have : (u ^ 2 + v ^ 2) ^ 2 * (2 * y0 * y1 - y2 ^ 2) < 0 :=
        mul_neg_of_pos_of_neg huv2 hlt
      linarith
    linarith

private lemma zvp_singleSizeTwo_3x3 {a b c d e f x0 x1 x2 : ℝ}
    (hPSD : ∀ p q r : ℝ,
      0 ≤ a * p ^ 2 + b * q ^ 2 + c * r ^ 2 + 2 * d * p * q + 2 * e * p * r + 2 * f * q * r)
    (hd : 0 ≤ d) (hc : c ≤ 2 * d)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx : x2 ^ 2 ≤ 2 * x0 * x1) :
    0 ≤ a * x0 + d * x1 + e * x2 ∧
    0 ≤ d * x0 + b * x1 + f * x2 ∧
    (e * x0 + f * x1 + c * x2) ^ 2 ≤ 2 * (a * x0 + d * x1 + e * x2) * (d * x0 + b * x1 + f * x2) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx1pos
  · have hx2 : x2 = 0 := by nlinarith [sq_nonneg x2]
    subst hx2
    have hdiag := psd_3x3_diag_nonneg hPSD
    have he2 : e ^ 2 ≤ 2 * a * d := by nlinarith [psd_3x3_minor_02 hPSD, hdiag.1]
    refine ⟨by nlinarith [hdiag.1], by nlinarith, ?_⟩
    nlinarith [sq_nonneg x0]
  · let v := Real.sqrt x1
    have hv2 : v ^ 2 = x1 := Real.sq_sqrt hx1
    have hvpos : 0 < v := Real.sqrt_pos.mpr hx1pos
    let s := Real.sqrt 2
    have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    let u := x2 / (s * v)
    have hsuv : s * u * v = x2 := by
      dsimp [u]
      have hne : s * v ≠ 0 := mul_ne_zero (ne_of_gt hspos) (ne_of_gt hvpos)
      field_simp
    have hu2 : u ^ 2 ≤ x0 := by
      have h1 : (s * v) ^ 2 * u ^ 2 = x2 ^ 2 := by
        calc (s * v) ^ 2 * u ^ 2 = (s * u * v) ^ 2 := by ring
        _ = x2 ^ 2 := by rw [hsuv]
      have h2 : (s * v) ^ 2 = 2 * x1 := by nlinarith [hs2, hv2]
      nlinarith
    have hbd := zvp_singleSizeTwo_boundary hPSD hd hc (u := u) (v := v)
    dsimp only at hbd
    rw [hv2, hsuv] at hbd
    let δ := x0 - u ^ 2
    have hδ : 0 ≤ δ := by linarith
    have hdiag := psd_3x3_diag_nonneg hPSD
    have he2 : e ^ 2 ≤ 2 * a * d := by nlinarith [psd_3x3_minor_02 hPSD, hdiag.1]
    have hrem : 0 ≤ a * δ ∧ 0 ≤ d * δ ∧ (e * δ) ^ 2 ≤ 2 * (a * δ) * (d * δ) := by
      refine ⟨by nlinarith [hdiag.1], by nlinarith, ?_⟩
      nlinarith [sq_nonneg δ]
    have hadd := lorentz_cone_add hbd.1 hbd.2.1 hbd.2.2 hrem.1 hrem.2.1 hrem.2.2
    have e0 : a * u ^ 2 + d * x1 + e * x2 + a * δ = a * x0 + d * x1 + e * x2 := by dsimp [δ]; ring
    have e1 : d * u ^ 2 + b * x1 + f * x2 + d * δ = d * x0 + b * x1 + f * x2 := by dsimp [δ]; ring
    have e2 : e * u ^ 2 + f * x1 + c * x2 + e * δ = e * x0 + f * x1 + c * x2 := by dsimp [δ]; ring
    rw [e0, e1, e2] at hadd
    exact hadd

private lemma psd_diag_nonneg {α : Type} [Fintype α] [DecidableEq α]
    {X : α → α → ℝ}
    (hPSD : ∀ x : α → ℝ, 0 ≤ Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => x i * X i j * x j)))
    (i : α) : 0 ≤ X i i := by
  have h := hPSD (fun k => if k = i then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

private lemma psd_2x2_iff (a b c : ℝ) :
    (∀ v : Fin 2 → ℝ,
      0 ≤ v 0 * (a * v 0 + (c / Real.sqrt 2) * v 1) +
          v 1 * ((c / Real.sqrt 2) * v 0 + b * v 1)) ↔
    (0 ≤ a ∧ 0 ≤ b ∧ c ^ 2 ≤ 2 * a * b) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h2 : ∀ p q : ℝ, 0 ≤ a * p ^ 2 + b * q ^ 2 + 2 * (c / Real.sqrt 2) * p * q := by
      intro p q
      have hv := h (fun i => if i = 0 then p else q)
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at hv
      linarith
    have hb : 0 ≤ b := by have := h2 0 1; linarith
    have hm := psd_2x2_minor h2
    refine ⟨hm.1, hb, ?_⟩
    have hsq : (c / Real.sqrt 2) ^ 2 = c ^ 2 / 2 := by
      rw [div_pow, hs2]
    have hle : c ^ 2 / 2 ≤ a * b := by rw [← hsq]; exact hm.2
    linarith
  · rintro ⟨ha, hb, hdet⟩ v
    have hsq : (c / Real.sqrt 2) ^ 2 = c ^ 2 / 2 := by rw [div_pow, hs2]
    have hle : (c / Real.sqrt 2) ^ 2 ≤ a * b := by linarith
    have h1 : 0 ≤ (a * v 0 + (c / Real.sqrt 2) * v 1) ^ 2 := sq_nonneg _
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      subst hc0
      simp only [zero_div, zero_mul, add_zero, zero_add]
      nlinarith [sq_nonneg (v 1)]
    · have h2 : a * (v 0 * (a * v 0 + (c / Real.sqrt 2) * v 1) +
          v 1 * ((c / Real.sqrt 2) * v 0 + b * v 1)) =
          (a * v 0 + (c / Real.sqrt 2) * v 1) ^ 2 +
          (a * b - (c / Real.sqrt 2) ^ 2) * v 1 ^ 2 := by ring
      nlinarith [sq_nonneg (v 1)]

theorem wishpool_solution : wishpool_target_prop := by
  intro p r m
  dsimp only
  let Index := Fin p ⊕ (Σ h : Fin r, {ij : Fin (m h) × Fin (m h) // ij.1 ≤ ij.2})
  let upper (h : Fin r) (i j : Fin (m h)) (hij : i ≤ j) : Index :=
    Sum.inr ⟨h, ⟨(i, j), hij⟩⟩
  let diagonal : Index → Prop :=
    Sum.elim (fun _ => True) (fun block => block.2.val.1 = block.2.val.2)
  let upperEntry (x : Index → ℝ) (h : Fin r) (i j : Fin (m h)) (hij : i ≤ j) : ℝ :=
    if i = j then x (upper h i j hij) else x (upper h i j hij) / Real.sqrt 2
  let smat (x : Index → ℝ) (h : Fin r) (i j : Fin (m h)) : ℝ :=
    if hij : i ≤ j then upperEntry x h i j hij
    else upperEntry x h j i (le_of_lt (lt_of_not_ge hij))
  let quadraticForm {α : Type} [Fintype α] (A : α → α → ℝ) (x : α → ℝ) : ℝ :=
    Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => x i * A i j * x j))
  let inProduct (x : Index → ℝ) : Prop :=
    (∀ i : Fin p, 0 ≤ x (Sum.inl i)) ∧
    (∀ (h : Fin r) (v : Fin (m h) → ℝ), 0 ≤ quadraticForm (smat x h) v)
  let posSemidef (X : Index → Index → ℝ) : Prop :=
    (∀ i j, X i j = X j i) ∧ (∀ x : Index → ℝ, 0 ≤ quadraticForm X x)
  let zvp (X : Index → Index → ℝ) : Prop :=
    posSemidef X ∧
    (∀ i j, diagonal i → diagonal j → i ≠ j → 0 ≤ X i j) ∧
    (∀ (h : Fin r) (i j : Fin (m h)) (hij : i < j),
      let ii := upper h i i le_rfl
      let jj := upper h j j le_rfl
      let ij := upper h i j (le_of_lt hij)
      X ij ij ≤ 2 * X ii jj)
  let bd (X : Index → Index → ℝ) : Prop :=
    posSemidef X ∧
    (∀ x, inProduct x →
      inProduct (fun i => Finset.sum Finset.univ (fun j => X i j * x j)))
  let allScalar : Prop := ∀ h : Fin r, m h ≤ 1
  let singleSizeTwo : Prop :=
    p = 0 ∧ ∃ h : Fin r, m h = 2 ∧ ∀ k : Fin r, k ≠ h → m k = 0
  have h_inProduct_of_diag_nonneg : ∀ (x : Index → ℝ),
      (∀ i : Index, diagonal i → 0 ≤ x i) →
      (∀ i : Index, ¬ diagonal i → x i = 0) →
      inProduct x := by
    intro x hdiag hoff
    refine ⟨fun i => hdiag (Sum.inl i) trivial, fun h v => ?_⟩
    dsimp only [quadraticForm]
    refine Finset.sum_nonneg fun i _ => ?_
    have hrow : Finset.sum Finset.univ (fun j => v i * smat x h i j * v j) =
        v i * x (upper h i i le_rfl) * v i := by
      rw [Finset.sum_eq_single i]
      · simp only [smat, le_refl, ↓reduceDIte, upperEntry, ↓reduceIte]
      · intro j _ hji
        have hsm : smat x h i j = 0 := by
          dsimp only [smat, upperEntry]
          by_cases hij : i ≤ j
          · simp only [hij, ↓reduceDIte, Ne.symm hji, ↓reduceIte]
            have hnd : ¬ diagonal (upper h i j hij) := by
              dsimp only [diagonal, upper]; exact fun h => hji h.symm
            rw [hoff _ hnd, zero_div]
          · simp only [hij, ↓reduceDIte, hji, ↓reduceIte]
            have hnd : ¬ diagonal (upper h j i (le_of_lt (lt_of_not_ge hij))) := by
              dsimp only [diagonal, upper]; exact hji
            rw [hoff _ hnd, zero_div]
        rw [hsm, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hrow]
    have hx := hdiag (upper h i i le_rfl) rfl
    have : v i * x (upper h i i le_rfl) * v i = x (upper h i i le_rfl) * v i ^ 2 := by ring
    rw [this]
    exact mul_nonneg hx (sq_nonneg _)
  have h_allScalar_inProduct : allScalar → ∀ x : Index → ℝ, inProduct x ↔ ∀ i : Index, 0 ≤ x i := by
    intro hall x
    constructor
    · rintro ⟨hp, hr⟩ i
      rcases i with i | ⟨h, ⟨⟨a, b⟩, hab⟩⟩
      · exact hp i
      · have hm := hall h
        have hab_eq : a = b := Fin.ext (by omega)
        subst hab_eq
        have hq := hr h (fun _ => 1)
        have hsub : Subsingleton (Fin (m h)) :=
          ⟨fun x y => Fin.ext (by omega)⟩
        have hsum : quadraticForm (smat x h) (fun _ => 1) = x (upper h a a le_rfl) := by
          dsimp only [quadraticForm]
          rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
          · simp only [smat, le_refl, ↓reduceDIte, upperEntry, ↓reduceIte, one_mul, mul_one]
          · intro j _ hja; exact absurd (Subsingleton.elim j a) hja
          · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro j _ hja; exact absurd (Subsingleton.elim j a) hja
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [hsum] at hq
        exact hq
    · intro hnn
      refine h_inProduct_of_diag_nonneg x (fun i _ => hnn i) (fun i hnd => ?_)
      exfalso
      rcases i with i | ⟨h, ⟨⟨a, b⟩, hab⟩⟩
      · exact hnd trivial
      · have hm := hall h; have := a.isLt; have := b.isLt
        have hab_eq : a = b := Fin.ext (by omega)
        exact hnd hab_eq
  have h_allScalar_zvp_iff_bd : allScalar → ∀ X : Index → Index → ℝ, zvp X ↔ bd X := by
    intro hall X
    have hall_diag : ∀ i : Index, diagonal i := by
      intro i
      rcases i with i | ⟨h, ⟨⟨a, b⟩, hab⟩⟩
      · trivial
      · have hm := hall h; have := a.isLt; have := b.isLt
        have hab_eq : a = b := Fin.ext (by omega)
        exact hab_eq
    constructor
    · rintro ⟨hpsd, hnn, _⟩
      refine ⟨hpsd, fun x hx => ?_⟩
      have hx' := (h_allScalar_inProduct hall x).mp hx
      refine (h_allScalar_inProduct hall (fun i => ∑ j, X i j * x j)).mpr fun i => ?_
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hx' j)
      by_cases hij : i = j
      · subst hij; exact psd_diag_nonneg hpsd.2 i
      · exact hnn i j (hall_diag i) (hall_diag j) hij
    · rintro ⟨hpsd, hbd⟩
      refine ⟨hpsd, ?_, ?_⟩
      · intro i j _ _ _
        have hx : inProduct (fun k => if k = j then 1 else 0) :=
          (h_allScalar_inProduct hall (fun k => if k = j then 1 else 0)).mpr fun k => by
            split_ifs <;> norm_num
        have hy := (h_allScalar_inProduct hall (fun i => ∑ k, X i k * (if k = j then 1 else 0))).mp
          (hbd (fun k => if k = j then 1 else 0) hx)
        have hyi := hy i
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hyi
        exact hyi
      · intro h i j hij
        have hm := hall h
        omega
  have h_upper_inj : ∀ {h1 h2 : Fin r} {a1 b1 : Fin (m h1)} {a2 b2 : Fin (m h2)}
      {p1 : a1 ≤ b1} {p2 : a2 ≤ b2},
      upper h1 a1 b1 p1 = upper h2 a2 b2 p2 →
      h1 = h2 ∧ a1.val = a2.val ∧ b1.val = b2.val := by
    intro h1 h2 a1 b1 a2 b2 p1 p2 heq
    dsimp only [upper] at heq
    injection heq with heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, h2⟩
    rw [heq_eq_eq] at h2
    rcases Prod.mk.inj (Subtype.mk.inj h2) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  have h_singleSizeTwo_zvp_to_bd : singleSizeTwo → ∀ X : Index → Index → ℝ, zvp X → bd X := by
    rintro ⟨hp0, h0, hm0, hother⟩ X ⟨hpsd, hnn, hbound⟩
    refine ⟨hpsd, fun x hx => ?_⟩
    let i0 : Fin (m h0) := ⟨0, by omega⟩
    let i1 : Fin (m h0) := ⟨1, by omega⟩
    have hi01_lt : i0 < i1 := by show (0 : ℕ) < 1; omega
    let e00 : Index := upper h0 i0 i0 le_rfl
    let e11 : Index := upper h0 i1 i1 le_rfl
    let e01 : Index := upper h0 i0 i1 (le_of_lt hi01_lt)
    have hne00_11 : e00 ≠ e11 := fun h => by
      have := (h_upper_inj h).2.1; simp [i0, i1] at this
    have hne00_01 : e00 ≠ e01 := fun h => by
      have := (h_upper_inj h).2.2; simp [i0, i1] at this
    have hne11_01 : e11 ≠ e01 := fun h => by
      have := (h_upper_inj h).2.1; simp [i0, i1] at this
    have huniv : (Finset.univ : Finset Index) = {e00, e11, e01} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases z with j | ⟨h, ⟨⟨a, b⟩, hab⟩⟩
      · exfalso; have := j.isLt; omega
      · have hh : h = h0 := by
          by_contra hne
          have h0m := hother h hne
          omega
        subst hh
        have ha : a = i0 ∨ a = i1 := by
          have := a.isLt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : a.val < 2)) with h1 | h1
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext h1
        have hb : b = i0 ∨ b = i1 := by
          have := b.isLt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : b.val < 2)) with h1 | h1
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext h1
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · left; rfl
        · right; right; rfl
        · exfalso; exact not_le_of_gt hi01_lt hab
        · right; left; rfl
    have hsum3 : ∀ f : Index → ℝ, Finset.sum Finset.univ f = f e00 + f e11 + f e01 := by
      intro f
      rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [hne11_01]
      · simp [hne00_11, hne00_01]
    have hPSD3 : ∀ u v w : ℝ,
        0 ≤ X e00 e00 * u ^ 2 + X e11 e11 * v ^ 2 + X e01 e01 * w ^ 2 +
          2 * X e00 e11 * u * v + 2 * X e00 e01 * u * w + 2 * X e11 e01 * v * w := by
      intro u v w
      let z : Index → ℝ := fun k => if k = e00 then u else if k = e11 then v else w
      have hz := hpsd.2 z
      dsimp only [quadraticForm] at hz
      simp only [hsum3, z, ↓reduceIte, hne11_01.symm, hne00_11.symm, hne00_01.symm] at hz
      have hs01 : X e11 e00 = X e00 e11 := hpsd.1 e11 e00
      have hs02 : X e01 e00 = X e00 e01 := hpsd.1 e01 e00
      have hs12 : X e01 e11 = X e11 e01 := hpsd.1 e01 e11
      rw [hs01, hs02, hs12] at hz
      linarith
    have hd_nn : 0 ≤ X e00 e11 := hnn e00 e11 rfl rfl hne00_11
    have hc_le : X e01 e01 ≤ 2 * X e00 e11 := hbound h0 i0 i1 hi01_lt
    have hq_eq : ∀ (z : Index → ℝ) (v : Fin 2 → ℝ),
        quadraticForm (smat z h0) (fun j => v ⟨j.val, by omega⟩) =
        v 0 * (z e00 * v 0 + (z e01 / Real.sqrt 2) * v 1) +
        v 1 * ((z e01 / Real.sqrt 2) * v 0 + z e11 * v 1) := by
      intro z v
      have hfin : (Finset.univ : Finset (Fin (m h0))) = {i0, i1} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have := j.isLt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j.val < 2)) with h1 | h1
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext h1
      have hi01_ne : i0 ≠ i1 := ne_of_lt hi01_lt
      dsimp only [quadraticForm]
      rw [hfin, Finset.sum_pair hi01_ne, Finset.sum_pair hi01_ne, Finset.sum_pair hi01_ne]
      have h00 : smat z h0 i0 i0 = z e00 := by simp [smat, upperEntry, e00]
      have h11 : smat z h0 i1 i1 = z e11 := by simp [smat, upperEntry, e11]
      have h01 : smat z h0 i0 i1 = z e01 / Real.sqrt 2 := by
        simp [smat, upperEntry, e01, le_of_lt hi01_lt, hi01_ne]
      have h10 : smat z h0 i1 i0 = z e01 / Real.sqrt 2 := by
        have hnot : ¬ (i1 ≤ i0) := not_le_of_gt hi01_lt
        simp [smat, upperEntry, e01, hnot, hi01_ne]
      rw [h00, h11, h01, h10]
      have hv0 : (⟨i0.val, by omega⟩ : Fin 2) = 0 := rfl
      have hv1 : (⟨i1.val, by omega⟩ : Fin 2) = 1 := rfl
      rw [hv0, hv1]
      ring
    have hx_cone : 0 ≤ x e00 ∧ 0 ≤ x e11 ∧ x e01 ^ 2 ≤ 2 * x e00 * x e11 := by
      rw [← psd_2x2_iff]
      intro v
      rw [← hq_eq x v]
      exact hx.2 h0 _
    have hy_cone := zvp_singleSizeTwo_3x3 hPSD3 hd_nn hc_le hx_cone.1 hx_cone.2.1 hx_cone.2.2
    refine ⟨fun i => by exfalso; have := i.isLt; omega, fun h v => ?_⟩
    by_cases hh : h = h0
    · subst hh
      let w : Fin 2 → ℝ := fun j => v ⟨j.val, by omega⟩
      have hv_eq : v = fun j => w ⟨j.val, by omega⟩ := by
        funext j; rfl
      rw [hv_eq, hq_eq (fun i => ∑ j, X i j * x j) w]
      have hy0 : (Finset.sum Finset.univ fun j => X e00 j * x j) =
          X e00 e00 * x e00 + X e00 e11 * x e11 + X e00 e01 * x e01 := hsum3 _
      have hy1 : (Finset.sum Finset.univ fun j => X e11 j * x j) =
          X e00 e11 * x e00 + X e11 e11 * x e11 + X e11 e01 * x e01 := by
        rw [hsum3, hpsd.1 e11 e00]
      have hy2 : (Finset.sum Finset.univ fun j => X e01 j * x j) =
          X e00 e01 * x e00 + X e11 e01 * x e11 + X e01 e01 * x e01 := by
        rw [hsum3, hpsd.1 e01 e00, hpsd.1 e01 e11]
      rw [hy0, hy1, hy2]
      exact (psd_2x2_iff _ _ _).mpr hy_cone w
    · have hm0' : m h = 0 := hother h hh
      dsimp only [quadraticForm]
      have hemp : (Finset.univ : Finset (Fin (m h))) = ∅ := by
        ext j; exfalso; have := j.isLt; have := hother h hh; omega
      rw [hemp, Finset.sum_empty]
  have h_not_allScalar_bd_not_zvp : ¬ allScalar → ¬ (∀ X : Index → Index → ℝ, bd X → zvp X) := by
    intro hnot hall_bd
    simp only [allScalar, not_forall, not_le] at hnot
    rcases hnot with ⟨h0, hm0⟩
    let X : Index → Index → ℝ := fun i j => if i = j then 1 else 0
    have hbdX : bd X := by
      refine ⟨⟨fun i j => by dsimp [X]; split_ifs <;> simp_all, fun x => ?_⟩, fun x hx => ?_⟩
      · dsimp only [quadraticForm, X]
        refine Finset.sum_nonneg fun i _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        nlinarith [sq_nonneg (x i)]
      · have hfx : (fun i => Finset.sum Finset.univ (fun j => X i j * x j)) = x := by
          funext i; dsimp only [X]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hfx]
        exact hx
    have hzvpX := hall_bd X hbdX
    let i0 : Fin (m h0) := ⟨0, by omega⟩
    let i1 : Fin (m h0) := ⟨1, by omega⟩
    have hlt : i0 < i1 := by show (0 : ℕ) < 1; omega
    have hle := hzvpX.2.2 h0 i0 i1 hlt
    have hne : upper h0 i0 i0 le_rfl ≠ upper h0 i1 i1 le_rfl := fun h => by
      have := (h_upper_inj h).2.1; simp [i0, i1] at this
    simp only [X, ↓reduceIte, hne, mul_zero] at hle
    norm_num at hle
  have h_neither_zvp_not_bd : ¬ allScalar → ¬ singleSizeTwo → ¬ (∀ X : Index → Index → ℝ, zvp X → bd X) := by
    intro hnotScalar hnotSingle hall_zvp
    simp only [allScalar, not_forall, not_le] at hnotScalar
    rcases hnotScalar with ⟨h0, hm0⟩
    let i0 : Fin (m h0) := ⟨0, by omega⟩
    let i1 : Fin (m h0) := ⟨1, by omega⟩
    have hi01_lt : i0 < i1 := by show (0 : ℕ) < 1; omega
    let e00 : Index := upper h0 i0 i0 le_rfl
    let e11 : Index := upper h0 i1 i1 le_rfl
    let e01 : Index := upper h0 i0 i1 (le_of_lt hi01_lt)
    have hne00_11 : e00 ≠ e11 := fun h => by
      have := (h_upper_inj h).2.1; simp [i0, i1] at this
    have hne00_01 : e00 ≠ e01 := fun h => by
      have := (h_upper_inj h).2.2; simp [i0, i1] at this
    have hne11_01 : e11 ≠ e01 := fun h => by
      have := (h_upper_inj h).2.1; simp [i0, i1] at this
    have hex_z : ∃ z : Index, diagonal z ∧ z ≠ e00 ∧ z ≠ e11 ∧ z ≠ e01 := by
      by_cases hp : 0 < p
      · refine ⟨Sum.inl ⟨0, hp⟩, trivial, ?_, ?_, ?_⟩ <;> simp [e00, e11, e01, upper]
      · have hp0 : p = 0 := by omega
        by_cases hm3 : 3 ≤ m h0
        · let i2 : Fin (m h0) := ⟨2, by omega⟩
          refine ⟨upper h0 i2 i2 le_rfl, rfl, ?_, ?_, ?_⟩
          · intro h; have := (h_upper_inj h).2.1; simp [i0, i2] at this
          · intro h; have := (h_upper_inj h).2.1; simp [i1, i2] at this
          · intro h; have := (h_upper_inj h).2.1; simp [i0, i2] at this
        · have hm2 : m h0 = 2 := by omega
          have hexk : ∃ k : Fin r, k ≠ h0 ∧ 0 < m k := by
            by_contra hall0
            push Not at hall0
            apply hnotSingle
            exact ⟨hp0, h0, hm2, fun k hk => Nat.eq_zero_of_le_zero (hall0 k hk)⟩
          rcases hexk with ⟨k, hkh0, hmk⟩
          let k0 : Fin (m k) := ⟨0, hmk⟩
          refine ⟨upper k k0 k0 le_rfl, rfl, ?_, ?_, ?_⟩
          · intro h; exact hkh0 (h_upper_inj h).1
          · intro h; exact hkh0 (h_upper_inj h).1
          · intro h; exact hkh0 (h_upper_inj h).1
    rcases hex_z with ⟨z, hz_diag, hz00, hz11, hz01⟩
    let v1 : Index → ℝ := fun i => if i = e00 ∨ i = e11 then 1 else 0
    let v2 : Index → ℝ := fun i => if i = z then 1 else if i = e01 then Real.sqrt 2 else 0
    let X : Index → Index → ℝ := fun i j => v1 i * v1 j + v2 i * v2 j
    have hv1_nn : ∀ i, 0 ≤ v1 i := fun i => by dsimp [v1]; split_ifs <;> norm_num
    have hv2_nn : ∀ i, 0 ≤ v2 i := fun i => by dsimp [v2]; split_ifs <;> positivity
    have hX_zvp : zvp X := by
      refine ⟨⟨fun i j => by dsimp [X]; ring, fun x => ?_⟩, fun i j _ _ _ => ?_, fun h i j hij => ?_⟩
      · dsimp only [quadraticForm, X]
        have hsq : Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
            (fun j => x i * (v1 i * v1 j + v2 i * v2 j) * x j)) =
            (Finset.sum Finset.univ (fun i => x i * v1 i)) ^ 2 +
            (Finset.sum Finset.univ (fun i => x i * v2 i)) ^ 2 := by
          simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hsq]
        positivity
      · dsimp only [X]
        exact add_nonneg (mul_nonneg (hv1_nn i) (hv1_nn j)) (mul_nonneg (hv2_nn i) (hv2_nn j))
      · by_cases heq : upper h i j (le_of_lt hij) = e01
        · rw [heq]
          have hinj := h_upper_inj heq
          rcases hinj with ⟨rfl, hi_val, hj_val⟩
          have hi_eq : i = i0 := Fin.ext hi_val
          have hj_eq : j = i1 := Fin.ext hj_val
          subst hi_eq; subst hj_eq
          have h1 : X e01 e01 = 2 := by
            dsimp only [X, v1, v2]
            simp only [hne00_01.symm, hne11_01.symm, or_self, ↓reduceIte, hz01.symm,
              mul_zero, zero_add]
            have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
            nlinarith
          have h2 : X e00 e11 = 1 := by
            dsimp only [X, v1, v2]
            simp only [true_or, or_true, ↓reduceIte, hz00.symm, hz11.symm, hne00_01, hne11_01,
              mul_one, mul_zero, add_zero]
          change X e01 e01 ≤ 2 * X e00 e11
          linarith
        · have hv1_0 : v1 (upper h i j (le_of_lt hij)) = 0 := by
            dsimp only [v1]
            have h1 : upper h i j (le_of_lt hij) ≠ e00 := by
              intro hc; have hdiag : diagonal (upper h i j (le_of_lt hij)) := by rw [hc]; rfl
              exact ne_of_lt hij hdiag
            have h2 : upper h i j (le_of_lt hij) ≠ e11 := by
              intro hc; have hdiag : diagonal (upper h i j (le_of_lt hij)) := by rw [hc]; rfl
              exact ne_of_lt hij hdiag
            simp [h1, h2]
          have hv2_0 : v2 (upper h i j (le_of_lt hij)) = 0 := by
            dsimp only [v2]
            have h1 : upper h i j (le_of_lt hij) ≠ z := by
              intro hc; have hdiag : diagonal (upper h i j (le_of_lt hij)) := by rw [hc]; exact hz_diag
              exact ne_of_lt hij hdiag
            simp [h1, heq]
          have h0_eq : X (upper h i j (le_of_lt hij)) (upper h i j (le_of_lt hij)) = 0 := by
            dsimp only [X]; rw [hv1_0, hv2_0]; ring
          dsimp only
          rw [h0_eq]
          dsimp only [X]
          linarith [mul_nonneg (hv1_nn (upper h i i le_rfl)) (hv1_nn (upper h j j le_rfl)),
            mul_nonneg (hv2_nn (upper h i i le_rfl)) (hv2_nn (upper h j j le_rfl))]
    have hbdX := hall_zvp X hX_zvp
    let x : Index → ℝ := fun k => if k = z then 1 else 0
    have hx_in : inProduct x := by
      refine h_inProduct_of_diag_nonneg x (fun i _ => by dsimp [x]; split_ifs <;> norm_num) ?_
      intro i hnd
      dsimp only [x]
      have hne : i ≠ z := fun h => hnd (h ▸ hz_diag)
      simp [hne]
    have hy_in := hbdX.2 x hx_in
    let y : Index → ℝ := fun i => Finset.sum Finset.univ (fun j => X i j * x j)
    have hy_eq : ∀ i, y i = v2 i := by
      intro i
      dsimp only [y, x]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [X, v1, v2]
      simp [hz00, hz11]
    let w : Fin (m h0) → ℝ := fun a => if a = i0 then 1 else if a = i1 then -1 else 0
    have hw_nn := hy_in.2 h0 w
    have hw_val : quadraticForm (smat y h0) w = -2 := by
      have hi01_ne : i0 ≠ i1 := ne_of_lt hi01_lt
      have hy00 : y e00 = 0 := by rw [hy_eq]; dsimp [v2]; simp [hz00.symm, hne00_01]
      have hy11 : y e11 = 0 := by rw [hy_eq]; dsimp [v2]; simp [hz11.symm, hne11_01]
      have hy01 : y e01 = Real.sqrt 2 := by rw [hy_eq]; dsimp [v2]; simp [hz01.symm]
      have hs00 : smat y h0 i0 i0 = 0 := by simp [smat, upperEntry, ← show e00 = upper h0 i0 i0 le_rfl from rfl, hy00]
      have hs11 : smat y h0 i1 i1 = 0 := by simp [smat, upperEntry, ← show e11 = upper h0 i1 i1 le_rfl from rfl, hy11]
      have hspos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hs01 : smat y h0 i0 i1 = 1 := by
        simp [smat, upperEntry, le_of_lt hi01_lt, hi01_ne, ← show e01 = upper h0 i0 i1 (le_of_lt hi01_lt) from rfl, hy01]
      have hs10 : smat y h0 i1 i0 = 1 := by
        have hnot : ¬ (i1 ≤ i0) := not_le_of_gt hi01_lt
        simp [smat, upperEntry, hnot, hi01_ne, ← show e01 = upper h0 i0 i1 (le_of_lt hi01_lt) from rfl, hy01]
      dsimp only [quadraticForm]
      have hinner : ∀ a : Fin (m h0),
          Finset.sum Finset.univ (fun b => w a * smat y h0 a b * w b) =
            w a * smat y h0 a i0 * w i0 + w a * smat y h0 a i1 * w i1 := by
        intro a
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (m h0))))]
        · rw [Finset.sum_pair hi01_ne]
        · intro b _ hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [w, hb.1, hb.2]
      simp_rw [hinner]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (m h0))))]
      · rw [Finset.sum_pair hi01_ne]
        simp only [w, ↓reduceIte, hi01_ne.symm, hs00, hs11, hs01, hs10]
        ring
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp [w, ha.1, ha.2]
    change 0 ≤ quadraticForm (smat y h0) w at hw_nn
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hall
    by_contra hnot
    rw [not_or] at hnot
    exact h_neither_zvp_not_bd hnot.1 hnot.2 hall
  · rintro (h | h) X hX
    · exact (h_allScalar_zvp_iff_bd h X).mp hX
    · exact h_singleSizeTwo_zvp_to_bd h X hX
  · intro hall
    by_contra hnot
    exact h_not_allScalar_bd_not_zvp hnot hall
  · intro hall X hX
    exact (h_allScalar_zvp_iff_bd hall X).mpr hX
