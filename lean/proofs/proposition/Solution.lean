import Target

private def PF2 (a : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ a k) ∧
  ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → i + l = j + k → a i * a l ≤ a j * a k

private lemma pf2_const (c : ℝ) (hc : 0 ≤ c) : PF2 (fun k => if k = 0 then c else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs <;> linarith, ?_⟩
  intro i j k l hij hjk hkl hsum
  dsimp only
  by_cases hi : i = 0
  · subst hi
    by_cases hl : l = 0
    · have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hl hj hk; simp
    · simp [hl]
      split_ifs <;> nlinarith
  · simp [hi]
    split_ifs <;> nlinarith

private lemma pf2_mul_add_C (a : ℕ → ℝ) (ha : PF2 a) (r : ℝ) (hr : 0 ≤ r) :
    PF2 (fun k => (if k = 0 then 0 else a (k - 1)) + r * a k) := by
  have ha0 : ∀ k, 0 ≤ a k := ha.1
  have hpf : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → i + l = j + k → a i * a l ≤ a j * a k := ha.2
  refine ⟨fun k => by dsimp only; split_ifs <;> nlinarith [ha0 k, ha0 (k - 1)], ?_⟩
  intro i j k l hij hjk hkl hsum
  dsimp only
  have h1 : (if i = 0 then 0 else a (i - 1)) * (if l = 0 then 0 else a (l - 1)) ≤
      (if j = 0 then 0 else a (j - 1)) * (if k = 0 then 0 else a (k - 1)) := by
    by_cases hi : i = 0
    · subst hi; simp
      split_ifs <;> nlinarith [ha0 (j - 1), ha0 (k - 1)]
    · have hj : j ≠ 0 := by omega
      have hk : k ≠ 0 := by omega
      have hl : l ≠ 0 := by omega
      simp [hi, hj, hk, hl]
      exact hpf (i - 1) (j - 1) (k - 1) (l - 1) (by omega) (by omega) (by omega) (by omega)
  have h2 : (if i = 0 then 0 else a (i - 1)) * a l ≤ (if j = 0 then 0 else a (j - 1)) * a k := by
    by_cases hi : i = 0
    · subst hi; simp
      split_ifs <;> nlinarith [ha0 (j - 1), ha0 k]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
      exact hpf (i - 1) (j - 1) k l (by omega) (by omega) hkl (by omega)
  have h3 : a i * (if l = 0 then 0 else a (l - 1)) ≤ a j * (if k = 0 then 0 else a (k - 1)) := by
    by_cases hl : l = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hl hi hj hk; simp
    · by_cases hk : k = 0
      · have hl0 : l = 0 := by omega
        exact absurd hl0 hl
      · simp [hl, hk]
        by_cases hjk' : j ≤ k - 1
        · exact hpf i j (k - 1) (l - 1) hij hjk' (by omega) (by omega)
        · have hjk_eq : j = k := by omega
          subst hjk_eq
          by_cases hij_eq : i = j
          · have hlj : l = j := by omega
            subst hij_eq hlj; simp
          · have h := hpf i (j - 1) j (l - 1) (by omega) (by omega) (by omega) (by omega)
            linarith
  have h4 : a i * a l ≤ a j * a k := hpf i j k l hij hjk hkl hsum
  have h2' : r * ((if i = 0 then 0 else a (i - 1)) * a l) ≤ r * ((if j = 0 then 0 else a (j - 1)) * a k) :=
    mul_le_mul_of_nonneg_left h2 hr
  have h3' : r * (a i * (if l = 0 then 0 else a (l - 1))) ≤ r * (a j * (if k = 0 then 0 else a (k - 1))) :=
    mul_le_mul_of_nonneg_left h3 hr
  have h4' : r ^ 2 * (a i * a l) ≤ r ^ 2 * (a j * a k) :=
    mul_le_mul_of_nonneg_left h4 (sq_nonneg r)
  linarith

private def HasNonposRoots (p : Polynomial ℝ) : Prop :=
  ∃ (c : ℝ) (rs : List ℝ), 0 ≤ c ∧ (∀ r ∈ rs, 0 ≤ r) ∧
    p = Polynomial.C c * (rs.map (fun r => Polynomial.X + Polynomial.C r)).prod

private lemma hasNonposRoots_pf2 {p : Polynomial ℝ} (hp : HasNonposRoots p) :
    PF2 (fun k => p.coeff k) := by
  rcases hp with ⟨c, rs, hc, hrs, rfl⟩
  induction rs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    have heq : (fun k => (Polynomial.C c).coeff k) = (fun k => if k = 0 then c else 0) := by
      ext k; simp [Polynomial.coeff_C]
    rw [heq]
    exact pf2_const c hc
  | cons r rs ih =>
    have hr : 0 ≤ r := hrs r (by simp)
    have hrs' : ∀ x ∈ rs, 0 ≤ x := fun x hx => hrs x (by simp [hx])
    have hq := ih hrs'
    simp only [List.map_cons, List.prod_cons]
    have hmul : Polynomial.C c * ((Polynomial.X + Polynomial.C r) * (rs.map (fun x => Polynomial.X + Polynomial.C x)).prod) =
        (Polynomial.C c * (rs.map (fun x => Polynomial.X + Polynomial.C x)).prod) * (Polynomial.X + Polynomial.C r) := by ring
    rw [hmul]
    have heq : (fun k => ((Polynomial.C c * (rs.map (fun x => Polynomial.X + Polynomial.C x)).prod) *
        (Polynomial.X + Polynomial.C r)).coeff k) =
        (fun k => (if k = 0 then 0 else (Polynomial.C c * (rs.map (fun x => Polynomial.X + Polynomial.C x)).prod).coeff (k - 1)) +
          r * (Polynomial.C c * (rs.map (fun x => Polynomial.X + Polynomial.C x)).prod).coeff k) := by
      ext k
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      cases k with
      | zero => simp; ring
      | succ k => simp [Polynomial.coeff_mul_X]; ring
    rw [heq]
    exact pf2_mul_add_C _ hq r hr

private lemma hasNonposRoots_logConcave {p : Polynomial ℝ} (hp : HasNonposRoots p) (j : ℕ) :
    p.coeff j * p.coeff (j + 2) ≤ (p.coeff (j + 1)) ^ 2 := by
  have h := (hasNonposRoots_pf2 hp).2 j (j + 1) (j + 1) (j + 2) (by omega) (le_refl _) (by omega) (by omega)
  linarith [sq (p.coeff (j + 1))]

private noncomputable def evalC (p : Polynomial ℝ) (z : ℂ) : ℂ :=
  p.eval₂ (algebraMap ℝ ℂ) z

private lemma evalC_add (p q : Polynomial ℝ) (z : ℂ) :
    evalC (p + q) z = evalC p z + evalC q z := Polynomial.eval₂_add _ _

private lemma evalC_mul (p q : Polynomial ℝ) (z : ℂ) :
    evalC (p * q) z = evalC p z * evalC q z := Polynomial.eval₂_mul _ _

private lemma evalC_X (z : ℂ) : evalC Polynomial.X z = z := Polynomial.eval₂_X _ _

private lemma evalC_C (c : ℝ) (z : ℂ) : evalC (Polynomial.C c) z = (c : ℂ) := Polynomial.eval₂_C _ _

private lemma evalC_one (z : ℂ) : evalC 1 z = 1 := Polynomial.eval₂_one _ _

private lemma evalC_zero (z : ℂ) : evalC 0 z = 0 := Polynomial.eval₂_zero _ _

private lemma evalC_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℂ) :
    evalC (∑ i ∈ s, f i) z = ∑ i ∈ s, evalC (f i) z := Polynomial.eval₂_finsetSum _ _ _ _

private lemma im_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).im = r * w.im := by
  simp [Complex.mul_im]

private lemma im_mul_ofReal (w : ℂ) (r : ℝ) : (w * (r : ℂ)).im = w.im * r := by
  simp [Complex.mul_im]

private def Interlaces (P Q : Polynomial ℝ) : Prop :=
  (∀ z : ℂ, 0 < z.im → 0 ≤ (evalC Q z * starRingEnd ℂ (evalC P z)).im) ∧
  (∀ z : ℂ, 0 < z.im → 0 ≤ (z * evalC P z * starRingEnd ℂ (evalC Q z)).im)

private lemma interlaces_refl (P : Polynomial ℝ) : Interlaces P P := by
  refine ⟨fun z _ => ?_, fun z hz => ?_⟩
  · have h : evalC P z * starRingEnd ℂ (evalC P z) = (Complex.normSq (evalC P z) : ℂ) := by
      rw [Complex.mul_conj]
    rw [h, Complex.ofReal_im]
  · have h : z * evalC P z * starRingEnd ℂ (evalC P z) = z * (Complex.normSq (evalC P z) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj]
    rw [h, im_mul_ofReal]
    exact mul_nonneg (le_of_lt hz) (Complex.normSq_nonneg _)

private lemma interlaces_zero_left (Q : Polynomial ℝ) : Interlaces 0 Q := by
  refine ⟨fun z _ => by simp [evalC_zero], fun z _ => by simp [evalC_zero]⟩

private lemma interlaces_zero_right (P : Polynomial ℝ) : Interlaces P 0 := by
  refine ⟨fun z _ => by simp [evalC_zero], fun z _ => by simp [evalC_zero]⟩

private lemma interlaces_add_right {P Q₁ Q₂ : Polynomial ℝ}
    (h1 : Interlaces P Q₁) (h2 : Interlaces P Q₂) : Interlaces P (Q₁ + Q₂) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [evalC_add, add_mul, Complex.add_im]
    exact add_nonneg (h1.1 z hz) (h2.1 z hz)
  · rw [evalC_add, map_add, mul_add, Complex.add_im]
    exact add_nonneg (h1.2 z hz) (h2.2 z hz)

private lemma interlaces_add_left {P₁ P₂ Q : Polynomial ℝ}
    (h1 : Interlaces P₁ Q) (h2 : Interlaces P₂ Q) : Interlaces (P₁ + P₂) Q := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [evalC_add, map_add, mul_add, Complex.add_im]
    exact add_nonneg (h1.1 z hz) (h2.1 z hz)
  · rw [evalC_add, mul_add, add_mul, Complex.add_im]
    exact add_nonneg (h1.2 z hz) (h2.2 z hz)

private lemma interlaces_smul_right {P Q : Polynomial ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : Interlaces P Q) : Interlaces P (Polynomial.C c * Q) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [evalC_mul, evalC_C, mul_assoc, im_ofReal_mul]
    exact mul_nonneg hc (h.1 z hz)
  · rw [evalC_mul, evalC_C, map_mul, Complex.conj_ofReal]
    have heq : z * evalC P z * ((c : ℂ) * starRingEnd ℂ (evalC Q z)) =
        (c : ℂ) * (z * evalC P z * starRingEnd ℂ (evalC Q z)) := by ring
    rw [heq, im_ofReal_mul]
    exact mul_nonneg hc (h.2 z hz)

private lemma interlaces_sum_right {ι : Type*} (s : Finset ι) (P : Polynomial ℝ) (f : ι → Polynomial ℝ)
    (h : ∀ i ∈ s, Interlaces P (f i)) : Interlaces P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using interlaces_zero_right P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact interlaces_add_right (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma interlaces_sum_left {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (Q : Polynomial ℝ)
    (h : ∀ i ∈ s, Interlaces (f i) Q) : Interlaces (∑ i ∈ s, f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using interlaces_zero_left Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact interlaces_add_left (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma interlaces_mul_X {P Q : Polynomial ℝ} (h : Interlaces P Q) :
    Interlaces Q (Polynomial.X * P) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [evalC_mul, evalC_X]
    exact h.2 z hz
  · rw [evalC_mul, evalC_X, map_mul]
    have heq : z * evalC Q z * (starRingEnd ℂ z * starRingEnd ℂ (evalC P z)) =
        (Complex.normSq z : ℂ) * (evalC Q z * starRingEnd ℂ (evalC P z)) := by
      have hz' : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
      linear_combination (evalC Q z * starRingEnd ℂ (evalC P z)) * hz'
    rw [heq, im_ofReal_mul]
    exact mul_nonneg (Complex.normSq_nonneg z) (h.1 z hz)

private lemma interlaces_sv_step {A B : Polynomial ℝ} (hBA : Interlaces B A) :
    Interlaces (A + B) (A + Polynomial.X * B) := by
  have hAXB : Interlaces A (Polynomial.X * B) := interlaces_mul_X hBA
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := hBA.1 z hz
    have h2 := hAXB.1 z hz
    have heq : evalC (A + Polynomial.X * B) z * starRingEnd ℂ (evalC (A + B) z) =
        (Complex.normSq (evalC A z) : ℂ) +
        (evalC A z * starRingEnd ℂ (evalC B z)) +
        (evalC (Polynomial.X * B) z * starRingEnd ℂ (evalC A z)) +
        z * (Complex.normSq (evalC B z) : ℂ) := by
      simp only [evalC_add, evalC_mul, evalC_X, map_add]
      have hA : evalC A z * starRingEnd ℂ (evalC A z) = (Complex.normSq (evalC A z) : ℂ) := Complex.mul_conj _
      have hB : evalC B z * starRingEnd ℂ (evalC B z) = (Complex.normSq (evalC B z) : ℂ) := Complex.mul_conj _
      linear_combination hA + z * hB
    rw [heq]
    simp only [Complex.add_im, Complex.ofReal_im, im_mul_ofReal, zero_add]
    have h4 : 0 ≤ z.im * Complex.normSq (evalC B z) := mul_nonneg (le_of_lt hz) (Complex.normSq_nonneg _)
    linarith
  · have h1 := hBA.1 z hz
    have h2 := hAXB.1 z hz
    have heq : z * evalC (A + B) z * starRingEnd ℂ (evalC (A + Polynomial.X * B) z) =
        z * (Complex.normSq (evalC A z) : ℂ) +
        (Complex.normSq z : ℂ) * (evalC A z * starRingEnd ℂ (evalC B z)) +
        (evalC (Polynomial.X * B) z * starRingEnd ℂ (evalC A z)) +
        ((Complex.normSq z : ℂ) * (Complex.normSq (evalC B z) : ℂ)) := by
      simp only [evalC_add, evalC_mul, evalC_X, map_add, map_mul]
      have hA : evalC A z * starRingEnd ℂ (evalC A z) = (Complex.normSq (evalC A z) : ℂ) := Complex.mul_conj _
      have hB : evalC B z * starRingEnd ℂ (evalC B z) = (Complex.normSq (evalC B z) : ℂ) := Complex.mul_conj _
      have hZ : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj _
      linear_combination z * hA + (evalC A z * starRingEnd ℂ (evalC B z)) * hZ +
        (evalC B z * starRingEnd ℂ (evalC B z)) * hZ + (Complex.normSq z : ℂ) * hB
    rw [heq]
    simp only [Complex.add_im, im_mul_ofReal, im_ofReal_mul, Complex.ofReal_im, zero_mul, add_zero]
    have h3 : 0 ≤ z.im * Complex.normSq (evalC A z) := mul_nonneg (le_of_lt hz) (Complex.normSq_nonneg _)
    have h4 : 0 ≤ Complex.normSq z * (evalC A z * starRingEnd ℂ (evalC B z)).im :=
      mul_nonneg (Complex.normSq_nonneg z) h1
    linarith

private noncomputable def eulerianA : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 0
  | 1, j => if j = 0 then 1 else 0
  | d + 2, j =>
      if j < d + 2 then
        Polynomial.X * (∑ l ∈ Finset.range j, eulerianA (d + 1) l) +
          (∑ l ∈ Finset.Ico j (d + 1), eulerianA (d + 1) l)
      else 0

private lemma eulerianA_coeff_nonneg : ∀ d j k, 0 ≤ (eulerianA d j).coeff k := by
  intro d
  induction d with
  | zero => intro j k; simp [eulerianA]
  | succ d ih =>
    cases d with
    | zero =>
      intro j k
      simp only [eulerianA]
      split_ifs
      · simp [Polynomial.coeff_one]; split_ifs <;> linarith
      · simp
    | succ d =>
      intro j k
      simp only [eulerianA]
      split_ifs
      · rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
        have h1 : 0 ≤ ∑ l ∈ Finset.Ico j (d + 1), (eulerianA (d + 1) l).coeff k :=
          Finset.sum_nonneg (fun l _ => ih l k)
        cases k with
        | zero => simp; exact h1
        | succ k =>
          rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
          exact add_nonneg (Finset.sum_nonneg (fun l _ => ih l k)) h1
      · simp

private lemma eulerianA_coeff_zero : ∀ d j, 0 < d → (eulerianA d j).coeff 0 = if j = 0 then 1 else 0 := by
  intro d
  induction d with
  | zero => intro j h; omega
  | succ d ih =>
    cases d with
    | zero =>
      intro j _
      simp only [eulerianA]
      split_ifs <;> simp
    | succ d =>
      intro j _
      simp only [eulerianA]
      by_cases hj : j < d + 2
      · simp only [hj, ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add,
          Polynomial.finsetSum_coeff]
        have hsum : ∑ l ∈ Finset.Ico j (d + 1), (eulerianA (d + 1) l).coeff 0 =
            ∑ l ∈ Finset.Ico j (d + 1), (if l = 0 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun l _ => ih l (Nat.zero_lt_succ d))
        rw [hsum]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte]
          rw [Finset.sum_ite_eq']
          simp
        · simp only [hj0, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro l hl
          rw [Finset.mem_Ico] at hl
          have hl0 : l ≠ 0 := by omega
          simp [hl0]
      · simp only [hj, ↓reduceIte, Polynomial.coeff_zero]
        have hj0 : j ≠ 0 := by omega
        simp [hj0]

private lemma eulerianA_interlaces : ∀ d, ∀ i j, i ≤ j → j < d → Interlaces (eulerianA d i) (eulerianA d j) := by
  intro d
  induction d with
  | zero => intro i j _ hj; omega
  | succ d ih =>
    cases d with
    | zero =>
      intro i j hij hj
      have hi : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi hj0
      exact interlaces_refl _
    | succ d =>
      intro i j hij hj
      have hi : i < d + 2 := by omega
      simp only [eulerianA, hi, hj, ↓reduceIte]
      set X0 := ∑ l ∈ Finset.range i, eulerianA (d + 1) l
      set Y0 := ∑ l ∈ Finset.Ico i j, eulerianA (d + 1) l
      set Z0 := ∑ l ∈ Finset.Ico j (d + 1), eulerianA (d + 1) l
      have hsum1 : ∑ l ∈ Finset.range j, eulerianA (d + 1) l = X0 + Y0 := by
        rw [← Finset.sum_range_add_sum_Ico _ hij]
      have hsum2 : ∑ l ∈ Finset.Ico i (d + 1), eulerianA (d + 1) l = Y0 + Z0 := by
        by_cases hjd : j ≤ d + 1
        · rw [Finset.sum_Ico_consecutive _ hij hjd]
        · omega
      have heq1 : Polynomial.X * X0 + ∑ l ∈ Finset.Ico i (d + 1), eulerianA (d + 1) l =
          (Polynomial.X * X0 + Z0) + Y0 := by rw [hsum2]; ring
      have heq2 : Polynomial.X * ∑ l ∈ Finset.range j, eulerianA (d + 1) l + Z0 =
          (Polynomial.X * X0 + Z0) + Polynomial.X * Y0 := by rw [hsum1]; ring
      rw [heq1, heq2]
      apply interlaces_sv_step
      apply interlaces_add_right
      · apply interlaces_mul_X
        apply interlaces_sum_left
        intro a ha
        apply interlaces_sum_right
        intro b hb
        rw [Finset.mem_range] at ha
        rw [Finset.mem_Ico] at hb
        exact ih a b (by omega) (by omega)
      · apply interlaces_sum_left
        intro a ha
        apply interlaces_sum_right
        intro b hb
        rw [Finset.mem_Ico] at ha hb
        exact ih a b (by omega) (by omega)

private lemma no_uhp_roots_of_interlaces {P Q : Polynomial ℝ}
    (hP : ∀ z : ℂ, 0 < z.im → evalC P z ≠ 0)
    (hQne : Q ≠ 0)
    (hPQ : Interlaces P Q) :
    ∀ z : ℂ, 0 < z.im → evalC Q z ≠ 0 := by
  intro z0 hz0 hQz0
  set QC : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
  have hQCne : QC ≠ 0 := by
    intro h
    apply hQne
    exact Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _) (by simpa [QC] using h)
  have hQCz0 : QC.eval z0 = 0 := by
    simpa [QC, evalC, Polynomial.eval_map] using hQz0
  set m := QC.rootMultiplicity z0
  have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hQCne).2 hQCz0
  have hdvd : (Polynomial.X - Polynomial.C z0) ^ m ∣ QC := Polynomial.pow_rootMultiplicity_dvd QC z0
  rcases hdvd with ⟨R, hR⟩
  have hRz0 : R.eval z0 ≠ 0 := by
    intro hR0
    have hdvd1 : (Polynomial.X - Polynomial.C z0) ∣ R := Polynomial.dvd_iff_isRoot.2 hR0
    rcases hdvd1 with ⟨S, hS⟩
    have hdvd2 : (Polynomial.X - Polynomial.C z0) ^ (m + 1) ∣ QC := by
      refine ⟨S, ?_⟩
      rw [hR, hS, pow_succ]; ring
    have hle : m + 1 ≤ m := (Polynomial.le_rootMultiplicity_iff hQCne).2 hdvd2
    omega
  set w : ℂ := R.eval z0 * starRingEnd ℂ (evalC P z0)
  have hw : w ≠ 0 := mul_ne_zero hRz0 ((map_ne_zero (starRingEnd ℂ)).2 (hP z0 hz0))
  set θ : ℝ := (-Real.pi / 2 - Complex.arg w) / (m : ℝ)
  set u : ℂ := Complex.exp (↑θ * Complex.I)
  have hu_pow : u ^ m * w = -((‖w‖ : ℂ) * Complex.I) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hm_pos)
    have hpow : u ^ m = Complex.exp ((↑(-Real.pi / 2 - Complex.arg w)) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have hθ : (m : ℝ) * θ = -Real.pi / 2 - Complex.arg w := by
        simp only [θ]; exact mul_div_cancel₀ _ hm_ne
      calc (m : ℂ) * (↑θ * Complex.I) = ↑((m : ℝ) * θ) * Complex.I := by push_cast; ring
        _ = ↑(-Real.pi / 2 - Complex.arg w) * Complex.I := by rw [hθ]
    have hw_polar : w = (‖w‖ : ℂ) * Complex.exp (↑(Complex.arg w) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    calc u ^ m * w
        = Complex.exp (↑(-Real.pi / 2 - Complex.arg w) * Complex.I) *
            ((‖w‖ : ℂ) * Complex.exp (↑(Complex.arg w) * Complex.I)) := by rw [hpow]; conv_lhs => arg 2; rw [hw_polar]
      _ = (‖w‖ : ℂ) * (Complex.exp (↑(-Real.pi / 2 - Complex.arg w) * Complex.I) *
            Complex.exp (↑(Complex.arg w) * Complex.I)) := by ring
      _ = (‖w‖ : ℂ) * Complex.exp (↑(-Real.pi / 2) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = (‖w‖ : ℂ) * (-Complex.I) := by
            rw [Complex.exp_mul_I]
            have hc : Complex.cos (↑(-Real.pi / 2)) = 0 := by
              rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]
            have hs : Complex.sin (↑(-Real.pi / 2)) = -1 := by
              rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg, Complex.ofReal_one]
            rw [hc, hs]; ring
      _ = -((‖w‖ : ℂ) * Complex.I) := by ring
  have hcont : Continuous (fun t : ℝ => u ^ m * (R.eval (z0 + (t : ℂ) * u) *
      starRingEnd ℂ (evalC P (z0 + (t : ℂ) * u)))) := by
    have hlin : Continuous (fun t : ℝ => z0 + (t : ℂ) * u) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hPcont : Continuous (fun z : ℂ => evalC P z) := by
      have : (fun z : ℂ => evalC P z) = (fun z : ℂ => (P.map (algebraMap ℝ ℂ)).eval z) := by
        ext z; simp [evalC, Polynomial.eval_map]
      rw [this]; exact (P.map (algebraMap ℝ ℂ)).continuous
    exact continuous_const.mul ((R.continuous.comp hlin).mul (Complex.continuous_conj.comp (hPcont.comp hlin)))
  have hat0 : (u ^ m * (R.eval (z0 + ((0 : ℝ) : ℂ) * u) * starRingEnd ℂ (evalC P (z0 + ((0 : ℝ) : ℂ) * u)))).im = -‖w‖ := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    change (u ^ m * w).im = -‖w‖
    rw [hu_pow]
    simp
  have hneg : (u ^ m * (R.eval (z0 + ((0 : ℝ) : ℂ) * u) * starRingEnd ℂ (evalC P (z0 + ((0 : ℝ) : ℂ) * u)))).im < 0 := by
    rw [hat0]; linarith [norm_pos_iff.2 hw]
  have him_cont : Continuous (fun t : ℝ => (u ^ m * (R.eval (z0 + (t : ℂ) * u) *
      starRingEnd ℂ (evalC P (z0 + (t : ℂ) * u)))).im) := Complex.continuous_im.comp hcont
  have hz_cont : Continuous (fun t : ℝ => (z0 + (t : ℂ) * u).im) :=
    Complex.continuous_im.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hnhds1 : ∀ᶠ t : ℝ in nhds (0 : ℝ), (u ^ m * (R.eval (z0 + (t : ℂ) * u) *
      starRingEnd ℂ (evalC P (z0 + (t : ℂ) * u)))).im < 0 :=
    him_cont.continuousAt.eventually (gt_mem_nhds hneg)
  have hnhds2 : ∀ᶠ t : ℝ in nhds (0 : ℝ), 0 < (z0 + (t : ℂ) * u).im :=
    hz_cont.continuousAt.eventually (lt_mem_nhds (by simpa using hz0))
  rcases Metric.eventually_nhds_iff.1 (hnhds1.and hnhds2) with ⟨δ, hδ, hball⟩
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_ball : dist t (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ
  obtain ⟨ht_neg, ht_uhp⟩ := hball ht_ball
  set z := z0 + (t : ℂ) * u
  have hge := hPQ.1 z ht_uhp
  have hQz : evalC Q z = ((t : ℂ) ^ m * u ^ m) * R.eval z := by
    have : evalC Q z = QC.eval z := by simp [QC, evalC, Polynomial.eval_map]
    rw [this, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hsub : z - z0 = (t : ℂ) * u := by simp [z]
    rw [hsub, mul_pow]
  have hprod : evalC Q z * starRingEnd ℂ (evalC P z) =
      ((t ^ m : ℝ) : ℂ) * (u ^ m * (R.eval z * starRingEnd ℂ (evalC P z))) := by
    rw [hQz]; push_cast; ring
  rw [hprod, im_ofReal_mul] at hge
  have htm_pos : 0 < t ^ m := pow_pos ht_pos m
  have : t ^ m * (u ^ m * (R.eval z * starRingEnd ℂ (evalC P z))).im < 0 :=
    mul_neg_of_pos_of_neg htm_pos ht_neg
  linarith

private lemma eulerianA_zero_no_uhp : ∀ d, 0 < d → ∀ z : ℂ, 0 < z.im → evalC (eulerianA d 0) z ≠ 0 := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    cases d with
    | zero =>
      intro _ z _
      simp [eulerianA, evalC_one]
    | succ d =>
      intro _ z hz
      have hne : eulerianA (d + 2) 0 ≠ 0 := by
        intro h0
        have hc : (eulerianA (d + 2) 0).coeff 0 = 0 := by rw [h0]; simp
        have h1 : (eulerianA (d + 2) 0).coeff 0 = 1 := by
          simpa using eulerianA_coeff_zero (d + 2) 0 (Nat.zero_lt_succ _)
        linarith
      have hint : Interlaces (eulerianA (d + 1) 0) (eulerianA (d + 2) 0) := by
        simp only [eulerianA, Nat.zero_lt_succ, ↓reduceIte, Finset.range_zero, Finset.sum_empty,
          mul_zero, zero_add]
        apply interlaces_sum_right
        intro l hl
        rw [Finset.mem_Ico] at hl
        exact eulerianA_interlaces (d + 1) 0 l (Nat.zero_le l) hl.2
      exact no_uhp_roots_of_interlaces (ih (Nat.zero_lt_succ d)) hne hint z hz

private lemma hasNonposRoots_of_no_uhp {Q : Polynomial ℝ}
    (hnonneg : ∀ k, 0 ≤ Q.coeff k)
    (hno_uhp : ∀ z : ℂ, 0 < z.im → evalC Q z ≠ 0) :
    HasNonposRoots Q := by
  by_cases hQ0 : Q = 0
  · refine ⟨0, [], le_refl 0, by simp, ?_⟩
    simp [hQ0]
  · set QC : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
    have hQCne : QC ≠ 0 := by
      intro h
      exact hQ0 (Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _) (by simpa [QC] using h))
    have hsplits : QC.Splits := IsAlgClosed.splits QC
    have hroots_real : ∀ z ∈ QC.roots, z.im = 0 ∧ z.re ≤ 0 := by
      intro z hz
      have hQz : evalC Q z = 0 := by
        have := (Polynomial.mem_roots hQCne).1 hz
        simpa [QC, evalC, Polynomial.eval_map] using this
      have him_le : z.im ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact hno_uhp z hlt hQz
      have hconj_zero : evalC Q (starRingEnd ℂ z) = 0 := by
        have h : evalC Q (starRingEnd ℂ z) = starRingEnd ℂ (evalC Q z) := by
          simp only [evalC]
          rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp [map_mul, map_pow]
        rw [h, hQz, map_zero]
      have him_ge : 0 ≤ z.im := by
        by_contra hlt
        push Not at hlt
        have hpos : 0 < (starRingEnd ℂ z).im := by simp [hlt]
        exact hno_uhp (starRingEnd ℂ z) hpos hconj_zero
      have him0 : z.im = 0 := le_antisymm him_le him_ge
      have hz_real : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
      have hre_le : z.re ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hQre : Q.eval z.re = 0 := by
          have : ((Q.eval z.re : ℝ) : ℂ) = 0 := by
            have h1 := hQz
            rw [hz_real] at h1
            simp only [evalC, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range] at h1 ⊢
            push_cast
            simpa using h1
          exact Complex.ofReal_eq_zero.1 this
        have hgt : 0 < Q.eval z.re := by
          rw [Polynomial.eval_eq_sum_range]
          have hld_pos : 0 < Q.coeff Q.natDegree :=
            lt_of_le_of_ne (hnonneg Q.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hQ0))
          have hterm : 0 < Q.coeff Q.natDegree * z.re ^ Q.natDegree :=
            mul_pos hld_pos (pow_pos hpos _)
          have hle : Q.coeff Q.natDegree * z.re ^ Q.natDegree ≤
              ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * z.re ^ i :=
            Finset.single_le_sum (f := fun i => Q.coeff i * z.re ^ i)
              (fun i _ => mul_nonneg (hnonneg i) (pow_nonneg (le_of_lt hpos) i))
              (Finset.mem_range.2 (Nat.lt_succ_self _))
          linarith
        linarith
      exact ⟨him0, hre_le⟩
    set rs : List ℝ := QC.roots.toList.map (fun z => -z.re)
    refine ⟨Q.leadingCoeff, rs, hnonneg Q.natDegree, ?_, ?_⟩
    · intro r hr
      simp only [rs, List.mem_map, Multiset.mem_toList] at hr
      rcases hr with ⟨z, hz, rfl⟩
      linarith [(hroots_real z hz).2]
    · apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
      change QC = (Polynomial.C Q.leadingCoeff *
        (rs.map (fun r => Polynomial.X + Polynomial.C r)).prod).map (algebraMap ℝ ℂ)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod]
      have hlc : QC.leadingCoeff = algebraMap ℝ ℂ Q.leadingCoeff := by
        simp [QC, Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
      rw [← hlc]
      have hprod_eq : ((rs.map (fun r => Polynomial.X + Polynomial.C r)).map (Polynomial.map (algebraMap ℝ ℂ))).prod =
          (QC.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
        rw [List.map_map, ← Multiset.prod_coe]
        have hlist : (rs.map (Polynomial.map (algebraMap ℝ ℂ) ∘ fun r => Polynomial.X + Polynomial.C r)) =
            QC.roots.toList.map (fun z => Polynomial.X - Polynomial.C z) := by
          simp only [rs, List.map_map]
          refine List.map_congr_left (fun z hz => ?_)
          have hz' : z ∈ QC.roots := Multiset.mem_toList.1 hz
          have him0 : z.im = 0 := (hroots_real z hz').1
          have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
          simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
          change Polynomial.X + Polynomial.C ((-z.re : ℝ) : ℂ) = Polynomial.X - Polynomial.C z
          rw [Complex.ofReal_neg, map_neg, sub_eq_add_neg]
          congr 3; exact hz_eq.symm
        rw [hlist, ← Multiset.map_coe, Multiset.coe_toList]
      rw [hprod_eq]
      exact hsplits.eq_prod_roots

private lemma eulerianA_lincomb_hasNonposRoots (d : ℕ) (hd : 0 < d) (c : ℕ → ℝ)
    (hc : ∀ j, j < d → 0 ≤ c j) :
    HasNonposRoots (∑ j ∈ Finset.range d, Polynomial.C (c j) * eulerianA d j) := by
  set Q := ∑ j ∈ Finset.range d, Polynomial.C (c j) * eulerianA d j
  by_cases hQ0 : Q = 0
  · refine ⟨0, [], le_refl 0, by simp, by simp [hQ0]⟩
  · apply hasNonposRoots_of_no_uhp
    · intro k
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_nonneg
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_C_mul]
      exact mul_nonneg (hc j hj) (eulerianA_coeff_nonneg d j k)
    · apply no_uhp_roots_of_interlaces (eulerianA_zero_no_uhp d hd) hQ0
      apply interlaces_sum_right
      intro j hj
      rw [Finset.mem_range] at hj
      exact interlaces_smul_right (hc j hj) (eulerianA_interlaces d 0 j (Nat.zero_le j) hj)

private lemma telescoping_geom_sum (r j m : ℕ) (hj : j ≤ r + 1) :
    (∑ l ∈ Finset.range j, (if m = 0 then (0 : ℝ) else ((m - 1 : ℕ) : ℝ) ^ l * (m : ℝ) ^ (r - l))) +
    (∑ l ∈ Finset.Ico j (r + 1), (m : ℝ) ^ l * ((m + 1 : ℕ) : ℝ) ^ (r - l)) =
    (m : ℝ) ^ j * ((m + 1 : ℕ) : ℝ) ^ (r + 1 - j) -
    (if m = 0 then (0 : ℝ) else ((m - 1 : ℕ) : ℝ) ^ j * (m : ℝ) ^ (r + 1 - j)) := by
  cases m with
  | zero =>
    simp only [↓reduceIte, Finset.sum_const_zero, zero_add, sub_zero, Nat.cast_zero,
      Nat.cast_one, one_pow, mul_one]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero]
      have : ∑ l ∈ Finset.Ico 0 (r + 1), (0 : ℝ) ^ l = ∑ l ∈ Finset.Ico 0 (r + 1), (if l = 0 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun l _ => by cases l <;> simp)
      rw [this, Finset.sum_ite_eq']
      simp
    · simp only [zero_pow hj0]
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_Ico] at hl
      have hl0 : l ≠ 0 := by omega
      simp [zero_pow hl0]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : ∑ l ∈ Finset.range j, (m : ℝ) ^ l * ((m + 1 : ℕ) : ℝ) ^ (r - l) =
        ((m + 1 : ℕ) : ℝ) ^ (r + 1) - (m : ℝ) ^ j * ((m + 1 : ℕ) : ℝ) ^ (r + 1 - j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hsub : r + 1 - j = (r - j) + 1 := by omega
        have hsub2 : r + 1 - (j + 1) = r - j := by omega
        rw [hsub, hsub2, pow_succ]
        push_cast; ring
    have h2 : ∑ l ∈ Finset.Ico j (r + 1), ((m + 1 : ℕ) : ℝ) ^ l * ((m + 2 : ℕ) : ℝ) ^ (r - l) =
        ((m + 1 : ℕ) : ℝ) ^ j * ((m + 2 : ℕ) : ℝ) ^ (r + 1 - j) - ((m + 1 : ℕ) : ℝ) ^ (r + 1) := by
      have hdesc : ∀ a, a ≤ r + 1 →
          ∑ l ∈ Finset.Ico a (r + 1), ((m + 1 : ℕ) : ℝ) ^ l * ((m + 2 : ℕ) : ℝ) ^ (r - l) =
          ((m + 1 : ℕ) : ℝ) ^ a * ((m + 2 : ℕ) : ℝ) ^ (r + 1 - a) - ((m + 1 : ℕ) : ℝ) ^ (r + 1) := by
        intro a ha
        obtain ⟨t, ht⟩ : ∃ t, r + 1 - a = t := ⟨r + 1 - a, rfl⟩
        induction t generalizing a with
        | zero =>
          have ha' : a = r + 1 := by omega
          subst ha'; simp
        | succ t iht =>
          have halt : a < r + 1 := by omega
          rw [Finset.sum_eq_sum_Ico_succ_bot halt, iht (a + 1) (by omega) (by omega)]
          have hsub : r + 1 - a = (r - a) + 1 := by omega
          have hsub2 : r + 1 - (a + 1) = r - a := by omega
          rw [hsub, hsub2, pow_succ]
          push_cast; ring
      exact hdesc j hj
    rw [h1, h2]; ring

private lemma eulerianA_coeff_eq_finDiff : ∀ r j k, j ≤ r →
    (eulerianA (r + 1) j).coeff k =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (((k - i : ℕ) : ℝ) ^ j * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r - j)) := by
  intro r
  induction r with
  | zero =>
    intro j k hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases k with
    | zero => simp [eulerianA]
    | succ k =>
      simp only [eulerianA, ↓reduceIte, Polynomial.coeff_one, Nat.succ_ne_zero, Nat.sub_zero,
        pow_zero, mul_one]
      rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range k, (-1 : ℝ) ^ (x + 1 + 1) * (Nat.choose 1 (x + 1 + 1) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have : Nat.choose 1 (x + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [this]
      rw [hrest]; simp
  | succ r ih =>
    intro j k hj
    have hj' : j < r + 2 := by omega
    simp only [eulerianA, hj', ↓reduceIte, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hfirst : (Polynomial.X * ∑ l ∈ Finset.range j, eulerianA (r + 1) l).coeff k =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (∑ l ∈ Finset.range j,
            if k - i = 0 then (0 : ℝ) else (((k - i) - 1 : ℕ) : ℝ) ^ l * ((k - i : ℕ) : ℝ) ^ (r - l)) := by
      cases k with
      | zero =>
        simp
      | succ k =>
        rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
        have hcongr : ∑ l ∈ Finset.range j, (eulerianA (r + 1) l).coeff k =
            ∑ l ∈ Finset.range j, ∑ i ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
                (((k - i : ℕ) : ℝ) ^ l * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r - l)) :=
          Finset.sum_congr rfl (fun l hl => ih l k (by rw [Finset.mem_range] at hl; omega))
        rw [hcongr, Finset.sum_comm]
        rw [Finset.sum_range_succ (n := k + 1)]
        simp only [Nat.sub_self, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hne : k + 1 - i ≠ 0 := by omega
        have hsub : k + 1 - i - 1 = k - i := by omega
        have hsub2 : k - i + 1 = k + 1 - i := by omega
        simp only [hne, ↓reduceIte, hsub, hsub2]
    have hsecond : ∑ l ∈ Finset.Ico j (r + 1), (eulerianA (r + 1) l).coeff k =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (∑ l ∈ Finset.Ico j (r + 1), ((k - i : ℕ) : ℝ) ^ l * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r - l)) := by
      have hcongr : ∑ l ∈ Finset.Ico j (r + 1), (eulerianA (r + 1) l).coeff k =
          ∑ l ∈ Finset.Ico j (r + 1), ∑ i ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
              (((k - i : ℕ) : ℝ) ^ l * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r - l)) :=
        Finset.sum_congr rfl (fun l hl => ih l k (by rw [Finset.mem_Ico] at hl; omega))
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    rw [hfirst, hsecond, ← Finset.sum_add_distrib]
    have hcomb : ∀ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (∑ l ∈ Finset.range j, if k - i = 0 then (0 : ℝ) else (((k - i) - 1 : ℕ) : ℝ) ^ l * ((k - i : ℕ) : ℝ) ^ (r - l)) +
        (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (∑ l ∈ Finset.Ico j (r + 1), ((k - i : ℕ) : ℝ) ^ l * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r - l)) =
        (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (((k - i : ℕ) : ℝ) ^ j * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r + 1 - j) -
            (if k - i = 0 then (0 : ℝ) else (((k - i) - 1 : ℕ) : ℝ) ^ j * ((k - i : ℕ) : ℝ) ^ (r + 1 - j))) := by
      intro i _
      rw [← mul_add, telescoping_geom_sum r j (k - i) hj]
    rw [Finset.sum_congr rfl hcomb]
    set g : ℕ → ℝ := fun m => (m : ℝ) ^ j * ((m + 1 : ℕ) : ℝ) ^ (r + 1 - j)
    have hsplit : ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (g (k - i) - if k - i = 0 then 0 else g (k - i - 1)) =
        (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * g (k - i)) -
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * g (k - (i + 1))) := by
      have h1 : ∀ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * (g (k - i) - if k - i = 0 then 0 else g (k - i - 1)) =
          (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * g (k - i) -
          (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * (if k - i = 0 then 0 else g (k - i - 1)) := by
        intro i _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_range_succ (n := k)]
      simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have hne : k - i ≠ 0 := by omega
      have hsub : k - i - 1 = k - (i + 1) := by omega
      simp [hne, hsub]
    have hlhs : ∑ x ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ x * (Nat.choose (r + 1) x : ℝ) *
          (((k - x : ℕ) : ℝ) ^ j * (((k - x : ℕ) + 1 : ℕ) : ℝ) ^ (r + 1 - j) -
            if k - x = 0 then (0 : ℝ) else (((k - x) - 1 : ℕ) : ℝ) ^ j * ((k - x : ℕ) : ℝ) ^ (r + 1 - j)) =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
          (g (k - i) - if k - i = 0 then 0 else g (k - i - 1)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : k - i = 0
      · simp [g, hi]
      · have hsub : k - i - 1 + 1 = k - i := by omega
        simp only [g, hi, ↓reduceIte, hsub]
    rw [hlhs, hsplit]
    rw [Finset.sum_range_succ' (f := fun i => (-1 : ℝ) ^ i * (Nat.choose (r + 2) i : ℝ) * g (k - i))]
    rw [Finset.sum_range_succ' (f := fun i => (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * g (k - i))]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpas : (Nat.choose (r + 2) (i + 1) : ℝ) =
        (Nat.choose (r + 1) i : ℝ) + (Nat.choose (r + 1) (i + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (r + 1) i
    rw [hpas, pow_succ]
    ring

private def edgeVecR {n : ℕ} (u v : Fin n) (t : ℝ) (w : Fin n) : ℝ :=
  (if w = v then t else 0) - (if w = u then t else 0)

private def edgeVecZ {n : ℕ} (u v : Fin n) (t : ℤ) (w : Fin n) : ℤ :=
  (if w = v then t else 0) - (if w = u then t else 0)

private def zonoReal {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ) (x : Fin n → ℝ) : Prop :=
  ∃ t : Fin E.length → ℝ,
    (∀ i : Fin E.length, 0 ≤ t i ∧ t i ≤ (m : ℝ) * ((E.get i).2.2 : ℝ)) ∧
    ∀ w : Fin n, x w = ∑ i : Fin E.length, edgeVecR (E.get i).1 (E.get i).2.1 (t i) w

private def zonoInt {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ) (x : Fin n → ℤ) : Prop :=
  ∃ t : Fin E.length → ℤ,
    (∀ i : Fin E.length, 0 ≤ t i ∧ t i ≤ (m : ℤ) * ((E.get i).2.2 : ℤ)) ∧
    ∀ w : Fin n, x w = ∑ i : Fin E.length, edgeVecZ (E.get i).1 (E.get i).2.1 (t i) w

private lemma zonoReal_convex {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ)
    {x y : Fin n → ℝ} (hx : zonoReal E m x) (hy : zonoReal E m y)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    zonoReal E m (fun w => (1 - α) * x w + α * y w) := by
  rcases hx with ⟨tx, htx, hxs⟩
  rcases hy with ⟨ty, hty, hys⟩
  refine ⟨fun i => (1 - α) * tx i + α * ty i, fun i => ?_, fun w => ?_⟩
  · dsimp only
    constructor <;> nlinarith [(htx i).1, (htx i).2, (hty i).1, (hty i).2]
  · dsimp only
    rw [hxs w, hys w, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [edgeVecR]
    split_ifs <;> ring

private lemma zonoInt_finite {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ) :
    Set.Finite {x : Fin n → ℤ | zonoInt E m x} := by
  let box : Set (Fin E.length → ℤ) :=
    Set.pi Set.univ (fun i => Set.Icc (0 : ℤ) ((m : ℤ) * ((E.get i).2.2 : ℤ)))
  have hbox : box.Finite := Set.Finite.pi (fun i => Set.finite_Icc _ _)
  let f : (Fin E.length → ℤ) → (Fin n → ℤ) := fun t w =>
    ∑ i : Fin E.length, edgeVecZ (E.get i).1 (E.get i).2.1 (t i) w
  refine (hbox.image f).subset ?_
  intro x hx
  rcases hx with ⟨t, ht, hxt⟩
  refine ⟨t, fun i _ => ht i, ?_⟩
  ext w; exact (hxt w).symm

private lemma zonoInt_to_zonoReal {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ)
    {x : Fin n → ℤ} (hx : zonoInt E m x) :
    zonoReal E m (fun w => (x w : ℝ)) := by
  rcases hx with ⟨t, ht, hxt⟩
  refine ⟨fun i => (t i : ℝ), fun i => ?_, fun w => ?_⟩
  · dsimp only
    exact ⟨by exact_mod_cast (ht i).1, by exact_mod_cast (ht i).2⟩
  · dsimp only
    rw [hxt w]; push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [edgeVecR, edgeVecZ]; split_ifs <;> simp

private lemma find_simple_cycle {n k : ℕ} (u v : Fin k → Fin n) (F : Finset (Fin k))
    (hFne : F.Nonempty)
    (hnoloop : ∀ i ∈ F, u i ≠ v i)
    (hdeg : ∀ w : Fin n, ∀ i ∈ F, (u i = w ∨ v i = w) → ∃ j ∈ F, j ≠ i ∧ (u j = w ∨ v j = w)) :
    ∃ (len : ℕ) (vs : ℕ → Fin n) (es : ℕ → Fin k),
      2 ≤ len ∧
      vs len = vs 0 ∧
      (∀ a < len, es a ∈ F) ∧
      (∀ a < len, ∀ b < len, a ≠ b → es a ≠ es b) ∧
      (∀ a < len, (u (es a) = vs a ∧ v (es a) = vs (a + 1)) ∨
                  (v (es a) = vs a ∧ u (es a) = vs (a + 1))) := by
  classical
  let other : Fin k → Fin n → Fin n := fun e w => if u e = w then v e else u e
  have hother : ∀ e ∈ F, ∀ w, (u e = w ∨ v e = w) →
      (u e = w ∧ v e = other e w) ∨ (v e = w ∧ u e = other e w) := by
    intro e _ w hw
    simp only [other]
    split_ifs with h
    · left; exact ⟨h, rfl⟩
    · right; exact ⟨hw.resolve_left h, rfl⟩
  let hnext : ∀ w : Fin n, ∀ e ∈ F, (u e = w ∨ v e = w) →
      {e' : Fin k // e' ∈ F ∧ e' ≠ e ∧ (u e' = w ∨ v e' = w)} := fun w e he hw =>
    Classical.choice (by rcases hdeg w e he hw with ⟨e', h1, h2, h3⟩; exact ⟨⟨e', h1, h2, h3⟩⟩)
  obtain ⟨e0, he0⟩ := hFne
  let step : ℕ → {p : Fin n × Fin k // p.2 ∈ F ∧ (u p.2 = p.1 ∨ v p.2 = p.1)} :=
    Nat.rec ⟨(v e0, e0), he0, Or.inr rfl⟩ (fun _ prev =>
      let w := prev.val.1
      let e := prev.val.2
      let nxt := hnext w e prev.property.1 prev.property.2
      let w' := other nxt.val w
      have hw' : u nxt.val = w' ∨ v nxt.val = w' := by
        rcases hother nxt.val nxt.property.1 w nxt.property.2.2 with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr h
        · exact Or.inl h
      ⟨(w', nxt.val), nxt.property.1, hw'⟩)
  let V : ℕ → Fin n := fun m => if m = 0 then u e0 else (step (m - 1)).val.1
  let E_seq : ℕ → Fin k := fun m => (step m).val.2
  have hE_mem : ∀ m, E_seq m ∈ F := fun m => (step m).property.1
  have hE_adj : ∀ m, (u (E_seq m) = V m ∧ v (E_seq m) = V (m + 1)) ∨
      (v (E_seq m) = V m ∧ u (E_seq m) = V (m + 1)) := by
    intro m
    cases m with
    | zero =>
      left; exact ⟨rfl, rfl⟩
    | succ m =>
      let nxt := hnext (step m).val.1 (step m).val.2 (step m).property.1 (step m).property.2
      exact hother nxt.val nxt.property.1 (step m).val.1 nxt.property.2.2
  have hE_ne_succ : ∀ m, E_seq (m + 1) ≠ E_seq m := by
    intro m
    exact (hnext (step m).val.1 (step m).val.2 (step m).property.1 (step m).property.2).property.2.1
  have hV_ne_succ : ∀ m, V m ≠ V (m + 1) := by
    intro m hEq
    rcases hE_adj m with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnoloop (E_seq m) (hE_mem m) (by rw [h1, h2, hEq])
    · exact hnoloop (E_seq m) (hE_mem m) (by rw [h1, h2, hEq])
  have hex_rep : ∃ b, ∃ a < b, V a = V b := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (n + 1) => V i.val) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.val, i.val, hlt, hij⟩
    · exact ⟨i.val, j.val, hgt, hij.symm⟩
  let b := Nat.find hex_rep
  have hb_spec : ∃ a < b, V a = V b := Nat.find_spec hex_rep
  have hb_min : ∀ b' < b, ∀ a' < b', V a' ≠ V b' := by
    intro b' hb' a' ha' hEq
    exact Nat.find_min hex_rep hb' ⟨a', ha', hEq⟩
  rcases hb_spec with ⟨a, hab, hVab⟩
  have hlen2 : 2 ≤ b - a := by
    by_contra hlt
    have h1 : b = a + 1 := by omega
    rw [h1] at hVab
    exact hV_ne_succ a hVab
  refine ⟨b - a, fun i => V (a + i), fun i => E_seq (a + i), hlen2, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have : a + (b - a) = b := by omega
    rw [this, add_zero]; exact hVab.symm
  · intro i _; exact hE_mem (a + i)
  · intro i hi j hj hij hEq
    dsimp only at hEq
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm hEq.symm (by omega)
    have hsub1 : a + j < b := by omega
    by_cases hsucc : j = i + 1
    · subst hsucc
      have h1 : a + (i + 1) = (a + i) + 1 := by omega
      rw [h1] at hEq
      exact hE_ne_succ (a + i) hEq.symm
    · have hpair : ({V (a + i), V (a + i + 1)} : Finset (Fin n)) = {V (a + j), V (a + j + 1)} := by
        rcases hE_adj (a + i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hE_adj (a + j) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [hEq] at h1 h2 <;>
        simp only [← h1, ← h2, ← h3, ← h4] <;>
        first | rfl | exact Finset.pair_comm _ _
      have hmem : V (a + j) ∈ ({V (a + i), V (a + i + 1)} : Finset (Fin n)) := by
        rw [hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hb_min (a + j) hsub1 (a + i) (by omega) h1.symm
      · exact hb_min (a + j) hsub1 (a + i + 1) (by omega) h2.symm
  · intro i _
    dsimp only
    have : a + (i + 1) = (a + i) + 1 := by omega
    rw [this]; exact hE_adj (a + i)

private lemma zonoReal_to_zonoInt {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ)
    {x : Fin n → ℤ} (hx : zonoReal E m (fun w => (x w : ℝ))) :
    zonoInt E m x := by
  classical
  rcases hx with ⟨t, ht, hxt⟩
  let fracSet : (Fin E.length → ℝ) → Finset (Fin E.length) :=
    fun s => Finset.univ.filter (fun i => ¬ ∃ k : ℤ, (k : ℝ) = s i)
  suffices hmain : ∀ c : ℕ, ∀ s : Fin E.length → ℝ,
      (fracSet s).card = c →
      (∀ i : Fin E.length, 0 ≤ s i ∧ s i ≤ (m : ℝ) * ((E.get i).2.2 : ℝ)) →
      (∀ w : Fin n, (x w : ℝ) = ∑ i : Fin E.length, edgeVecR (E.get i).1 (E.get i).2.1 (s i) w) →
      zonoInt E m x by
    exact hmain (fracSet t).card t rfl ht hxt
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro s hcard hs hxs
    by_cases hc0 : c = 0
    · rw [hc0, Finset.card_eq_zero] at hcard
      have hall : ∀ i : Fin E.length, ∃ k : ℤ, (k : ℝ) = s i := by
        intro i
        by_contra hni
        have : i ∈ fracSet s := Finset.mem_filter.2 ⟨Finset.mem_univ i, hni⟩
        rw [hcard] at this
        exact Finset.notMem_empty i this
      choose k hk using hall
      refine ⟨k, fun i => ?_, fun w => ?_⟩
      · constructor
        · have : ((0 : ℤ) : ℝ) ≤ (k i : ℝ) := by rw [hk i]; simp [(hs i).1]
          exact_mod_cast this
        · have : (k i : ℝ) ≤ (((m : ℤ) * ((E.get i).2.2 : ℤ)) : ℝ) := by
            rw [hk i]; push_cast; exact (hs i).2
          exact_mod_cast this
      · have hw : (x w : ℝ) = ((∑ i : Fin E.length, edgeVecZ (E.get i).1 (E.get i).2.1 (k i) w : ℤ) : ℝ) := by
          rw [hxs w]; push_cast
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [edgeVecR, edgeVecZ, ← hk i]; split_ifs <;> simp
        exact_mod_cast hw
    · have hFne : (fracSet s).Nonempty := Finset.card_pos.1 (by omega)
      by_cases hloop : ∃ i ∈ fracSet s, (E.get i).1 = (E.get i).2.1
      · rcases hloop with ⟨i0, hi0, hlu⟩
        let s' : Fin E.length → ℝ := Function.update s i0 0
        have hsub : fracSet s' ⊆ (fracSet s).erase i0 := by
          intro i hi
          rw [Finset.mem_erase]
          rw [Finset.mem_filter] at hi
          have hne : i ≠ i0 := by
            intro heq; subst heq
            exact hi.2 ⟨0, by simp [s']⟩
          refine ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
          simpa [s', Function.update_of_ne hne] using hi.2
        have hlt : (fracSet s').card < c := by
          calc (fracSet s').card ≤ ((fracSet s).erase i0).card := Finset.card_le_card hsub
            _ = (fracSet s).card - 1 := Finset.card_erase_of_mem hi0
            _ < c := by omega
        apply ih (fracSet s').card hlt s' rfl
        · intro i
          by_cases hi : i = i0
          · subst hi; simp [s']; positivity
          · simpa [s', Function.update_of_ne hi] using hs i
        · intro w
          rw [hxs w]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i = i0
          · subst hi
            have h0 : s' i = 0 := by simp [s']
            rw [h0]; simp only [edgeVecR, hlu, sub_self]
          · simp [s', Function.update_of_ne hi]
      · push Not at hloop
        have hdeg : ∀ w : Fin n, ∀ i ∈ fracSet s,
            ((E.get i).1 = w ∨ (E.get i).2.1 = w) →
            ∃ j ∈ fracSet s, j ≠ i ∧ ((E.get j).1 = w ∨ (E.get j).2.1 = w) := by
          intro w i hi hinc
          by_contra hno
          push Not at hno
          have hrest_int : ∀ j ∈ Finset.univ.erase i, ∃ k : ℤ,
              (k : ℝ) = edgeVecR (E.get j).1 (E.get j).2.1 (s j) w := by
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.1 hj).1
            by_cases hjF : j ∈ fracSet s
            · have hnot := hno j hjF hji
              refine ⟨0, ?_⟩
              simp only [edgeVecR, if_neg (Ne.symm hnot.1), if_neg (Ne.symm hnot.2), sub_self, Int.cast_zero]
            · rw [Finset.mem_filter] at hjF
              push Not at hjF
              rcases hjF (Finset.mem_univ j) with ⟨k, hk⟩
              refine ⟨edgeVecZ (E.get j).1 (E.get j).2.1 k w, ?_⟩
              simp only [edgeVecR, edgeVecZ, ← hk]; split_ifs <;> simp
          have hsum_int : ∃ K : ℤ, (K : ℝ) =
              ∑ j ∈ Finset.univ.erase i, edgeVecR (E.get j).1 (E.get j).2.1 (s j) w := by
            choose f hf using fun j : {j // j ∈ Finset.univ.erase i} => hrest_int j.1 j.2
            refine ⟨∑ j ∈ (Finset.univ.erase i).attach, f j, ?_⟩
            push_cast
            rw [← Finset.sum_attach (Finset.univ.erase i)]
            exact Finset.sum_congr rfl (fun j _ => hf j)
          rcases hsum_int with ⟨K, hK⟩
          have hw := hxs w
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hK] at hw
          have hne_uv : (E.get i).1 ≠ (E.get i).2.1 := hloop i hi
          have hsi_int : ∃ k : ℤ, (k : ℝ) = s i := by
            rcases hinc with h1 | h2
            · have hne2 : w ≠ (E.get i).2.1 := by rw [← h1]; exact hne_uv
              have he : edgeVecR (E.get i).1 (E.get i).2.1 (s i) w = -s i := by
                simp only [edgeVecR, if_neg hne2, if_pos h1.symm, zero_sub]
              rw [he] at hw
              refine ⟨K - x w, ?_⟩
              push_cast; linarith
            · have hne1 : w ≠ (E.get i).1 := by rw [← h2]; exact hne_uv.symm
              have he : edgeVecR (E.get i).1 (E.get i).2.1 (s i) w = s i := by
                simp only [edgeVecR, if_pos h2.symm, if_neg hne1, sub_zero]
              rw [he] at hw
              refine ⟨x w - K, ?_⟩
              push_cast; linarith
          exact (Finset.mem_filter.1 hi).2 hsi_int
        obtain ⟨len, vs, es, hlen2, hvs_cyc, hes_mem, hes_inj, hes_adj⟩ :=
          find_simple_cycle (fun i => (E.get i).1) (fun i => (E.get i).2.1) (fracSet s) hFne hloop hdeg
        let cycSet : Finset (Fin E.length) := (Finset.range len).image es
        have hcyc_ne : cycSet.Nonempty := ⟨es 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
        have hcyc_sub : cycSet ⊆ fracSet s := by
          intro i hi
          rcases Finset.mem_image.1 hi with ⟨a, ha, rfl⟩
          exact hes_mem a (Finset.mem_range.1 ha)
        let dir : Fin E.length → ℝ := fun i =>
          if h : ∃ a < len, es a = i then
            let a := Classical.choose h
            if (E.get i).1 = vs a then 1 else -1
          else 0
        have hdir_val : ∀ a < len,
            dir (es a) = if (E.get (es a)).1 = vs a then 1 else -1 := by
          intro a ha
          have hex : ∃ a' < len, es a' = es a := ⟨a, ha, rfl⟩
          simp only [dir, hex, ↓reduceDIte]
          have hch := Classical.choose_spec hex
          have heq : Classical.choose hex = a := by
            by_contra hne
            exact hes_inj _ hch.1 a ha hne hch.2
          rw [heq]
        have hdir_zero : ∀ i ∉ cycSet, dir i = 0 := by
          intro i hi
          have hnex : ¬ ∃ a < len, es a = i := by
            rintro ⟨a, ha, rfl⟩
            exact hi (Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, rfl⟩)
          simp [dir, hnex]
        let stepSz : Fin E.length → ℝ := fun i =>
          if dir i = 1 then ((⌈s i⌉ : ℤ) : ℝ) - s i else s i - ((⌊s i⌋ : ℤ) : ℝ)
        have hstep_pos : ∀ i ∈ cycSet, 0 < stepSz i := by
          intro i hi
          have hni : ¬ ∃ k : ℤ, (k : ℝ) = s i := (Finset.mem_filter.1 (hcyc_sub hi)).2
          have hlt1 : ((⌊s i⌋ : ℤ) : ℝ) < s i :=
            lt_of_le_of_ne (Int.floor_le (s i)) (fun h => hni ⟨⌊s i⌋, h⟩)
          have hlt2 : s i < ((⌈s i⌉ : ℤ) : ℝ) :=
            lt_of_le_of_ne (Int.le_ceil (s i)) (fun h => hni ⟨⌈s i⌉, h.symm⟩)
          simp only [stepSz]
          split_ifs <;> linarith
        let ε : ℝ := cycSet.inf' hcyc_ne stepSz
        obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ := Finset.exists_mem_eq_inf' hcyc_ne stepSz
        have hε_eq : ε = stepSz iStar := hiStar_eq
        have hε_pos : 0 < ε := by rw [hε_eq]; exact hstep_pos iStar hiStar_mem
        have hε_le : ∀ i ∈ cycSet, ε ≤ stepSz i := fun i hi => Finset.inf'_le stepSz hi
        let s' : Fin E.length → ℝ := fun i => s i + ε * dir i
        have hiStar_int : ∃ k : ℤ, (k : ℝ) = s' iStar := by
          rcases Finset.mem_image.1 hiStar_mem with ⟨a, ha, hiStar_def⟩
          have hd := hdir_val a (Finset.mem_range.1 ha)
          rw [hiStar_def] at hd
          have h1 : s' iStar = s iStar + stepSz iStar * dir iStar := by
            simp only [s', hε_eq]
          rw [h1]
          by_cases hdir1 : dir iStar = 1
          · refine ⟨⌈s iStar⌉, ?_⟩
            simp only [stepSz, hdir1, ↓reduceIte]; ring
          · have hdir_neg : dir iStar = -1 := by
              rw [hd] at hdir1 ⊢
              split_ifs at hdir1 ⊢
              · exact absurd rfl hdir1
              · rfl
            refine ⟨⌊s iStar⌋, ?_⟩
            have hstep : stepSz iStar = s iStar - ((⌊s iStar⌋ : ℤ) : ℝ) := by simp [stepSz, hdir1]
            rw [hstep, hdir_neg]; ring
        have hsub : fracSet s' ⊆ (fracSet s).erase iStar := by
          intro i hi
          rw [Finset.mem_erase]
          rw [Finset.mem_filter] at hi
          have hne : i ≠ iStar := by
            intro heq; subst heq; exact hi.2 hiStar_int
          refine ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
          intro hsi
          by_cases hic : i ∈ cycSet
          · exact (Finset.mem_filter.1 (hcyc_sub hic)).2 hsi
          · apply hi.2
            simpa [s', hdir_zero i hic] using hsi
        have hlt : (fracSet s').card < c := by
          calc (fracSet s').card ≤ ((fracSet s).erase iStar).card := Finset.card_le_card hsub
            _ = (fracSet s).card - 1 := Finset.card_erase_of_mem (hcyc_sub hiStar_mem)
            _ < c := by omega
        apply ih (fracSet s').card hlt s' rfl
        · intro i
          by_cases hic : i ∈ cycSet
          · rcases Finset.mem_image.1 hic with ⟨a, ha, hi_def⟩
            have hd := hdir_val a (Finset.mem_range.1 ha)
            rw [hi_def] at hd
            have hle := hε_le i hic
            have hfl0 : (0 : ℝ) ≤ ((⌊s i⌋ : ℤ) : ℝ) := by
              have : (0 : ℤ) ≤ ⌊s i⌋ := Int.floor_nonneg.2 (hs i).1
              exact_mod_cast this
            have hclm : ((⌈s i⌉ : ℤ) : ℝ) ≤ (m : ℝ) * ((E.get i).2.2 : ℝ) := by
              have hcast : ((m : ℝ) * ((E.get i).2.2 : ℝ)) = (((m : ℤ) * ((E.get i).2.2 : ℤ)) : ℝ) := by
                push_cast; ring
              have : ⌈s i⌉ ≤ (m : ℤ) * ((E.get i).2.2 : ℤ) :=
                Int.ceil_le.2 (by push_cast; exact (hs i).2)
              rw [hcast]; exact_mod_cast this
            by_cases hdir1 : dir i = 1
            · have hstep : stepSz i = ((⌈s i⌉ : ℤ) : ℝ) - s i := by simp [stepSz, hdir1]
              rw [hstep] at hle
              simp only [s', hdir1, mul_one]
              constructor <;> linarith [(hs i).1]
            · have hdir_neg : dir i = -1 := by
                rw [hd] at hdir1 ⊢
                split_ifs at hdir1 ⊢
                · exact absurd rfl hdir1
                · rfl
              have hstep : stepSz i = s i - ((⌊s i⌋ : ℤ) : ℝ) := by simp [stepSz, hdir1]
              rw [hstep] at hle
              simp only [s', hdir_neg, mul_neg, mul_one]
              constructor <;> linarith [(hs i).2]
          · simpa [s', hdir_zero i hic] using hs i
        · intro w
          rw [hxs w]
          have hdiff : ∑ i : Fin E.length, edgeVecR (E.get i).1 (E.get i).2.1 (s' i) w -
              ∑ i : Fin E.length, edgeVecR (E.get i).1 (E.get i).2.1 (s i) w =
              ε * ∑ i ∈ cycSet, edgeVecR (E.get i).1 (E.get i).2.1 (dir i) w := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            have hterm : ∀ i : Fin E.length,
                edgeVecR (E.get i).1 (E.get i).2.1 (s' i) w - edgeVecR (E.get i).1 (E.get i).2.1 (s i) w =
                ε * edgeVecR (E.get i).1 (E.get i).2.1 (dir i) w := by
              intro i; simp only [s', edgeVecR]; split_ifs <;> ring
            rw [Finset.sum_congr rfl (fun i _ => hterm i)]
            symm
            exact Finset.sum_subset (Finset.subset_univ cycSet) (fun i _ hi => by
              simp only [edgeVecR, hdir_zero i hi, ite_self, sub_self, mul_zero])
          have htele : ∑ i ∈ cycSet, edgeVecR (E.get i).1 (E.get i).2.1 (dir i) w = 0 := by
            rw [Finset.sum_image (fun a ha b hb hEq => by
              by_contra hne
              exact hes_inj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) hne hEq)]
            have hterm : ∀ a ∈ Finset.range len,
                edgeVecR (E.get (es a)).1 (E.get (es a)).2.1 (dir (es a)) w =
                (if w = vs (a + 1) then (1 : ℝ) else 0) - (if w = vs a then 1 else 0) := by
              intro a ha
              have ha' := Finset.mem_range.1 ha
              rw [hdir_val a ha']
              rcases hes_adj a ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; simp [edgeVecR]
              · have hne : (E.get (es a)).1 ≠ vs a := by
                  rw [← h1]; exact hloop (es a) (hes_mem a ha')
                rw [if_neg hne, h1, h2]
                simp only [edgeVecR]; split_ifs <;> ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun a => if w = vs a then (1 : ℝ) else 0), hvs_cyc, sub_self]
          rw [htele, mul_zero] at hdiff
          linarith

private noncomputable def zonoCard {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ) : ℕ :=
  Nat.card {x : Fin n → ℤ | zonoInt E m x}

private def contractEdge {n : ℕ} (u v : Fin n) (e : Fin n × Fin n × ℕ) : Fin n × Fin n × ℕ :=
  (if e.1 = v then u else e.1, if e.2.1 = v then u else e.2.1, e.2.2)

private def contractList {n : ℕ} (u v : Fin n) (E : List (Fin n × Fin n × ℕ)) :
    List (Fin n × Fin n × ℕ) :=
  E.map (contractEdge u v)

private def piMap {n : ℕ} (u v : Fin n) (x : Fin n → ℤ) (w : Fin n) : ℤ :=
  if w = u then x u + x v else if w = v then 0 else x w

private lemma piMap_add {n : ℕ} (u v : Fin n) (x y : Fin n → ℤ) (w : Fin n) :
    piMap u v (fun a => x a + y a) w = piMap u v x w + piMap u v y w := by
  simp only [piMap]; split_ifs <;> ring

private lemma piMap_sum {n : ℕ} {ι : Type*} (u v : Fin n) (s : Finset ι)
    (f : ι → Fin n → ℤ) (w : Fin n) :
    piMap u v (fun a => ∑ i ∈ s, f i a) w = ∑ i ∈ s, piMap u v (f i) w := by
  simp only [piMap]
  split_ifs
  · rw [Finset.sum_add_distrib]
  · simp
  · rfl

private lemma piMap_edgeVecZ {n : ℕ} {u v : Fin n} (huv : u ≠ v) (a b : Fin n) (t : ℤ) (w : Fin n) :
    piMap u v (edgeVecZ a b t) w =
      edgeVecZ (if a = v then u else a) (if b = v then u else b) t w := by
  have h1 : ∀ c : Fin n,
      (if w = u then (if u = c then t else 0) + (if v = c then t else 0)
       else if w = v then 0 else if w = c then t else 0) =
      (if w = (if c = v then u else c) then t else 0) := by
    intro c
    by_cases hc : c = v
    · rw [if_pos hc, hc]
      by_cases hwu : w = u
      · rw [if_pos hwu, hwu, if_pos rfl, if_neg huv, if_pos rfl, zero_add]
      · rw [if_neg hwu, if_neg hwu]
        by_cases hwv : w = v <;> simp [hwv]
    · rw [if_neg hc]
      by_cases hwu : w = u
      · rw [if_pos hwu, hwu, if_neg (Ne.symm hc), add_zero]
      · rw [if_neg hwu]
        by_cases hwv : w = v
        · rw [if_pos hwv, hwv, if_neg (Ne.symm hc)]
        · rw [if_neg hwv]
  have hb := h1 b
  have ha := h1 a
  simp only [piMap, edgeVecZ]
  by_cases hwu : w = u
  · subst hwu; simp only [↓reduceIte] at ha hb ⊢; linarith
  · by_cases hwv : w = v
    · subst hwv; simp only [hwu, ↓reduceIte] at ha hb ⊢; linarith
    · simp only [hwu, hwv, ↓reduceIte] at ha hb ⊢; linarith

private lemma piMap_edgeVecZ_self {n : ℕ} {u v : Fin n} (huv : u ≠ v) (k : ℤ) (w : Fin n) :
    piMap u v (edgeVecZ u v k) w = 0 := by
  rw [piMap_edgeVecZ huv u v k w]
  simp [huv, edgeVecZ]

private lemma piMap_eq_iff {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x y : Fin n → ℤ) :
    piMap u v x = piMap u v y ↔ ∃ k : ℤ, ∀ w, y w = x w + edgeVecZ u v k w := by
  constructor
  · intro h
    refine ⟨y v - x v, fun w => ?_⟩
    have hw := congr_fun h w
    by_cases hwu : w = u
    · subst hwu
      simp only [piMap, ↓reduceIte, edgeVecZ, huv] at hw ⊢
      linarith
    · by_cases hwv : w = v
      · subst hwv
        simp only [edgeVecZ, ↓reduceIte, huv.symm]
        ring
      · simp only [piMap, hwu, hwv, ↓reduceIte, edgeVecZ] at hw ⊢
        linarith
  · rintro ⟨k, hk⟩
    ext w
    have h1 : y = fun a => x a + edgeVecZ u v k a := funext hk
    rw [h1, piMap_add, piMap_edgeVecZ_self huv k w, add_zero]

private lemma zonoInt_contract_iff {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (E : List (Fin n × Fin n × ℕ)) (m : ℕ) (z : Fin n → ℤ) :
    zonoInt (contractList u v E) m z ↔ ∃ x, zonoInt E m x ∧ piMap u v x = z := by
  have hlen : (contractList u v E).length = E.length := List.length_map _
  constructor
  · rintro ⟨t, ht, hzt⟩
    let t' : Fin E.length → ℤ := fun i => t (Fin.cast hlen.symm i)
    refine ⟨fun w => ∑ i : Fin E.length, edgeVecZ (E.get i).1 (E.get i).2.1 (t' i) w,
      ⟨t', fun i => ?_, fun _ => rfl⟩, ?_⟩
    · have hi := ht (Fin.cast hlen.symm i)
      have hget : ((contractList u v E).get (Fin.cast hlen.symm i)).2.2 = (E.get i).2.2 := by
        simp [contractList, contractEdge]; rfl
      rw [hget] at hi
      exact hi
    · ext w
      rw [piMap_sum, hzt w]
      refine Finset.sum_equiv (finCongr hlen.symm) (by simp) (fun i _ => ?_)
      simp only [finCongr_apply, t']
      rw [piMap_edgeVecZ huv]
      simp [contractList, contractEdge]; rfl
  · rintro ⟨x, ⟨t, ht, hxt⟩, rfl⟩
    let t' : Fin (contractList u v E).length → ℤ := fun i => t (Fin.cast hlen i)
    refine ⟨t', fun i => ?_, fun w => ?_⟩
    · have hi := ht (Fin.cast hlen i)
      have hget : ((contractList u v E).get i).2.2 = (E.get (Fin.cast hlen i)).2.2 := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [contractList, List.getElem_map, Fin.val_cast, contractEdge]
        rfl
      rw [hget]
      exact hi
    · have hx : x = fun a => ∑ i : Fin E.length, edgeVecZ (E.get i).1 (E.get i).2.1 (t i) a :=
        funext hxt
      rw [hx, piMap_sum]
      refine Finset.sum_equiv (finCongr hlen.symm) (by simp) (fun i _ => ?_)
      simp only [finCongr_apply, t']
      have hcast : Fin.cast hlen (Fin.cast hlen.symm i) = i := Fin.ext rfl
      rw [hcast, piMap_edgeVecZ huv]
      simp [contractList, contractEdge]; rfl

private lemma zonoInt_cons_iff {n : ℕ} (u v : Fin n) (c : ℕ)
    (E : List (Fin n × Fin n × ℕ)) (m : ℕ) (y : Fin n → ℤ) :
    zonoInt ((u, v, c) :: E) m y ↔
      ∃ x, zonoInt E m x ∧ ∃ k : ℤ, 0 ≤ k ∧ k ≤ (m : ℤ) * (c : ℤ) ∧
        ∀ w, y w = x w + edgeVecZ u v k w := by
  constructor
  · rintro ⟨t, ht, hyt⟩
    let t' : Fin E.length → ℤ := fun i => t i.succ
    refine ⟨fun w => ∑ i : Fin E.length, edgeVecZ (E.get i).1 (E.get i).2.1 (t' i) w,
      ⟨t', fun i => ht i.succ, fun _ => rfl⟩,
      t 0, (ht 0).1, (ht 0).2, fun w => ?_⟩
    dsimp only
    rw [hyt w]
    change ∑ i : Fin (E.length + 1), edgeVecZ (((u, v, c) :: E).get i).1 (((u, v, c) :: E).get i).2.1 (t i) w = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, t']
    ring
  · rintro ⟨x, ⟨t, ht, hxt⟩, k, hk0, hkc, hyx⟩
    let t' : Fin ((u, v, c) :: E).length → ℤ := Fin.cons k t
    refine ⟨t', fun i => ?_, fun w => ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simpa [t'] using ⟨hk0, hkc⟩
      · intro j; simpa [t'] using ht j
    · rw [hyx w, hxt w]
      symm
      change ∑ i : Fin (E.length + 1), edgeVecZ (((u, v, c) :: E).get i).1 (((u, v, c) :: E).get i).2.1 (t' i) w = _
      rw [Fin.sum_univ_succ]
      simp only [t', Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      ring

private lemma zonoCard_cons_loop {n : ℕ} (u : Fin n) (c : ℕ)
    (E : List (Fin n × Fin n × ℕ)) (m : ℕ) :
    zonoCard ((u, u, c) :: E) m = zonoCard E m := by
  simp only [zonoCard]
  have hset : {x : Fin n → ℤ | zonoInt ((u, u, c) :: E) m x} = {x : Fin n → ℤ | zonoInt E m x} := by
    ext y
    simp only [Set.mem_setOf_eq, zonoInt_cons_iff]
    constructor
    · rintro ⟨x, hx, k, _, _, hyx⟩
      have hxy : y = x := by
        ext w; rw [hyx w]; simp [edgeVecZ]
      rwa [hxy]
    · intro hy
      refine ⟨y, hy, 0, le_refl 0, by positivity, fun w => by simp [edgeVecZ]⟩
  rw [hset]

private lemma zonoCard_cons_ne {n : ℕ} {u v : Fin n} (huv : u ≠ v) (c : ℕ)
    (E : List (Fin n × Fin n × ℕ)) (m : ℕ) :
    zonoCard ((u, v, c) :: E) m = zonoCard E m + (m * c) * zonoCard (contractList u v E) m := by
  classical
  set S1 : Set (Fin n → ℤ) := {x | zonoInt E m x}
  set S2 : Set (Fin n → ℤ) := {y | zonoInt ((u, v, c) :: E) m y}
  set Sc : Set (Fin n → ℤ) := {z | zonoInt (contractList u v E) m z}
  have hS1_fin : S1.Finite := zonoInt_finite E m
  have hS2_fin : S2.Finite := zonoInt_finite ((u, v, c) :: E) m
  have hSc_fin : Sc.Finite := zonoInt_finite (contractList u v E) m
  have hsub : S1 ⊆ S2 := by
    intro x hx
    rw [Set.mem_setOf_eq, zonoInt_cons_iff]
    exact ⟨x, hx, 0, le_refl 0, by positivity, fun w => by simp [edgeVecZ]⟩
  have hfiber_ne : ∀ z ∈ Sc, (hS1_fin.toFinset.filter (fun x => piMap u v x = z)).Nonempty := by
    intro z hz
    rcases (zonoInt_contract_iff huv E m z).1 hz with ⟨x, hx, hpx⟩
    exact ⟨x, Finset.mem_filter.2 ⟨hS1_fin.mem_toFinset.2 hx, hpx⟩⟩
  let xMax : (z : Sc) → (Fin n → ℤ) := fun z =>
    let F := hS1_fin.toFinset.filter (fun x => piMap u v x = z.1)
    let hne := hfiber_ne z.1 z.2
    Classical.choose (Finset.exists_max_image F (fun x => x v) hne)
  have hxMax_spec : ∀ z : Sc,
      zonoInt E m (xMax z) ∧ piMap u v (xMax z) = z.1 ∧
      ∀ x, zonoInt E m x → piMap u v x = z.1 → x v ≤ xMax z v := by
    intro z
    have hch := Classical.choose_spec (Finset.exists_max_image
      (hS1_fin.toFinset.filter (fun x => piMap u v x = z.1)) (fun x => x v) (hfiber_ne z.1 z.2))
    have hmem := Finset.mem_filter.1 hch.1
    refine ⟨hS1_fin.mem_toFinset.1 hmem.1, hmem.2, fun x hx hpx => ?_⟩
    exact hch.2 x (Finset.mem_filter.2 ⟨hS1_fin.mem_toFinset.2 hx, hpx⟩)
  let phi : Sc × Fin (m * c) → (Fin n → ℤ) := fun ⟨z, k⟩ w =>
    xMax z w + edgeVecZ u v ((k.1 : ℤ) + 1) w
  have hphi_mem : ∀ p : Sc × Fin (m * c), phi p ∈ S2 \ S1 := by
    rintro ⟨z, k⟩
    refine ⟨?_, ?_⟩
    · rw [Set.mem_setOf_eq, zonoInt_cons_iff]
      refine ⟨xMax z, (hxMax_spec z).1, (k.1 : ℤ) + 1, by omega, ?_, fun _ => rfl⟩
      have hk : k.1 + 1 ≤ m * c := k.2
      exact_mod_cast hk
    · intro hmem
      have hpi : piMap u v (phi ⟨z, k⟩) = z.1 := by
        have h1 : piMap u v (phi ⟨z, k⟩) = piMap u v (xMax z) :=
          ((piMap_eq_iff huv (xMax z) (phi ⟨z, k⟩)).2 ⟨(k.1 : ℤ) + 1, fun _ => rfl⟩).symm
        rw [h1, (hxMax_spec z).2.1]
      have hle := (hxMax_spec z).2.2 (phi ⟨z, k⟩) hmem hpi
      have hv : phi ⟨z, k⟩ v = xMax z v + ((k.1 : ℤ) + 1) := by
        simp [phi, edgeVecZ, huv.symm]
      omega
  have hphi_inj : Function.Injective phi := by
    rintro ⟨z1, k1⟩ ⟨z2, k2⟩ hEq
    have hpi1 : piMap u v (phi ⟨z1, k1⟩) = z1.1 := by
      have h1 := ((piMap_eq_iff huv (xMax z1) (phi ⟨z1, k1⟩)).2 ⟨(k1.1 : ℤ) + 1, fun _ => rfl⟩).symm
      rw [h1, (hxMax_spec z1).2.1]
    have hpi2 : piMap u v (phi ⟨z2, k2⟩) = z2.1 := by
      have h1 := ((piMap_eq_iff huv (xMax z2) (phi ⟨z2, k2⟩)).2 ⟨(k2.1 : ℤ) + 1, fun _ => rfl⟩).symm
      rw [h1, (hxMax_spec z2).2.1]
    have hz : z1 = z2 := Subtype.ext (by rw [← hpi1, hEq, hpi2])
    subst hz
    have hv := congr_fun hEq v
    simp only [phi, edgeVecZ, ↓reduceIte, huv.symm, sub_zero] at hv
    have hk : k1 = k2 := Fin.ext (by omega)
    rw [hk]
  have hphi_surj : ∀ y ∈ S2 \ S1, ∃ p : Sc × Fin (m * c), phi p = y := by
    intro y ⟨hy2, hy1⟩
    rcases (zonoInt_cons_iff u v c E m y).1 hy2 with ⟨x, hx, k, hk0, hkc, hyx⟩
    have hz_mem : piMap u v x ∈ Sc := (zonoInt_contract_iff huv E m _).2 ⟨x, hx, rfl⟩
    let z : Sc := ⟨piMap u v x, hz_mem⟩
    have hpi_y : piMap u v y = z.1 :=
      ((piMap_eq_iff huv x y).2 ⟨k, hyx⟩).symm
    have hxv_le : x v ≤ xMax z v := (hxMax_spec z).2.2 x hx rfl
    have hyv_gt : xMax z v < y v := by
      by_contra hle
      push Not at hle
      have hyv_eq : y v = x v + k := by
        rw [hyx v]; simp [edgeVecZ, huv.symm]
      have hxv_le_yv : x v ≤ y v := by omega
      have hconv : zonoReal E m (fun w => (y w : ℝ)) := by
        by_cases hxxm : x v = xMax z v
        · have hxy_eq : y = x := by
            have h1 := (piMap_eq_iff huv x y).1 (by rw [hpi_y])
            rcases h1 with ⟨j, hj⟩
            have hj0 : j = 0 := by
              have := hj v; simp [edgeVecZ, huv.symm] at this; omega
            ext w; rw [hj w, hj0]; simp [edgeVecZ]
          rw [hxy_eq]; exact zonoInt_to_zonoReal E m hx
        · have hden_pos : (0 : ℝ) < (xMax z v : ℝ) - (x v : ℝ) := by
            have : x v < xMax z v := lt_of_le_of_ne hxv_le hxxm
            exact_mod_cast (sub_pos.2 this)
          let α : ℝ := ((y v : ℝ) - (x v : ℝ)) / ((xMax z v : ℝ) - (x v : ℝ))
          have hα0 : 0 ≤ α := div_nonneg (by exact_mod_cast sub_nonneg.2 hxv_le_yv) (le_of_lt hden_pos)
          have hα1 : α ≤ 1 := (div_le_one hden_pos).2 (by exact_mod_cast sub_le_sub_right hle (x v))
          have hcomb := zonoReal_convex E m (zonoInt_to_zonoReal E m hx)
            (zonoInt_to_zonoReal E m (hxMax_spec z).1) hα0 hα1
          have hpi_xm : piMap u v x = piMap u v (xMax z) := (hxMax_spec z).2.1.symm
          rcases (piMap_eq_iff huv x (xMax z)).1 hpi_xm with ⟨d, hd⟩
          have hd_val : d = xMax z v - x v := by
            have := hd v; simp [edgeVecZ, huv.symm] at this; omega
          have heq_fn : (fun w => (y w : ℝ)) = fun w => (1 - α) * (x w : ℝ) + α * (xMax z w : ℝ) := by
            ext w
            have h1 := hyx w
            have h2 := hd w
            have hαd : α * (d : ℝ) = (k : ℝ) := by
              have hd_ne : ((xMax z v : ℝ) - (x v : ℝ)) ≠ 0 := ne_of_gt hden_pos
              have : (d : ℝ) = (xMax z v : ℝ) - (x v : ℝ) := by exact_mod_cast hd_val
              rw [this]
              simp only [α]
              rw [div_mul_cancel₀ _ hd_ne]
              exact_mod_cast (by omega : y v - x v = k)
            rw [h1, h2]
            simp only [edgeVecZ]
            by_cases hwu : w = u <;> by_cases hwv : w = v
            · exact absurd (hwu.symm.trans hwv) huv
            · simp only [hwu, hwv, huv, ↓reduceIte]; push_cast; linear_combination hαd
            · simp only [hwu, hwv, huv.symm, ↓reduceIte]; push_cast; linear_combination -hαd
            · simp only [hwu, hwv, ↓reduceIte]; push_cast; ring
          rw [heq_fn]; exact hcomb
      exact hy1 (zonoReal_to_zonoInt E m hconv)
    have hyv_eq : y v = x v + k := by
      rw [hyx v]; simp [edgeVecZ, huv.symm]
    have hd_lt : (y v - xMax z v - 1).toNat < m * c := by
      have : y v - xMax z v ≤ (m : ℤ) * (c : ℤ) := by omega
      omega
    let k' : Fin (m * c) := ⟨(y v - xMax z v - 1).toNat, hd_lt⟩
    refine ⟨(z, k'), ?_⟩
    have hpi_eq : piMap u v (xMax z) = piMap u v y := by rw [(hxMax_spec z).2.1, hpi_y]
    rcases (piMap_eq_iff huv (xMax z) y).1 hpi_eq with ⟨j, hj⟩
    have hj_val : j = (k'.1 : ℤ) + 1 := by
      have := hj v; simp [edgeVecZ, huv.symm] at this
      simp only [k']; omega
    ext w
    rw [hj w, hj_val]
  have hdiff_card : (hS2_fin.toFinset \ hS1_fin.toFinset).card =
      (m * c) * hSc_fin.toFinset.card := by
    haveI : Fintype Sc := hSc_fin.fintype
    have hbij : (hS2_fin.toFinset \ hS1_fin.toFinset).card = Fintype.card (Sc × Fin (m * c)) := by
      have hfin : (S2 \ S1).Finite := hS2_fin.subset Set.diff_subset
      have h1 : (hS2_fin.toFinset \ hS1_fin.toFinset).card = Nat.card (S2 \ S1 : Set (Fin n → ℤ)) := by
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card (S2 \ S1) hfin]
        congr 1; ext x; simp
      rw [h1]
      have e : (Sc × Fin (m * c)) ≃ (S2 \ S1 : Set (Fin n → ℤ)) :=
        Equiv.ofBijective (fun p => ⟨phi p, hphi_mem p⟩)
          ⟨fun a b h => hphi_inj (congr_arg Subtype.val h),
           fun ⟨y, hy⟩ => by rcases hphi_surj y hy with ⟨p, rfl⟩; exact ⟨p, rfl⟩⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    rw [hbij, Fintype.card_prod, Fintype.card_fin, mul_comm]
    congr 1
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card Sc hSc_fin]
  have hS1_sub : hS1_fin.toFinset ⊆ hS2_fin.toFinset := by
    intro x hx; exact hS2_fin.mem_toFinset.2 (hsub (hS1_fin.mem_toFinset.1 hx))
  have htotal : hS2_fin.toFinset.card =
      hS1_fin.toFinset.card + (hS2_fin.toFinset \ hS1_fin.toFinset).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hS1_sub]
    have := Finset.card_le_card hS1_sub
    omega
  simp only [zonoCard]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S2 hS2_fin,
      Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S1 hS1_fin,
      Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card Sc hSc_fin]
  omega

private def listGraph {n : ℕ} (E : List (Fin n × Fin n × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ e ∈ E, (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)
  symm := ⟨fun _ _ => by rintro ⟨hne, e, he, h⟩; exact ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ => by rintro ⟨hne, _⟩; exact hne rfl⟩

private noncomputable def graphRank {n : ℕ} (E : List (Fin n × Fin n × ℕ)) : ℕ :=
  n - Nat.card (listGraph E).ConnectedComponent

private lemma listGraph_cons_loop {n : ℕ} (u : Fin n) (c : ℕ) (E : List (Fin n × Fin n × ℕ)) :
    listGraph ((u, u, c) :: E) = listGraph E := by
  ext a b
  simp only [listGraph, List.mem_cons]
  constructor
  · rintro ⟨hne, e, rfl | he, h⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
    · exact ⟨hne, e, he, h⟩
  · rintro ⟨hne, e, he, h⟩
    exact ⟨hne, e, Or.inr he, h⟩

private lemma zonoInt_sum_comp {n : ℕ} (E : List (Fin n × Fin n × ℕ)) (m : ℕ)
    {x : Fin n → ℤ} (hx : zonoInt E m x) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ a b, (listGraph E).Adj a b → (P a ↔ P b)) :
    ∑ w ∈ Finset.univ.filter P, x w = 0 := by
  rcases hx with ⟨t, _, hxt⟩
  have h1 : ∑ w ∈ Finset.univ.filter P, x w =
      ∑ i : Fin E.length,
        ∑ w ∈ Finset.univ.filter P,
          edgeVecZ (E.get i).1 (E.get i).2.1 (t i) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => hxt w)
  rw [h1]
  apply Finset.sum_eq_zero
  intro i _
  set a := (E.get i).1
  set b := (E.get i).2.1
  have hsame : P a ↔ P b := by
    by_cases hab : a = b
    · rw [hab]
    · exact hP a b ⟨hab, E.get i, List.get_mem E i, Or.inl ⟨rfl, rfl⟩⟩
  simp only [edgeVecZ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and, hsame, sub_self]

private lemma zonoCard_bridge_eq {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (E : List (Fin n × Fin n × ℕ)) (m : ℕ)
    (hnr : ¬ (listGraph E).Reachable u v) :
    zonoCard E m = zonoCard (contractList u v E) m := by
  classical
  set S1 : Set (Fin n → ℤ) := {x | zonoInt E m x}
  set Sc : Set (Fin n → ℤ) := {z | zonoInt (contractList u v E) m z}
  have hinj : ∀ x ∈ S1, ∀ y ∈ S1, piMap u v x = piMap u v y → x = y := by
    intro x hx y hy hpi
    rcases (piMap_eq_iff huv x y).1 hpi with ⟨k, hk⟩
    set C := (listGraph E).connectedComponentMk u
    have hP : ∀ a b, (listGraph E).Adj a b →
        ((listGraph E).connectedComponentMk a = C ↔ (listGraph E).connectedComponentMk b = C) := by
      intro a b hab
      rw [SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab)]
    have hsum_x := zonoInt_sum_comp E m hx (fun w => (listGraph E).connectedComponentMk w = C) hP
    have hsum_y := zonoInt_sum_comp E m hy (fun w => (listGraph E).connectedComponentMk w = C) hP
    have hu_mem : u ∈ Finset.univ.filter (fun w => (listGraph E).connectedComponentMk w = C) := by
      simp [C]
    have hv_nmem : v ∉ Finset.univ.filter (fun w => (listGraph E).connectedComponentMk w = C) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
      intro heq
      exact hnr (SimpleGraph.ConnectedComponent.exact heq.symm)
    have hdiff : ∑ w ∈ Finset.univ.filter (fun w => (listGraph E).connectedComponentMk w = C),
        edgeVecZ u v k w = -k := by
      simp only [edgeVecZ, Finset.sum_sub_distrib, Finset.sum_ite_eq', hu_mem, hv_nmem,
        ↓reduceIte, zero_sub]
    have hsy : ∑ w ∈ Finset.univ.filter (fun w => (listGraph E).connectedComponentMk w = C), y w =
        (∑ w ∈ Finset.univ.filter (fun w => (listGraph E).connectedComponentMk w = C), x w) +
        (∑ w ∈ Finset.univ.filter (fun w => (listGraph E).connectedComponentMk w = C), edgeVecZ u v k w) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => hk w)
    rw [hsum_x, hsum_y, hdiff] at hsy
    have hk0 : k = 0 := by linarith
    ext w; rw [hk w, hk0]; simp [edgeVecZ]
  have e : S1 ≃ Sc :=
    Equiv.ofBijective (fun x => ⟨piMap u v x.1, (zonoInt_contract_iff huv E m _).2 ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun a b h => Subtype.ext (hinj a.1 a.2 b.1 b.2 (congr_arg Subtype.val h)),
       fun ⟨z, hz⟩ => by
         rcases (zonoInt_contract_iff huv E m z).1 hz with ⟨x, hx, hpx⟩
         exact ⟨⟨x, hx⟩, Subtype.ext hpx⟩⟩
  exact Nat.card_congr e

private lemma reachable_cons_iff {n : ℕ} (u v : Fin n) (c : ℕ) (E : List (Fin n × Fin n × ℕ))
    (a b : Fin n) :
    (listGraph ((u, v, c) :: E)).Reachable a b ↔
      (listGraph E).Reachable a b ∨
      ((listGraph E).Reachable a u ∧ (listGraph E).Reachable v b) ∨
      ((listGraph E).Reachable a v ∧ (listGraph E).Reachable u b) := by
  have hsub : listGraph E ≤ listGraph ((u, v, c) :: E) := fun x y ⟨hne, e, he, h⟩ =>
    ⟨hne, e, List.mem_cons_of_mem _ he, h⟩
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => left; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      rcases hxy with ⟨hne, e, hmem, hor⟩
      rcases List.mem_cons.1 hmem with rfl | he
      · have hxy' : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1.symm, h2.symm⟩
          · right; exact ⟨h2.symm, h1.symm⟩
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h1⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
          · left; exact h2
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h1⟩
          · left; exact h2
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
      · have hr : (listGraph E).Reachable x y := SimpleGraph.Adj.reachable ⟨hne, e, he, hor⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hr.trans h1
        · right; left; exact ⟨hr.trans h1, h2⟩
        · right; right; exact ⟨hr.trans h1, h2⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hsub
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono hsub
      · have huv_r : (listGraph ((u, v, c) :: E)).Reachable u v :=
          SimpleGraph.Adj.reachable ⟨huv, (u, v, c), List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
        exact (h1.mono hsub).trans (huv_r.trans (h2.mono hsub))
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono hsub
      · have hvu_r : (listGraph ((u, v, c) :: E)).Reachable v u :=
          SimpleGraph.Adj.reachable ⟨Ne.symm huv, (u, v, c), List.mem_cons_self, Or.inr ⟨rfl, rfl⟩⟩
        exact (h1.mono hsub).trans (hvu_r.trans (h2.mono hsub))

private lemma reachable_contract_v_isolated {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (E : List (Fin n × Fin n × ℕ)) (w : Fin n) :
    (listGraph (contractList u v E)).Reachable v w ↔ w = v := by
  constructor
  · rintro ⟨walk⟩
    cases walk with
    | nil => rfl
    | @cons _ y _ hvy _ =>
      rcases hvy with ⟨_, e, he, hor⟩
      rcases List.mem_map.1 he with ⟨e0, _, rfl⟩
      simp only [contractEdge] at hor
      rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
      · by_cases h : e0.1 = v
        · rw [if_pos h] at h1; exact absurd h1 huv
        · rw [if_neg h] at h1; exact absurd h1 h
      · by_cases h : e0.2.1 = v
        · rw [if_pos h] at h2; exact absurd h2 huv
        · rw [if_neg h] at h2; exact absurd h2 h
  · rintro rfl; exact SimpleGraph.Reachable.refl _

private lemma reachable_contract_ne {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (E : List (Fin n × Fin n × ℕ)) (a b : Fin n) (ha : a ≠ v) (hb : b ≠ v) :
    (listGraph (contractList u v E)).Reachable a b ↔
      (listGraph ((u, v, 1) :: E)).Reachable a b := by
  let f : Fin n → Fin n := fun w => if w = v then u else w
  have hf_ne : ∀ w, w ≠ v → f w = w := fun w hw => if_neg hw
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy walk_yz ih =>
      have hy : y ≠ v := by
        intro hyv; subst hyv
        have := (reachable_contract_v_isolated huv E z).1 ⟨walk_yz⟩
        exact hb this
      have hxy' : (listGraph ((u, v, 1) :: E)).Reachable x y := by
        rcases hxy with ⟨hne, e, he, hor⟩
        rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
        simp only [contractEdge] at hor
        have hstep : ∀ p q : Fin n, (p = e0.1 ∧ q = e0.2.1) ∨ (p = e0.2.1 ∧ q = e0.1) →
            (listGraph ((u, v, 1) :: E)).Reachable (f p) (f q) := by
          intro p q hpq
          have hpq_r : (listGraph ((u, v, 1) :: E)).Reachable p q := by
            by_cases hpqe : p = q
            · rw [hpqe]
            · exact SimpleGraph.Adj.reachable ⟨hpqe, e0, List.mem_cons_of_mem _ he0,
                hpq.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩)⟩
          have hf_r : ∀ w, (listGraph ((u, v, 1) :: E)).Reachable (f w) w := by
            intro w
            simp only [f]
            split_ifs with hw
            · rw [hw]; exact SimpleGraph.Adj.reachable ⟨huv, (u, v, 1), List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
            · exact SimpleGraph.Reachable.refl w
          exact (hf_r p).trans (hpq_r.trans (hf_r q).symm)
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hstep e0.1 e0.2.1 (Or.inl ⟨rfl, rfl⟩)
        · rw [← h1, ← h2]; exact hstep e0.2.1 e0.1 (Or.inr ⟨rfl, rfl⟩)
      exact hxy'.trans (ih hy hb)
  · intro h
    suffices ∀ x y, (listGraph ((u, v, 1) :: E)).Reachable x y →
        (listGraph (contractList u v E)).Reachable (f x) (f y) by
      simpa [hf_ne a ha, hf_ne b hb] using this a b h
    intro x y hxy
    rcases hxy with ⟨walk⟩
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have h1 : (listGraph (contractList u v E)).Reachable (f x) (f y) := by
        rcases hxy with ⟨hne, e, hmem, hor⟩
        rcases List.mem_cons.1 hmem with rfl | he
        · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [f, ← h1, ← h2]
        · by_cases hfeq : f x = f y
          · rw [hfeq]
          · apply SimpleGraph.Adj.reachable
            refine ⟨hfeq, contractEdge u v e, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; simp [contractEdge, f, h1, h2]
            · right; simp [contractEdge, f, h1, h2]
      exact h1.trans ih

private lemma card_components_contract {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (E : List (Fin n × Fin n × ℕ)) :
    Nat.card (listGraph (contractList u v E)).ConnectedComponent =
      Nat.card (listGraph ((u, v, 1) :: E)).ConnectedComponent + 1 := by
  classical
  let g1 := listGraph (contractList u v E)
  let g2 := listGraph ((u, v, 1) :: E)
  let Cv : g1.ConnectedComponent := g1.connectedComponentMk v
  let toFun : g1.ConnectedComponent → Option g2.ConnectedComponent :=
    Quot.lift (fun w => if w = v then none else some (g2.connectedComponentMk w)) (by
      intro a b hab
      have hr : g1.Reachable a b := hab
      by_cases ha : a = v
      · subst ha
        have hb := (reachable_contract_v_isolated huv E b).1 hr
        subst hb; rfl
      · have hb : b ≠ v := by
          intro hbv; subst hbv
          exact ha ((reachable_contract_v_isolated huv E a).1 hr.symm)
        simp only [ha, hb, ↓reduceIte]
        congr 1
        exact SimpleGraph.ConnectedComponent.sound ((reachable_contract_ne huv E a b ha hb).1 hr))
  let invFun : Option g2.ConnectedComponent → g1.ConnectedComponent := fun o =>
    match o with
    | none => Cv
    | some c => Quot.lift (fun w => g1.connectedComponentMk (if w = v then u else w)) (by
        intro a b hab
        have hr : g2.Reachable a b := hab
        apply SimpleGraph.ConnectedComponent.sound
        have hf_r : ∀ w, g2.Reachable (if w = v then u else w) w := by
          intro w; split_ifs with hw
          · rw [hw]; exact SimpleGraph.Adj.reachable ⟨huv, (u, v, 1), List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
          · exact SimpleGraph.Reachable.refl w
        have ha' : (if a = v then u else a) ≠ v := by split_ifs <;> assumption
        have hb' : (if b = v then u else b) ≠ v := by split_ifs <;> assumption
        exact (reachable_contract_ne huv E _ _ ha' hb').2 ((hf_r a).trans (hr.trans (hf_r b).symm))) c
  have hleft : Function.LeftInverse invFun toFun := by
    intro c
    refine Quot.inductionOn c (fun w => ?_)
    change invFun (if w = v then none else some (g2.connectedComponentMk w)) = g1.connectedComponentMk w
    by_cases hw : w = v
    · rw [if_pos hw, hw]
    · rw [if_neg hw]
      change g1.connectedComponentMk (if w = v then u else w) = g1.connectedComponentMk w
      rw [if_neg hw]
  have hright : Function.RightInverse invFun toFun := by
    intro o
    cases o with
    | none =>
      change (if v = v then none else some (g2.connectedComponentMk v)) = none
      simp
    | some c =>
      refine Quot.inductionOn c (fun w => ?_)
      change toFun (g1.connectedComponentMk (if w = v then u else w)) = some (g2.connectedComponentMk w)
      have hne : (if w = v then u else w) ≠ v := by split_ifs <;> assumption
      change (if (if w = v then u else w) = v then none else some (g2.connectedComponentMk (if w = v then u else w))) = _
      rw [if_neg hne]
      congr 1
      apply SimpleGraph.ConnectedComponent.sound
      by_cases hw : w = v
      · rw [if_pos hw, hw]
        exact SimpleGraph.Adj.reachable ⟨huv, (u, v, 1), List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
      · rw [if_neg hw]
  have e : g1.ConnectedComponent ≃ Option g2.ConnectedComponent := ⟨toFun, invFun, hleft, hright⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

private lemma card_components_cons_same {n : ℕ} (u v : Fin n) (c1 c2 : ℕ)
    (E : List (Fin n × Fin n × ℕ)) :
    listGraph ((u, v, c1) :: E) = listGraph ((u, v, c2) :: E) := by
  ext a b
  simp only [listGraph, List.mem_cons]
  constructor
  · rintro ⟨hne, e, rfl | he, h⟩
    · exact ⟨hne, (u, v, c2), Or.inl rfl, h⟩
    · exact ⟨hne, e, Or.inr he, h⟩
  · rintro ⟨hne, e, rfl | he, h⟩
    · exact ⟨hne, (u, v, c1), Or.inl rfl, h⟩
    · exact ⟨hne, e, Or.inr he, h⟩

private lemma card_components_cons_nonbridge {n : ℕ} (u v : Fin n) (c : ℕ)
    (E : List (Fin n × Fin n × ℕ)) (hr : (listGraph E).Reachable u v) :
    Nat.card (listGraph ((u, v, c) :: E)).ConnectedComponent =
      Nat.card (listGraph E).ConnectedComponent := by
  have heq : ∀ a b, (listGraph ((u, v, c) :: E)).Reachable a b ↔ (listGraph E).Reachable a b := by
    intro a b
    rw [reachable_cons_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact h1.trans (hr.trans h2)
      · exact h1.trans (hr.symm.trans h2)
    · exact Or.inl
  let toFun : (listGraph E).ConnectedComponent → (listGraph ((u, v, c) :: E)).ConnectedComponent :=
    Quot.lift (fun w => (listGraph ((u, v, c) :: E)).connectedComponentMk w) (fun a b hab =>
      SimpleGraph.ConnectedComponent.sound ((heq a b).2 hab))
  let invFun : (listGraph ((u, v, c) :: E)).ConnectedComponent → (listGraph E).ConnectedComponent :=
    Quot.lift (fun w => (listGraph E).connectedComponentMk w) (fun a b hab =>
      SimpleGraph.ConnectedComponent.sound ((heq a b).1 hab))
  have e : (listGraph ((u, v, c) :: E)).ConnectedComponent ≃ (listGraph E).ConnectedComponent :=
    ⟨invFun, toFun, fun x => Quot.inductionOn x (fun _ => rfl), fun x => Quot.inductionOn x (fun _ => rfl)⟩
  exact Nat.card_congr e

private lemma card_components_cons_bridge {n : ℕ} (u v : Fin n) (c : ℕ)
    (E : List (Fin n × Fin n × ℕ)) (hnr : ¬ (listGraph E).Reachable u v) :
    Nat.card (listGraph ((u, v, c) :: E)).ConnectedComponent + 1 =
      Nat.card (listGraph E).ConnectedComponent := by
  classical
  let g1 := listGraph E
  let g2 := listGraph ((u, v, c) :: E)
  let Cu : g1.ConnectedComponent := g1.connectedComponentMk u
  let Cv : g1.ConnectedComponent := g1.connectedComponentMk v
  have hCuCv : Cu ≠ Cv := fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
  let toFun : g1.ConnectedComponent → Option g2.ConnectedComponent := fun C =>
    if C = Cv then none else
    Quot.lift (fun w => some (g2.connectedComponentMk w)) (fun a b hab => by
      congr 1
      exact SimpleGraph.ConnectedComponent.sound ((reachable_cons_iff u v c E a b).2 (Or.inl hab))) C
  let invFun : Option g2.ConnectedComponent → g1.ConnectedComponent := fun o =>
    match o with
    | none => Cv
    | some C => Quot.lift (fun w =>
        if g1.connectedComponentMk w = Cv then Cu else g1.connectedComponentMk w) (by
          intro a b hab
          have hr := (reachable_cons_iff u v c E a b).1 hab
          rcases hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hEq : g1.connectedComponentMk a = g1.connectedComponentMk b :=
              SimpleGraph.ConnectedComponent.sound h
            rw [hEq]
          · have ha : g1.connectedComponentMk a = Cu := SimpleGraph.ConnectedComponent.sound h1
            have hb : g1.connectedComponentMk b = Cv := SimpleGraph.ConnectedComponent.sound h2.symm
            simp [ha, hb, hCuCv]
          · have ha : g1.connectedComponentMk a = Cv := SimpleGraph.ConnectedComponent.sound h1
            have hb : g1.connectedComponentMk b = Cu := SimpleGraph.ConnectedComponent.sound h2.symm
            simp [ha, hb, hCuCv]) C
  have hleft : Function.LeftInverse invFun toFun := by
    intro C
    refine Quot.inductionOn C (fun w => ?_)
    change invFun (toFun (g1.connectedComponentMk w)) = g1.connectedComponentMk w
    by_cases hw : g1.connectedComponentMk w = Cv
    · rw [hw]; simp [toFun, invFun]
    · have ht : toFun (g1.connectedComponentMk w) = some (g2.connectedComponentMk w) := by
        simp only [toFun, hw, ↓reduceIte]; rfl
      rw [ht]
      change (if g1.connectedComponentMk w = Cv then Cu else g1.connectedComponentMk w) = g1.connectedComponentMk w
      rw [if_neg hw]
  have hright : Function.RightInverse invFun toFun := by
    intro o
    cases o with
    | none => simp [invFun, toFun]
    | some C =>
      refine Quot.inductionOn C (fun w => ?_)
      change toFun (if g1.connectedComponentMk w = Cv then Cu else g1.connectedComponentMk w) =
        some (g2.connectedComponentMk w)
      by_cases hw : g1.connectedComponentMk w = Cv
      · rw [if_pos hw]
        simp only [toFun, hCuCv, ↓reduceIte]
        change some (g2.connectedComponentMk u) = some (g2.connectedComponentMk w)
        congr 1
        apply SimpleGraph.ConnectedComponent.sound
        rw [reachable_cons_iff]
        right; left
        exact ⟨SimpleGraph.Reachable.refl u, (SimpleGraph.ConnectedComponent.exact hw).symm⟩
      · rw [if_neg hw]
        simp only [toFun, hw, ↓reduceIte]
        rfl
  have e : g1.ConnectedComponent ≃ Option g2.ConnectedComponent := ⟨toFun, invFun, hleft, hright⟩
  haveI : Finite g1.ConnectedComponent := Finite.of_surjective g1.connectedComponentMk (fun c => Quot.inductionOn c (fun w => ⟨w, rfl⟩))
  haveI : Finite g2.ConnectedComponent := Finite.of_surjective g2.connectedComponentMk (fun c => Quot.inductionOn c (fun w => ⟨w, rfl⟩))
  haveI : Fintype g1.ConnectedComponent := Fintype.ofFinite _
  haveI : Fintype g2.ConnectedComponent := Fintype.ofFinite _
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  exact h.symm

private lemma card_components_le_n {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card G.ConnectedComponent ≤ n := by
  have hsurj : Function.Surjective G.connectedComponentMk := fun c =>
    Quot.inductionOn c (fun w => ⟨w, rfl⟩)
  have hle := Fintype.card_le_of_surjective G.connectedComponentMk hsurj
  rw [Nat.card_eq_fintype_card]
  simpa using hle

private lemma zonoCard_expansion {n : ℕ} :
    ∀ k : ℕ, ∀ E : List (Fin n × Fin n × ℕ), E.length = k → (∀ e ∈ E, 0 < e.2.2) →
      ∃ coef : ℕ → ℕ, ∀ m : ℕ,
        zonoCard E m = ∑ j ∈ Finset.range (graphRank E + 1),
          coef j * (m ^ j * (m + 1) ^ (graphRank E - j)) := by
  intro k
  induction k with
  | zero =>
    intro E hlen _
    have hE : E = [] := List.eq_nil_of_length_eq_zero hlen
    subst hE
    have hrank : graphRank ([] : List (Fin n × Fin n × ℕ)) = 0 := by
      simp only [graphRank]
      have hcard : Nat.card (listGraph ([] : List (Fin n × Fin n × ℕ))).ConnectedComponent = n := by
        have hinj : Function.Injective (listGraph ([] : List (Fin n × Fin n × ℕ))).connectedComponentMk := by
          intro a b hab
          rcases SimpleGraph.ConnectedComponent.exact hab with ⟨walk⟩
          cases walk with
          | nil => rfl
          | cons h _ => rcases h with ⟨_, _, hmem, _⟩; exact nomatch hmem
        have hsurj : Function.Surjective (listGraph ([] : List (Fin n × Fin n × ℕ))).connectedComponentMk :=
          fun c => Quot.inductionOn c (fun w => ⟨w, rfl⟩)
        rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)]
        simp
      omega
    refine ⟨fun _ => 1, fun m => ?_⟩
    rw [hrank]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, one_mul, zonoCard]
    have hset : {x : Fin n → ℤ | zonoInt ([] : List (Fin n × Fin n × ℕ)) m x} = {0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, zonoInt, List.length_nil]
      constructor
      · rintro ⟨_, _, hx⟩; ext w; simpa using hx w
      · rintro rfl; refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun w => by simp⟩
    rw [hset]
    simp
  | succ k ih =>
    intro E hlen hpos
    cases E with
    | nil => simp at hlen
    | cons e E =>
      rcases e with ⟨u, v, c⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hc_pos : 0 < c := hpos (u, v, c) List.mem_cons_self
      have hE_pos : ∀ e' ∈ E, 0 < e'.2.2 := fun e' he' => hpos e' (List.mem_cons_of_mem _ he')
      by_cases huv : u = v
      · subst huv
        obtain ⟨coef, hcoef⟩ := ih E hlen hE_pos
        refine ⟨coef, fun m => ?_⟩
        rw [zonoCard_cons_loop, hcoef m]
        have hr : graphRank ((u, u, c) :: E) = graphRank E := by
          simp [graphRank, listGraph_cons_loop]
        rw [hr]
      · have hcon_len : (contractList u v E).length = k := by simp [contractList, hlen]
        have hcon_pos : ∀ e' ∈ contractList u v E, 0 < e'.2.2 := by
          intro e' he'
          rcases List.mem_map.1 he' with ⟨e0, he0, rfl⟩
          exact hE_pos e0 he0
        obtain ⟨coefE, hcoefE⟩ := ih E hlen hE_pos
        obtain ⟨coefC, hcoefC⟩ := ih (contractList u v E) hcon_len hcon_pos
        by_cases hreach : (listGraph E).Reachable u v
        · have hrE : graphRank ((u, v, c) :: E) = graphRank E := by
            simp only [graphRank, card_components_cons_nonbridge u v c E hreach]
          have hrC : graphRank (contractList u v E) + 1 = graphRank E := by
            have h1 := card_components_contract huv E
            rw [← card_components_cons_same u v c 1 E, card_components_cons_nonbridge u v c E hreach] at h1
            have hle := card_components_le_n (listGraph (contractList u v E))
            simp only [graphRank]; omega
          set r := graphRank E
          set rC := graphRank (contractList u v E)
          refine ⟨fun j => coefE j + (if j = 0 then 0 else c * coefC (j - 1)), fun m => ?_⟩
          rw [zonoCard_cons_ne huv c E m, hcoefE m, hcoefC m, hrE]
          have hshift : (m * c) * ∑ j ∈ Finset.range (rC + 1), coefC j * (m ^ j * (m + 1) ^ (rC - j)) =
              ∑ j ∈ Finset.range (r + 1), (if j = 0 then 0 else c * coefC (j - 1)) * (m ^ j * (m + 1) ^ (r - j)) := by
            rw [Finset.mul_sum]
            have hr_eq : r = rC + 1 := hrC.symm
            rw [hr_eq]
            conv_rhs => rw [Finset.sum_range_succ']
            simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hsub : rC + 1 - (j + 1) = rC - j := by omega
            rw [hsub, pow_succ]; ring
          rw [hshift, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        · have hbr := card_components_cons_bridge u v c E hreach
          have hcon := card_components_contract huv E
          rw [← card_components_cons_same u v c 1 E] at hcon
          have hleE := card_components_le_n (listGraph E)
          have hr_eq : graphRank ((u, v, c) :: E) = graphRank (contractList u v E) + 1 := by
            simp only [graphRank]; omega
          set rC := graphRank (contractList u v E)
          refine ⟨fun j => (if j ≤ rC then coefC j else 0) + (if j = 0 then 0 else (c - 1) * coefC (j - 1)), fun m => ?_⟩
          rw [zonoCard_cons_ne huv c E m, zonoCard_bridge_eq huv E m hreach, hr_eq]
          have h1 : zonoCard (contractList u v E) m + m * c * zonoCard (contractList u v E) m =
              (m + 1) * zonoCard (contractList u v E) m + (c - 1) * m * zonoCard (contractList u v E) m := by
            have hc1 : c = (c - 1) + 1 := by omega
            conv_lhs => rw [hc1]
            ring
          rw [h1, hcoefC m]
          have hA : (m + 1) * ∑ j ∈ Finset.range (rC + 1), coefC j * (m ^ j * (m + 1) ^ (rC - j)) =
              ∑ j ∈ Finset.range (rC + 1 + 1), (if j ≤ rC then coefC j else 0) * (m ^ j * (m + 1) ^ (rC + 1 - j)) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_range_succ]
            have hnot : ¬ (rC + 1 ≤ rC) := by omega
            simp only [hnot, ↓reduceIte, zero_mul, add_zero]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj' : j ≤ rC := by rw [Finset.mem_range] at hj; omega
            have hsub : rC + 1 - j = (rC - j) + 1 := by omega
            have hif : (if j ≤ rC then coefC j else 0) = coefC j := if_pos hj'
            rw [hif, hsub, pow_succ]; ring
          have hB : (c - 1) * m * ∑ j ∈ Finset.range (rC + 1), coefC j * (m ^ j * (m + 1) ^ (rC - j)) =
              ∑ j ∈ Finset.range (rC + 1 + 1), (if j = 0 then 0 else (c - 1) * coefC (j - 1)) * (m ^ j * (m + 1) ^ (rC + 1 - j)) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_range_succ']
            simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hsub : rC + 1 - (j + 1) = rC - j := by omega
            rw [hsub, pow_succ]; ring
          rw [hA, hB, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)

private noncomputable def myLatticeCount {n : ℕ}
    (multiplicity : Fin n → Fin n → ℕ) (m : ℕ) : ℕ :=
  Nat.card {x : Fin n → ℤ |
    ∃ t : Fin n → Fin n → ℝ,
      (∀ u v, 0 ≤ t u v ∧ t u v ≤ (m : ℝ) * (multiplicity u v : ℝ)) ∧
      ∀ w, (x w : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            (if w = u then (m : ℝ) * (multiplicity u v : ℝ) - t u v else 0) +
              (if w = v then t u v else 0)
          else 0}

private noncomputable def myHStarCoeff {n : ℕ}
    (multiplicity : Fin n → Fin n → ℕ) (r j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ k * (Nat.choose (r + 1) k : ℤ) *
      (myLatticeCount multiplicity (j - k) : ℤ)

private lemma latticeCount_eq_zonoCard {n : ℕ} (G : SimpleGraph (Fin n))
    (multiplicity : Fin n → Fin n → ℕ)
    (hmult : ∀ u v, u < v → (0 < multiplicity u v ↔ G.Adj u v)) :
    ∃ E : List (Fin n × Fin n × ℕ),
      (∀ e ∈ E, 0 < e.2.2) ∧
      listGraph E = G ∧
      ∀ m : ℕ, myLatticeCount multiplicity m = zonoCard E m := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2 ∧ 0 < multiplicity p.1 p.2)
  let E : List (Fin n × Fin n × ℕ) := pairs.toList.map (fun p => (p.1, p.2, multiplicity p.1 p.2))
  have hmem_E : ∀ e, e ∈ E ↔ e.1 < e.2.1 ∧ 0 < multiplicity e.1 e.2.1 ∧ e.2.2 = multiplicity e.1 e.2.1 := by
    intro ⟨u, v, c⟩
    simp only [E, List.mem_map, Finset.mem_toList, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hpos⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨hab, hpos, rfl⟩
    · rintro ⟨huv, hpos, rfl⟩
      exact ⟨(u, v), ⟨huv, hpos⟩, rfl⟩
  have hpos_E : ∀ e ∈ E, 0 < e.2.2 := by
    intro e he
    rcases (hmem_E e).1 he with ⟨_, hpos, heq⟩
    omega
  have hgraph : listGraph E = G := by
    ext a b
    simp only [listGraph]
    constructor
    · rintro ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases (hmem_E e).1 he with ⟨hlt, hpos, _⟩
        exact (hmult _ _ hlt).1 hpos
      · rcases (hmem_E e).1 he with ⟨hlt, hpos, _⟩
        exact ((hmult _ _ hlt).1 hpos).symm
    · intro hab
      refine ⟨hab.ne, ?_⟩
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · refine ⟨(a, b, multiplicity a b), (hmem_E _).2 ⟨hlt, (hmult a b hlt).2 hab, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨(b, a, multiplicity b a), (hmem_E _).2 ⟨hgt, (hmult b a hgt).2 hab.symm, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨E, hpos_E, hgraph, fun m => ?_⟩
  let shift : Fin n → ℤ := fun w =>
    ∑ u : Fin n, ∑ v : Fin n, if u < v then (if w = u then (m : ℤ) * (multiplicity u v : ℤ) else 0) else 0
  let S_orig : Set (Fin n → ℤ) := {x |
    ∃ t : Fin n → Fin n → ℝ,
      (∀ u v, 0 ≤ t u v ∧ t u v ≤ (m : ℝ) * (multiplicity u v : ℝ)) ∧
      ∀ w, (x w : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            (if w = u then (m : ℝ) * (multiplicity u v : ℝ) - t u v else 0) +
              (if w = v then t u v else 0)
          else 0}
  let S_zono : Set (Fin n → ℤ) := {y | zonoInt E m y}
  have hnodup : pairs.toList.Nodup := Finset.nodup_toList pairs
  have hiff : ∀ x : Fin n → ℤ, x ∈ S_orig ↔ (fun w => x w - shift w) ∈ S_zono := by
    intro x
    have hreal : (fun w => x w - shift w) ∈ S_zono ↔ zonoReal E m (fun w => ((x w - shift w : ℤ) : ℝ)) :=
      ⟨zonoInt_to_zonoReal E m, zonoReal_to_zonoInt E m⟩
    rw [hreal]
    constructor
    · rintro ⟨t, ht, hxt⟩
      refine ⟨fun i => t (E.get i).1 (E.get i).2.1, fun i => ?_, fun w => ?_⟩
      · dsimp only
        have he := (hmem_E (E.get i)).1 (List.get_mem E i)
        rw [he.2.2]; exact ht _ _
      · dsimp only
        have hx : ((x w - shift w : ℤ) : ℝ) = (x w : ℝ) - (shift w : ℝ) := by push_cast; rfl
        rw [hx, hxt w]
        have hshift_r : (shift w : ℝ) =
            ∑ u : Fin n, ∑ v : Fin n, if u < v then (if w = u then (m : ℝ) * (multiplicity u v : ℝ) else 0) else 0 := by
          simp only [shift]; push_cast
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
          split_ifs <;> simp
        rw [hshift_r, ← Finset.sum_sub_distrib]
        have hpair_sum : (∑ u : Fin n, ((∑ v : Fin n, if u < v then
              (if w = u then (m : ℝ) * (multiplicity u v : ℝ) - t u v else 0) + (if w = v then t u v else 0) else 0) -
              (∑ v : Fin n, if u < v then (if w = u then (m : ℝ) * (multiplicity u v : ℝ) else 0) else 0))) =
            ∑ p ∈ pairs, edgeVecR p.1 p.2 (t p.1 p.2) w := by
          have h1 : ∀ u : Fin n,
              (∑ v : Fin n, if u < v then
                (if w = u then (m : ℝ) * (multiplicity u v : ℝ) - t u v else 0) + (if w = v then t u v else 0) else 0) -
              (∑ v : Fin n, if u < v then (if w = u then (m : ℝ) * (multiplicity u v : ℝ) else 0) else 0) =
              ∑ v : Fin n, if u < v then edgeVecR u v (t u v) w else 0 := by
            intro u
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            simp only [edgeVecR]; split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun u _ => h1 u), ← Fintype.sum_prod_type']
          symm
          have hsub_eq : ∑ p ∈ pairs, edgeVecR p.1 p.2 (t p.1 p.2) w =
              ∑ p ∈ pairs, if p.1 < p.2 then edgeVecR p.1 p.2 (t p.1 p.2) w else 0 :=
            Finset.sum_congr rfl (fun p hp => by rw [if_pos (Finset.mem_filter.1 hp).2.1])
          rw [hsub_eq]
          exact Finset.sum_subset (Finset.subset_univ pairs) (fun p _ hp => by
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            by_cases hlt : p.1 < p.2
            · have hm0 : multiplicity p.1 p.2 = 0 := by omega
              have ht0 : t p.1 p.2 = 0 := by
                have := ht p.1 p.2; simp [hm0] at this; linarith
              simp [edgeVecR, ht0]
            · rw [if_neg hlt])
        rw [hpair_sum]
        rw [← Finset.sum_map_toList pairs (fun p => edgeVecR p.1 p.2 (t p.1 p.2) w),
          ← List.sum_ofFn (f := fun i : Fin E.length =>
          edgeVecR (E.get i).1 (E.get i).2.1 (t (E.get i).1 (E.get i).2.1) w)]
        congr 1
        apply List.ext_getElem (by simp [E])
        intro i hi1 hi2
        simp [E]
    · rintro ⟨t, ht, hxt⟩
      let idxOf : Fin n → Fin n → Option (Fin E.length) := fun u v =>
        if h : ∃ i : Fin E.length, (E.get i).1 = u ∧ (E.get i).2.1 = v then some (Classical.choose h) else none
      have hidx_some : ∀ i : Fin E.length, idxOf (E.get i).1 (E.get i).2.1 = some i := by
        intro i
        have hex : ∃ j : Fin E.length, (E.get j).1 = (E.get i).1 ∧ (E.get j).2.1 = (E.get i).2.1 := ⟨i, rfl, rfl⟩
        simp only [idxOf, hex, ↓reduceDIte]
        congr 1
        have hch := Classical.choose_spec hex
        set j := Classical.choose hex
        have hlen_E : E.length = pairs.toList.length := List.length_map _
        have hget : ∀ k : Fin E.length, ((E.get k).1, (E.get k).2.1) = pairs.toList.get (Fin.cast hlen_E k) := by
          intro k; simp [E]
        have heq_p : pairs.toList.get (Fin.cast hlen_E j) = pairs.toList.get (Fin.cast hlen_E i) := by
          rw [← hget j, ← hget i]; exact Prod.ext hch.1 hch.2
        have hval := (List.nodup_iff_injective_get.1 hnodup) heq_p
        exact Fin.ext (by simpa using congr_arg Fin.val hval)
      let t2 : Fin n → Fin n → ℝ := fun u v =>
        match idxOf u v with
        | some i => t i
        | none => 0
      refine ⟨t2, fun u v => ?_, fun w => ?_⟩
      · simp only [t2]
        cases h : idxOf u v with
        | none => constructor <;> positivity
        | some i =>
          have hex : ∃ j : Fin E.length, (E.get j).1 = u ∧ (E.get j).2.1 = v := by
            by_contra hn; simp only [idxOf, dif_neg hn] at h; cases h
          have hch := Classical.choose_spec hex
          have hi : i = Classical.choose hex := by
            simp only [idxOf, hex, ↓reduceDIte, Option.some.injEq] at h; exact h.symm
          have hget := (hmem_E (E.get i)).1 (List.get_mem E i)
          rw [← hi] at hch
          rw [← hch.1, ← hch.2, ← hget.2.2]
          exact ht i
      · have h1 := hxt w
        dsimp only at h1
        have hx : ((x w - shift w : ℤ) : ℝ) = (x w : ℝ) - (shift w : ℝ) := by push_cast; rfl
        rw [hx] at h1
        have hshift_r : (shift w : ℝ) =
            ∑ u : Fin n, ∑ v : Fin n, if u < v then (if w = u then (m : ℝ) * (multiplicity u v : ℝ) else 0) else 0 := by
          simp only [shift]; push_cast
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
          split_ifs <;> simp
        have hsum_eq : ∑ i : Fin E.length, edgeVecR (E.get i).1 (E.get i).2.1 (t i) w =
            ∑ u : Fin n, ∑ v : Fin n, if u < v then edgeVecR u v (t2 u v) w else 0 := by
          have hstep1 : ∑ i : Fin E.length, edgeVecR (E.get i).1 (E.get i).2.1 (t i) w =
              ∑ p ∈ pairs, edgeVecR p.1 p.2 (t2 p.1 p.2) w := by
            rw [← Finset.sum_map_toList pairs (fun p => edgeVecR p.1 p.2 (t2 p.1 p.2) w),
              ← List.sum_ofFn (f := fun i : Fin E.length =>
              edgeVecR (E.get i).1 (E.get i).2.1 (t i) w)]
            congr 1
            apply List.ext_getElem (by simp [E])
            intro i hi1 hi2
            have hi1' : i < E.length := by simpa using hi1
            have hi2' : i < pairs.toList.length := by simpa using hi2
            simp only [List.getElem_ofFn, List.getElem_map]
            have hti : t2 (E.get ⟨i, hi1'⟩).1 (E.get ⟨i, hi1'⟩).2.1 = t ⟨i, hi1'⟩ := by
              simp only [t2, hidx_some]
            have hE_eq : (E.get ⟨i, hi1'⟩).1 = (pairs.toList[i]'hi2').1 ∧
                (E.get ⟨i, hi1'⟩).2.1 = (pairs.toList[i]'hi2').2 := by simp [E]
            rw [hE_eq.1, hE_eq.2] at hti
            rw [hE_eq.1, hE_eq.2, hti]
          rw [hstep1, ← Fintype.sum_prod_type']
          have hsub_eq : ∑ p ∈ pairs, edgeVecR p.1 p.2 (t2 p.1 p.2) w =
              ∑ p ∈ pairs, if p.1 < p.2 then edgeVecR p.1 p.2 (t2 p.1 p.2) w else 0 :=
            Finset.sum_congr rfl (fun p hp => by rw [if_pos (Finset.mem_filter.1 hp).2.1])
          rw [hsub_eq]
          exact Finset.sum_subset (Finset.subset_univ pairs) (fun p _ hp => by
            have hnone : idxOf p.1 p.2 = none := by
              have hnex : ¬ ∃ i : Fin E.length, (E.get i).1 = p.1 ∧ (E.get i).2.1 = p.2 := by
                rintro ⟨i, h1, h2⟩
                have hm := (hmem_E (E.get i)).1 (List.get_mem E i)
                rw [h1, h2] at hm
                exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.1, hm.2.1⟩)
              exact dif_neg hnex
            simp [t2, hnone, edgeVecR])
        have hcomb : (∑ u : Fin n, ∑ v : Fin n, if u < v then edgeVecR u v (t2 u v) w else 0) + (shift w : ℝ) =
            ∑ u : Fin n, ∑ v : Fin n, if u < v then
              (if w = u then (m : ℝ) * (multiplicity u v : ℝ) - t2 u v else 0) + (if w = v then t2 u v else 0)
            else 0 := by
          rw [hshift_r, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp only [edgeVecR]; split_ifs <;> ring
        linarith
  let e : S_orig ≃ S_zono :=
    ⟨fun ⟨x, hx⟩ => ⟨fun w => x w - shift w, (hiff x).1 hx⟩,
     fun ⟨y, hy⟩ => ⟨fun w => y w + shift w, (hiff _).2 (by simpa using hy)⟩,
     fun ⟨x, _⟩ => Subtype.ext (by ext w; ring),
     fun ⟨y, _⟩ => Subtype.ext (by ext w; ring)⟩
  exact Nat.card_congr e

theorem wishpool_solution : wishpool_target_prop := by
  intro n G multiplicity hmult r j _
  change myHStarCoeff multiplicity r j * myHStarCoeff multiplicity r (j + 2) ≤
    (myHStarCoeff multiplicity r (j + 1)) ^ 2
  obtain ⟨E, hpos, hgraph, hcount⟩ := latticeCount_eq_zonoCard G multiplicity hmult
  have hr : graphRank E = r := by simp [graphRank, hgraph, r]
  obtain ⟨coef, hcoef⟩ := zonoCard_expansion E.length E rfl hpos
  let P : Polynomial ℝ := ∑ l ∈ Finset.range (r + 1), Polynomial.C (coef l : ℝ) * eulerianA (r + 1) l
  have hP_roots : HasNonposRoots P :=
    eulerianA_lincomb_hasNonposRoots (r + 1) (Nat.zero_lt_succ r) (fun l => (coef l : ℝ))
      (fun l _ => Nat.cast_nonneg _)
  have hcoeff_eq : ∀ k : ℕ, (myHStarCoeff multiplicity r k : ℝ) = P.coeff k := by
    intro k
    simp only [myHStarCoeff, P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    push_cast
    have h1 : ∀ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) * (myLatticeCount multiplicity (k - i) : ℝ) =
        ∑ l ∈ Finset.range (r + 1),
          (coef l : ℝ) * ((-1 : ℝ) ^ i * (Nat.choose (r + 1) i : ℝ) *
            (((k - i : ℕ) : ℝ) ^ l * (((k - i : ℕ) + 1 : ℕ) : ℝ) ^ (r - l))) := by
      intro i _
      rw [hcount (k - i), hcoef (k - i), hr]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [← Finset.mul_sum, eulerianA_coeff_eq_finDiff r l k (by rw [Finset.mem_range] at hl; omega)]
  have hlc := hasNonposRoots_logConcave hP_roots j
  rw [← hcoeff_eq j, ← hcoeff_eq (j + 1), ← hcoeff_eq (j + 2)] at hlc
  exact_mod_cast hlc
