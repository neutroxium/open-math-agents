import OMAStatements.S_mo_280126

/-!
# Disproof of mo-280126 (Strong Kenneth Brown representation conjecture)

We refute the conjecture for `G = PGL(2, 7)` (order 336, acting 2-transitively on `P¹(𝔽₇)` of
size 8) and `H = ⟨x ↦ -1/x⟩` (order 2, contained in `PSL(2, 7)`):
- The subgroup interval `[H, PGL(2, 7)]` consists of exactly 36 subgroups `K 0, ..., K 35`.
- The 1-dimensional sign representation `signRep` (with kernel `PSL(2, 7)`) is irreducible and
  has `chiRep signRep H = -4`.
- The 7-dimensional deleted permutation representation `delPermRep` on `{v : P¹(𝔽₇) → ℂ | ∑ v = 0}`
  is irreducible (by 2-transitivity) and has `chiRep delPermRep H = 4`.
- Their product `(-4) * 4 = -16 < 0`, refuting `OMA.S_mo_280126.main`.
-/

namespace Mo280126


abbrev P1 := Option (ZMod 7)

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Möbius action of a 2x2 matrix over `ZMod 7` on `P¹(𝔽₇) = Option (ZMod 7)`. -/
def mob (a b c d : ZMod 7) : P1 → P1
  | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))
  | none => if c = 0 then none else some (a / c)

lemma mob_one (p : P1) : mob 1 0 0 1 p = p := by
  cases p <;> simp [mob]

lemma mob_mul {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 7}
    (h₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (h₂ : a₂ * d₂ - b₂ * c₂ ≠ 0) (p : P1) :
    mob (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) p =
      mob a₁ b₁ c₁ d₁ (mob a₂ b₂ c₂ d₂ p) := by
  cases p with
  | none =>
    simp only [mob]
    by_cases hc₂ : c₂ = 0
    · subst hc₂
      have ha₂ : a₂ ≠ 0 := by intro h; subst h; exact h₂ (by ring)
      by_cases hc₁ : c₁ = 0
      · subst hc₁; simp
      · simp only [hc₁, ↓reduceIte, mul_zero, add_zero, mul_eq_zero, ha₂, or_false]
        congr 1; field_simp
    · simp only [hc₂, ↓reduceIte]
      have hden : c₁ * (a₂ / c₂) + d₁ = (c₁ * a₂ + d₁ * c₂) / c₂ := by field_simp
      by_cases h12 : c₁ * a₂ + d₁ * c₂ = 0
      · have hden0 : c₁ * (a₂ / c₂) + d₁ = 0 := by rw [hden, h12, zero_div]
        simp [h12, hden0]
      · have hden0 : c₁ * (a₂ / c₂) + d₁ ≠ 0 := by rw [hden]; exact div_ne_zero h12 hc₂
        simp only [h12, hden0, ↓reduceIte]
        congr 1
        have hnum : a₁ * (a₂ / c₂) + b₁ = (a₁ * a₂ + b₁ * c₂) / c₂ := by field_simp
        rw [hnum, hden, div_div_div_cancel_right₀ hc₂]
  | some x =>
    simp only [mob]
    by_cases hd₂ : c₂ * x + d₂ = 0
    · simp only [hd₂, ↓reduceIte]
      have hnum₂ : a₂ * x + b₂ ≠ 0 := by
        intro hnum
        apply h₂
        have : (a₂ * d₂ - b₂ * c₂) * x = (a₂ * x + b₂) * d₂ - b₂ * (c₂ * x + d₂) := by ring
        by_cases hx : x = 0
        · subst hx; simp at hd₂ hnum; rw [hd₂, hnum]; ring
        · have h0 : (a₂ * d₂ - b₂ * c₂) * x = 0 := by rw [this, hnum, hd₂]; ring
          exact (mul_eq_zero.mp h0).resolve_right hx
      have heq : (c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂) =
          c₁ * (a₂ * x + b₂) + d₁ * (c₂ * x + d₂) := by ring
      have hnum1 : (a₁ * a₂ + b₁ * c₂) * x + (a₁ * b₂ + b₁ * d₂) =
          a₁ * (a₂ * x + b₂) + b₁ * (c₂ * x + d₂) := by ring
      by_cases hc₁ : c₁ = 0
      · have hzero : (c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂) = 0 := by
          rw [heq, hc₁, hd₂]; ring
        rw [hzero]; simp [hc₁]
      · have hnz : (c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂) ≠ 0 := by
          rw [heq, hd₂, mul_zero, add_zero]; exact mul_ne_zero hc₁ hnum₂
        simp only [hc₁, hnz, ↓reduceIte]
        congr 1
        rw [hnum1, heq, hd₂, mul_zero, add_zero, mul_zero, add_zero, mul_div_mul_right _ _ hnum₂]
    · simp only [hd₂, ↓reduceIte]
      have heq : (c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂) =
          c₁ * (a₂ * x + b₂) + d₁ * (c₂ * x + d₂) := by ring
      have hnum1 : (a₁ * a₂ + b₁ * c₂) * x + (a₁ * b₂ + b₁ * d₂) =
          a₁ * (a₂ * x + b₂) + b₁ * (c₂ * x + d₂) := by ring
      have hden : c₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + d₁ =
          ((c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂)) / (c₂ * x + d₂) := by
        rw [eq_div_iff hd₂, add_mul, mul_assoc, div_mul_cancel₀ _ hd₂, heq]
      by_cases h12 : (c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂) = 0
      · have hden0 : c₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + d₁ = 0 := by rw [hden, h12, zero_div]
        simp [h12, hden0]
      · have hden0 : c₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + d₁ ≠ 0 := by
          rw [hden]; exact div_ne_zero h12 hd₂
        simp only [h12, hden0, ↓reduceIte]
        congr 1
        have hnum : a₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + b₁ =
            ((a₁ * a₂ + b₁ * c₂) * x + (a₁ * b₂ + b₁ * d₂)) / (c₂ * x + d₂) := by
          rw [eq_div_iff hd₂, add_mul, mul_assoc, div_mul_cancel₀ _ hd₂, hnum1]
        rw [hnum, hden, div_div_div_cancel_right₀ hd₂]

def matDet (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) : ZMod 7 :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

lemma gl_det_ne_zero (A : GL (Fin 2) (ZMod 7)) : matDet A.1 ≠ 0 := by
  have h : A.1.det ≠ 0 := A.det.ne_zero
  simpa [matDet, Matrix.det_fin_two] using h

def mobPerm (A : GL (Fin 2) (ZMod 7)) : Equiv.Perm P1 where
  toFun := mob (A.1 0 0) (A.1 0 1) (A.1 1 0) (A.1 1 1)
  invFun := mob (A⁻¹.1 0 0) (A⁻¹.1 0 1) (A⁻¹.1 1 0) (A⁻¹.1 1 1)
  left_inv p := by
    have h := mob_mul (gl_det_ne_zero A⁻¹) (gl_det_ne_zero A) p
    have hm : A⁻¹.1 * A.1 = 1 := by simp
    have h00 : A⁻¹.1 0 0 * A.1 0 0 + A⁻¹.1 0 1 * A.1 1 0 = 1 := by
      have := congrFun (congrFun hm 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : A⁻¹.1 0 0 * A.1 0 1 + A⁻¹.1 0 1 * A.1 1 1 = 0 := by
      have := congrFun (congrFun hm 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : A⁻¹.1 1 0 * A.1 0 0 + A⁻¹.1 1 1 * A.1 1 0 = 0 := by
      have := congrFun (congrFun hm 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : A⁻¹.1 1 0 * A.1 0 1 + A⁻¹.1 1 1 * A.1 1 1 = 1 := by
      have := congrFun (congrFun hm 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [← h, h00, h01, h10, h11, mob_one]
  right_inv p := by
    have h := mob_mul (gl_det_ne_zero A) (gl_det_ne_zero A⁻¹) p
    have hm : A.1 * A⁻¹.1 = 1 := by simp
    have h00 : A.1 0 0 * A⁻¹.1 0 0 + A.1 0 1 * A⁻¹.1 1 0 = 1 := by
      have := congrFun (congrFun hm 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : A.1 0 0 * A⁻¹.1 0 1 + A.1 0 1 * A⁻¹.1 1 1 = 0 := by
      have := congrFun (congrFun hm 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : A.1 1 0 * A⁻¹.1 0 0 + A.1 1 1 * A⁻¹.1 1 0 = 0 := by
      have := congrFun (congrFun hm 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : A.1 1 0 * A⁻¹.1 0 1 + A.1 1 1 * A⁻¹.1 1 1 = 1 := by
      have := congrFun (congrFun hm 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [← h, h00, h01, h10, h11, mob_one]

def mobHom : GL (Fin 2) (ZMod 7) →* Equiv.Perm P1 where
  toFun := mobPerm
  map_one' := Equiv.ext mob_one
  map_mul' A B := Equiv.ext fun p => by
    have h := mob_mul (gl_det_ne_zero A) (gl_det_ne_zero B) p
    simpa [mobPerm, Matrix.mul_apply, Fin.sum_univ_two] using h

def PGL27 : Subgroup (Equiv.Perm P1) := mobHom.range

lemma perm_inv_apply (σ : Equiv.Perm P1) (x : P1) : σ⁻¹ (σ x) = x :=
  Equiv.symm_apply_apply σ x

lemma perm_apply_inv (σ : Equiv.Perm P1) (x : P1) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

def mkGL (a b c d : ZMod 7) (hd : a * d - b * c ≠ 0) : GL (Fin 2) (ZMod 7) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simpa [Matrix.det_fin_two] using hd)

def mkPGL (a b c d : ZMod 7) (hd : a * d - b * c ≠ 0) : PGL27 :=
  ⟨mobHom (mkGL a b c d hd), ⟨mkGL a b c d hd, rfl⟩⟩

lemma mkPGL_apply (a b c d : ZMod 7) (hd : a * d - b * c ≠ 0) (p : P1) :
    (mkPGL a b c d hd : Equiv.Perm P1) p = mob a b c d p := rfl

abbrev Triple8 := { t : P1 × P1 × P1 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 }

def tripleToPGLAux : (p₀ p₁ p₂ : P1) → p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ → PGL27
  | none, some y₁, some y₂, _, _, h12 =>
      mkPGL (y₂ - y₁) y₁ 0 1 (by
        have hy : y₁ ≠ y₂ := fun h => h12 (congrArg some h)
        simpa [sub_eq_zero] using hy.symm)
  | some y₀, none, some y₂, _, h02, _ =>
      mkPGL y₀ (y₂ - y₀) 1 0 (by
        have hy : y₀ ≠ y₂ := fun h => h02 (congrArg some h)
        intro h; apply hy; linear_combination h)
  | some y₀, some y₁, none, h01, _, _ =>
      mkPGL y₀ (-y₁) 1 (-1) (by
        have hy : y₀ ≠ y₁ := fun h => h01 (congrArg some h)
        intro h; apply hy; linear_combination -h)
  | some y₀, some y₁, some y₂, h01, h02, h12 =>
      mkPGL (y₀ * (y₂ - y₁)) (y₁ * (y₀ - y₂)) (y₂ - y₁) (y₀ - y₂) (by
        have h1 : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg some h))
        have h2 : y₀ - y₂ ≠ 0 := sub_ne_zero.mpr (fun h => h02 (congrArg some h))
        have h3 : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (fun h => h12 (congrArg some h.symm))
        have : y₀ * (y₂ - y₁) * (y₀ - y₂) - y₁ * (y₀ - y₂) * (y₂ - y₁) =
            (y₀ - y₁) * (y₂ - y₁) * (y₀ - y₂) := by ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero h1 h3) h2)
  | none, none, _, h01, _, _ => False.elim (h01 rfl)
  | none, _, none, _, h02, _ => False.elim (h02 rfl)
  | _, none, none, _, _, h12 => False.elim (h12 rfl)

def tripleToPGL (t : Triple8) : PGL27 :=
  tripleToPGLAux t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2

lemma mob_eq_id_of_fixes_three {a b c d : ZMod 7} (hd : a * d - b * c ≠ 0)
    (h0 : mob a b c d none = none)
    (h1 : mob a b c d (some 0) = some 0)
    (h2 : mob a b c d (some 1) = some 1) :
    ∀ p : P1, mob a b c d p = p := by
  have hc : c = 0 := by
    by_contra hcn
    simp [mob, hcn] at h0
  subst hc
  have hd0 : d ≠ 0 := by intro h; subst h; exact hd (by ring)
  have hb : b = 0 := by
    simp [mob, hd0] at h1
    exact h1
  subst hb
  have had : a = d := by
    simp [mob, hd0] at h2
    exact (div_eq_one_iff_eq hd0).mp h2
  subst had
  intro p
  cases p with
  | none => simp [mob]
  | some x =>
    simp only [mob, zero_mul, zero_add, hd0, ↓reduceIte, add_zero]
    congr 1; field_simp

lemma pgl_eq_of_triple_eq {g₁ g₂ : PGL27}
    (h0 : (g₁ : Equiv.Perm P1) none = (g₂ : Equiv.Perm P1) none)
    (h1 : (g₁ : Equiv.Perm P1) (some 0) = (g₂ : Equiv.Perm P1) (some 0))
    (h2 : (g₁ : Equiv.Perm P1) (some 1) = (g₂ : Equiv.Perm P1) (some 1)) :
    g₁ = g₂ := by
  have hinv : g₁⁻¹ * g₂ = 1 := by
    rcases (g₁⁻¹ * g₂).2 with ⟨A, hA⟩
    apply Subtype.ext
    have hfix0 : ((g₁⁻¹ * g₂ : PGL27) : Equiv.Perm P1) none = none := by
      change (g₁ : Equiv.Perm P1)⁻¹ ((g₂ : Equiv.Perm P1) none) = none
      rw [← h0, perm_inv_apply]
    have hfix1 : ((g₁⁻¹ * g₂ : PGL27) : Equiv.Perm P1) (some 0) = some 0 := by
      change (g₁ : Equiv.Perm P1)⁻¹ ((g₂ : Equiv.Perm P1) (some 0)) = some 0
      rw [← h1, perm_inv_apply]
    have hfix2 : ((g₁⁻¹ * g₂ : PGL27) : Equiv.Perm P1) (some 1) = some 1 := by
      change (g₁ : Equiv.Perm P1)⁻¹ ((g₂ : Equiv.Perm P1) (some 1)) = some 1
      rw [← h2, perm_inv_apply]
    rw [← hA] at hfix0 hfix1 hfix2 ⊢
    exact Equiv.ext (mob_eq_id_of_fixes_three (gl_det_ne_zero A) hfix0 hfix1 hfix2)
  exact eq_of_inv_mul_eq_one hinv

lemma tripleToPGL_triple (t : Triple8) :
    ((tripleToPGL t : Equiv.Perm P1) none,
     (tripleToPGL t : Equiv.Perm P1) (some 0),
     (tripleToPGL t : Equiv.Perm P1) (some 1)) = t.1 := by
  rcases t with ⟨⟨p₀, p₁, p₂⟩, h01, h02, h12⟩
  cases p₀ with
  | none =>
    cases p₁ with
    | none => exact False.elim (h01 rfl)
    | some y₁ =>
      cases p₂ with
      | none => exact False.elim (h02 rfl)
      | some y₂ =>
        change (mob (y₂ - y₁) y₁ 0 1 none, mob (y₂ - y₁) y₁ 0 1 (some 0),
          mob (y₂ - y₁) y₁ 0 1 (some 1)) = (none, some y₁, some y₂)
        simp [mob]
  | some y₀ =>
    cases p₁ with
    | none =>
      cases p₂ with
      | none => exact False.elim (h12 rfl)
      | some y₂ =>
        change (mob y₀ (y₂ - y₀) 1 0 none, mob y₀ (y₂ - y₀) 1 0 (some 0),
          mob y₀ (y₂ - y₀) 1 0 (some 1)) = (some y₀, none, some y₂)
        simp [mob]
    | some y₁ =>
      cases p₂ with
      | none =>
        change (mob y₀ (-y₁) 1 (-1) none, mob y₀ (-y₁) 1 (-1) (some 0),
          mob y₀ (-y₁) 1 (-1) (some 1)) = (some y₀, some y₁, none)
        simp [mob]
      | some y₂ =>
        have h1 : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg some h))
        have h2 : y₀ - y₂ ≠ 0 := sub_ne_zero.mpr (fun h => h02 (congrArg some h))
        have h3 : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (fun h => h12 (congrArg some h.symm))
        have hsum : (y₂ - y₁) + (y₀ - y₂) ≠ 0 := by
          have : (y₂ - y₁) + (y₀ - y₂) = y₀ - y₁ := by ring
          rw [this]; exact h1
        change (mob (y₀ * (y₂ - y₁)) (y₁ * (y₀ - y₂)) (y₂ - y₁) (y₀ - y₂) none,
                mob (y₀ * (y₂ - y₁)) (y₁ * (y₀ - y₂)) (y₂ - y₁) (y₀ - y₂) (some 0),
                mob (y₀ * (y₂ - y₁)) (y₁ * (y₀ - y₂)) (y₂ - y₁) (y₀ - y₂) (some 1)) =
               (some y₀, some y₁, some y₂)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [mob, h3, ↓reduceIte]; congr 1; field_simp
        · simp only [mob, mul_zero, zero_add, h2, ↓reduceIte]; congr 1; field_simp
        · simp only [mob, mul_one, hsum, ↓reduceIte]; congr 1
          rw [div_eq_iff hsum]; ring

def pglEquivTriple : PGL27 ≃ Triple8 where
  toFun g := ⟨((g : Equiv.Perm P1) none, (g : Equiv.Perm P1) (some 0), (g : Equiv.Perm P1) (some 1)),
    ⟨fun h => by have := (g : Equiv.Perm P1).injective h; simp at this,
     fun h => by have := (g : Equiv.Perm P1).injective h; simp at this,
     fun h => by have := (g : Equiv.Perm P1).injective h; simp at this⟩⟩
  invFun := tripleToPGL
  left_inv g := by
    apply pgl_eq_of_triple_eq
    · exact congrArg Prod.fst (tripleToPGL_triple _)
    · exact congrArg (fun x => x.2.1) (tripleToPGL_triple _)
    · exact congrArg (fun x => x.2.2) (tripleToPGL_triple _)
  right_inv t := Subtype.ext (tripleToPGL_triple t)

def tripleEquivSigma :
    Triple8 ≃ Σ (a : P1), Σ (b : { x : P1 // x ≠ a }), { x : P1 // x ≠ a ∧ x ≠ b.1 } where
  toFun t := ⟨t.1.1, ⟨t.1.2.1, t.2.1.symm⟩, ⟨t.1.2.2, t.2.2.1.symm, t.2.2.2.symm⟩⟩
  invFun s := ⟨(s.1, s.2.1.1, s.2.2.1), s.2.1.2.symm, s.2.2.2.1.symm, s.2.2.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_triple8 : Fintype.card Triple8 = 336 := by
  rw [Fintype.card_congr tripleEquivSigma, Fintype.card_sigma]
  have hinner : ∀ a : P1,
      Fintype.card (Σ (b : { x : P1 // x ≠ a }), { x : P1 // x ≠ a ∧ x ≠ b.1 }) = 42 := by
    intro a
    rw [Fintype.card_sigma]
    have h2 : ∀ b : { x : P1 // x ≠ a }, Fintype.card { x : P1 // x ≠ a ∧ x ≠ b.1 } = 6 := by
      intro ⟨b, hba⟩
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun x : P1 => x ≠ a ∧ x ≠ b) =
          (Finset.univ.erase a).erase b := by
        ext x; simp [and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hc : Fintype.card P1 = 8 := by decide
    omega
  simp [hinner]

lemma card_pgl27 : Nat.card PGL27 = 336 := by
  rw [Nat.card_congr pglEquivTriple, Nat.card_eq_fintype_card, card_triple8]

lemma pgl27_two_transitive (a b c d : P1) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : PGL27, (g : Equiv.Perm P1) a = c ∧ (g : Equiv.Perm P1) b = d := by
  have hex : ∀ x y : P1, x ≠ y → ∃ z : P1, x ≠ z ∧ y ≠ z := by decide
  obtain ⟨z₁, haz₁, hbz₁⟩ := hex a b hab
  obtain ⟨z₂, hcz₂, hdz₂⟩ := hex c d hcd
  let g₁ := tripleToPGL ⟨(a, b, z₁), hab, haz₁, hbz₁⟩
  let g₂ := tripleToPGL ⟨(c, d, z₂), hcd, hcz₂, hdz₂⟩
  refine ⟨g₂ * g₁⁻¹, ?_, ?_⟩
  · have h1 : (g₁ : Equiv.Perm P1) none = a := congrArg Prod.fst (tripleToPGL_triple _)
    have h2 : (g₂ : Equiv.Perm P1) none = c := congrArg Prod.fst (tripleToPGL_triple _)
    change (g₂ : Equiv.Perm P1) ((g₁ : Equiv.Perm P1)⁻¹ a) = c
    rw [← h1, perm_inv_apply, h2]
  · have h1 : (g₁ : Equiv.Perm P1) (some 0) = b := congrArg (fun x => x.2.1) (tripleToPGL_triple _)
    have h2 : (g₂ : Equiv.Perm P1) (some 0) = d := congrArg (fun x => x.2.1) (tripleToPGL_triple _)
    change (g₂ : Equiv.Perm P1) ((g₁ : Equiv.Perm P1)⁻¹ b) = d
    rw [← h1, perm_inv_apply, h2]

-- ===================== REPRESENTATION 1: 1-DIM SIGN REP =====================

def signHom : PGL27 →* ℤˣ := Equiv.Perm.sign.comp PGL27.subtype

def PSL27 : Subgroup PGL27 := signHom.ker

def signRep : Representation ℂ PGL27 ℂ where
  toFun g := ((signHom g : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by
    ext
    simp [mul_comm]

lemma signRep_isIrreducible : signRep.IsIrreducible := by
  have : Nontrivial (Subrepresentation signRep) := ⟨⟨⊥, ⊤, fun h => by
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation signRep).toSubmodule := trivial
    rw [← h] at h1
    have h0 : (1 : ℂ) = 0 := h1
    norm_num at h0⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    have hne : S.toSubmodule ≠ ⊥ := fun h => hS (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    apply Subrepresentation.toSubmodule_injective
    exact eq_top_iff.mpr fun w _ => by
      have hw : w = (w * v⁻¹) • v := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0]
      rw [hw]
      exact S.toSubmodule.smul_mem _ hvS

open Classical in
lemma finrank_invariants_signRep (K : Subgroup PGL27) :
    Module.finrank ℂ (Representation.invariants (signRep.comp K.subtype)) =
      if K ≤ PSL27 then 1 else 0 := by
  split_ifs with hK
  · have htop : Representation.invariants (signRep.comp K.subtype) = ⊤ := by
      rw [eq_top_iff]
      intro v _ ⟨k, hk⟩
      have hs : signHom k = 1 := hK hk
      change signRep k v = v
      simp [signRep, hs]
    rw [htop, finrank_top, Module.finrank_self]
  · have hbot : Representation.invariants (signRep.comp K.subtype) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have hnot : ∃ k ∈ K, signHom k ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hK fun k hk => hall k hk
      obtain ⟨k, hk, hsk⟩ := hnot
      have hneg : signHom k = -1 := by
        rcases Int.units_eq_one_or (signHom k) with h1 | h1
        · exact False.elim (hsk h1)
        · exact h1
      have hfix : signRep k v = v := hv ⟨k, hk⟩
      simp [signRep, hneg] at hfix
      have hv0 : v = 0 := by
        have h2 : (2 : ℂ) * v = 0 := by linear_combination -hfix
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      simp [hv0]
    rw [hbot, finrank_bot]

-- ===================== REPRESENTATION 2: 7-DIM DELETED PERM REP =====================

def zeroSumSub : Submodule ℂ (P1 → ℂ) where
  carrier := { v | ∑ x : P1, v x = 0 }
  add_mem' {u v} hu hv := by
    change ∑ x : P1, (u x + v x) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ x : P1, c * v x = 0
    rw [← Finset.mul_sum, hv, mul_zero]

def delPermMap (g : PGL27) : zeroSumSub →ₗ[ℂ] zeroSumSub where
  toFun v := ⟨fun x => v.1 ((g : Equiv.Perm P1)⁻¹ x), by
    change ∑ x : P1, v.1 ((g : Equiv.Perm P1)⁻¹ x) = 0
    rw [Equiv.sum_comp (g : Equiv.Perm P1)⁻¹ v.1]
    exact v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delPermRep : Representation ℂ PGL27 zeroSumSub where
  toFun := delPermMap
  map_one' := by ext v x; rfl
  map_mul' g₁ g₂ := by
    ext v x
    change v.1 (((g₁ * g₂ : PGL27) : Equiv.Perm P1)⁻¹ x) =
      v.1 ((g₂ : Equiv.Perm P1)⁻¹ ((g₁ : Equiv.Perm P1)⁻¹ x))
    rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]

def stdVec (a : P1) : zeroSumSub :=
  ⟨fun x => if x = a then 7 else -1, by
    change ∑ x : P1, (if x = a then (7 : ℂ) else -1) = 0
    have hsplit : ∀ x : P1, (if x = a then (7 : ℂ) else -1) =
        (if x = a then (8 : ℂ) else 0) + (-1 : ℂ) := by
      intro x; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, Finset.sum_const,
      Finset.card_univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hc : Fintype.card P1 = 8 := by decide
    rw [hc]; norm_num⟩

lemma delPermRep_stdVec (g : PGL27) (a : P1) :
    delPermRep g (stdVec a) = stdVec ((g : Equiv.Perm P1) a) := by
  apply Subtype.ext; ext x
  change (if (g : Equiv.Perm P1)⁻¹ x = a then (7 : ℂ) else -1) =
    if x = (g : Equiv.Perm P1) a then 7 else -1
  have hiff : (g : Equiv.Perm P1)⁻¹ x = a ↔ x = (g : Equiv.Perm P1) a := by
    constructor
    · intro h; rw [← h, perm_apply_inv]
    · intro h; rw [h, perm_inv_apply]
  rw [if_congr hiff rfl rfl]

lemma delPermRep_isIrreducible : delPermRep.IsIrreducible := by
  let _ : Fintype PGL27 := Fintype.ofEquiv Triple8 pglEquivTriple.symm
  classical
  have : Nontrivial (Subrepresentation delPermRep) := ⟨⟨⊥, ⊤, fun h => by
    have hmem : stdVec none ∈ (⊤ : Subrepresentation delPermRep).toSubmodule := trivial
    rw [← h] at hmem
    have h0 : stdVec none = 0 := hmem
    have hval := congrFun (congrArg Subtype.val h0) none
    simp [stdVec] at hval⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    have hne : S.toSubmodule ≠ ⊥ := fun h => hS (Subrepresentation.toSubmodule_injective h)
    obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hex_a : ∃ a : P1, u.1 a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (Subtype.ext (funext hall))
    obtain ⟨a, hua⟩ := hex_a
    let stab : Finset PGL27 := Finset.univ.filter fun g : PGL27 => (g : Equiv.Perm P1) a = a
    let w : zeroSumSub := ∑ g ∈ stab, delPermRep g u
    have hwS : w ∈ S.toSubmodule :=
      S.toSubmodule.sum_mem fun g _ => S.apply_mem_toSubmodule g huS
    have hw_val : ∀ x : P1, w.1 x = ∑ g ∈ stab, u.1 ((g : Equiv.Perm P1)⁻¹ x) := by
      intro x
      change (∑ g ∈ stab, delPermRep g u).1 x = _
      have hcoe : (∑ g ∈ stab, delPermRep g u).1 = ∑ g ∈ stab, (delPermRep g u).1 :=
        map_sum zeroSumSub.subtype _ _
      rw [hcoe, Finset.sum_apply]
      rfl
    have hwa : w.1 a = (stab.card : ℂ) * u.1 a := by
      rw [hw_val a]
      have hterm : ∀ g ∈ stab, u.1 ((g : Equiv.Perm P1)⁻¹ a) = u.1 a := by
        intro g hg
        have hga : (g : Equiv.Perm P1) a = a := (Finset.mem_filter.mp hg).2
        have hgia : (g : Equiv.Perm P1)⁻¹ a = a := by
          conv_lhs => rw [← hga]
          exact perm_inv_apply _ _
        rw [hgia]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hw_const : ∀ x y : P1, x ≠ a → y ≠ a → w.1 x = w.1 y := by
      intro x y hxa hya
      obtain ⟨t, hta, htx⟩ := pgl27_two_transitive a x a y hxa.symm hya.symm
      rw [hw_val x, hw_val y]
      refine Finset.sum_bij (fun g _ => t * g) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change (t : Equiv.Perm P1) ((g : Equiv.Perm P1) a) = a
        rw [hg.2, hta]
      · intro g₁ _ g₂ _ heq
        exact mul_left_cancel heq
      · intro g hg
        refine ⟨t⁻¹ * g, ?_, mul_inv_cancel_left t g⟩
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change (t : Equiv.Perm P1)⁻¹ ((g : Equiv.Perm P1) a) = a
        rw [hg.2]
        conv_lhs => rw [← hta]
        exact perm_inv_apply _ _
      · intro g _
        have : ((t * g : PGL27) : Equiv.Perm P1)⁻¹ y = (g : Equiv.Perm P1)⁻¹ x := by
          rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
            ← htx, perm_inv_apply]
        rw [this]
    have hxb_ex : ∃ b : P1, b ≠ a := by
      cases a with
      | none => exact ⟨some 0, by simp⟩
      | some _ => exact ⟨none, by simp⟩
    obtain ⟨b, hba⟩ := hxb_ex
    have hsumw : w.1 a + 7 * w.1 b = 0 := by
      have h0 : ∑ x : P1, w.1 x = 0 := w.2
      rw [← Finset.add_sum_erase Finset.univ (fun x => w.1 x) (Finset.mem_univ a)] at h0
      have hrest : ∑ x ∈ Finset.univ.erase a, w.1 x = 7 * w.1 b := by
        have hcongr : ∀ x ∈ Finset.univ.erase a, w.1 x = w.1 b := fun x hx =>
          hw_const x b (Finset.ne_of_mem_erase hx) hba
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.erase a : Finset P1).card = 7 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
          decide
        rw [hcard]; norm_num
      rw [hrest] at h0
      exact h0
    have hw_eq : w = (-w.1 b) • stdVec a := by
      apply Subtype.ext; ext x
      change w.1 x = (-w.1 b) * (if x = a then 7 else -1)
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte]; linear_combination hsumw
      · simp only [hxa, ↓reduceIte, mul_neg, mul_one, neg_neg]
        exact hw_const x b hxa hba
    have hstab_pos : 0 < stab.card := Finset.card_pos.mpr ⟨1, by simp [stab]⟩
    have hwa_ne : w.1 a ≠ 0 := by
      rw [hwa]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hstab_pos)) hua
    have hwb_ne : -w.1 b ≠ 0 := by
      intro h0
      have hb0 : w.1 b = 0 := neg_eq_zero.mp h0
      rw [hb0, mul_zero, add_zero] at hsumw
      exact hwa_ne hsumw
    have heaS : stdVec a ∈ S.toSubmodule := by
      let c : ℂ := -w.1 b
      have hcw : w = c • stdVec a := hw_eq
      have hc0 : c ≠ 0 := hwb_ne
      have : stdVec a = c⁻¹ • w := by rw [hcw, inv_smul_smul₀ hc0]
      rw [this]
      exact S.toSubmodule.smul_mem _ hwS
    have hall_std : ∀ c : P1, stdVec c ∈ S.toSubmodule := by
      intro c
      by_cases hca : c = a
      · subst hca; exact heaS
      · obtain ⟨d, hdc⟩ : ∃ d : P1, d ≠ c := by
          cases c with
          | none => exact ⟨some 0, by simp⟩
          | some _ => exact ⟨none, by simp⟩
        obtain ⟨g, hga, _⟩ := pgl27_two_transitive a b c d hba.symm hdc.symm
        have := S.apply_mem_toSubmodule g heaS
        rwa [delPermRep_stdVec, hga] at this
    apply Subrepresentation.toSubmodule_injective
    refine eq_top_iff.mpr fun v _ => ?_
    have hv_eq : v = (8 : ℂ)⁻¹ • ∑ c : P1, v.1 c • stdVec c := by
      apply Subtype.ext; ext x
      have hcoe : (∑ c : P1, v.1 c • stdVec c).1 = ∑ c : P1, (v.1 c • stdVec c).1 :=
        map_sum zeroSumSub.subtype (fun c => v.1 c • stdVec c) Finset.univ
      change v.1 x = (8 : ℂ)⁻¹ * (∑ c : P1, v.1 c • stdVec c).1 x
      rw [hcoe, Finset.sum_apply]
      have hsum_c : ∑ c : P1, (v.1 c • stdVec c).1 x = 8 * v.1 x := by
        have hterm : ∀ c : P1, (v.1 c • stdVec c).1 x =
            (if c = x then 8 * v.1 c else 0) + (-v.1 c) := by
          intro c
          change v.1 c * (if x = c then (7 : ℂ) else -1) = _
          by_cases hcx : c = x
          · subst hcx; simp; ring
          · have hxc : x ≠ c := Ne.symm hcx
            simp [hcx, hxc]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x, Finset.sum_neg_distrib,
          v.2, neg_zero, add_zero]
        simp
      rw [hsum_c]
      ring
    rw [hv_eq]
    exact S.toSubmodule.smul_mem _ (S.toSubmodule.sum_mem fun c _ =>
      S.toSubmodule.smul_mem _ (hall_std c))

/-- Invariant dimension of `delPermRep` restricted to `K` equals `#orbits(K) - 1`,
given an orbit-labeling map `orbId : P1 → Fin n`. -/
lemma finrank_invariants_delPermRep (K : Subgroup PGL27) (n : ℕ) (orbId : P1 → Fin n)
    (hsurj : Function.Surjective orbId)
    (hinv : ∀ k ∈ K, ∀ x : P1, orbId ((k : Equiv.Perm P1) x) = orbId x)
    (htrans : ∀ x y : P1, orbId x = orbId y → ∃ k ∈ K, (k : Equiv.Perm P1) x = y) :
    Module.finrank ℂ (Representation.invariants (delPermRep.comp K.subtype)) = n - 1 := by
  let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑ x : P1, f (orbId x)
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by
        change ∑ x : P1, c * f (orbId x) = c * ∑ x : P1, f (orbId x)
        rw [Finset.mul_sum] }
  have hL_ne : L ≠ 0 := by
    intro h0
    have := congrArg (fun φ : (Fin n → ℂ) →ₗ[ℂ] ℂ => φ (fun _ => 1)) h0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at this
    have hc : Fintype.card P1 = 8 := by decide
    rw [hc] at this
    norm_num at this
  have hrange : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    obtain ⟨f, hf⟩ : ∃ f : Fin n → ℂ, L f ≠ 0 := by
      by_contra hall; push Not at hall; exact hL_ne (LinearMap.ext hall)
    intro z _
    refine ⟨(z * (L f)⁻¹) • f, ?_⟩
    simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hf]
  have hker_dim : Module.finrank ℂ (LinearMap.ker L) = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    omega
  let φ : LinearMap.ker L →ₗ[ℂ] Representation.invariants (delPermRep.comp K.subtype) :=
    { toFun := fun f => ⟨⟨fun x => f.1 (orbId x), f.2⟩, by
        intro ⟨k, hk⟩
        apply Subtype.ext; ext x
        change f.1 (orbId ((k : Equiv.Perm P1)⁻¹ x)) = f.1 (orbId x)
        have hk' : k⁻¹ ∈ K := K.inv_mem hk
        have h1 := hinv k⁻¹ hk' x
        exact congrArg f.1 h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : LinearMap.ker L ≃ₗ[ℂ] Representation.invariants (delPermRep.comp K.subtype) :=
    LinearEquiv.ofBijective φ
      ⟨by
        intro f₁ f₂ heq
        apply Subtype.ext; ext r
        obtain ⟨x, rfl⟩ := hsurj r
        exact congrFun (congrArg (fun z => z.1.1) heq) x,
       by
        intro ⟨⟨v, hvsum⟩, hvinv⟩
        have hv_eq : ∀ x y : P1, orbId x = orbId y → v x = v y := by
          intro x y hxy
          obtain ⟨k, hk, hkx⟩ := htrans x y hxy
          have hfix := congrFun (congrArg Subtype.val (hvinv ⟨k, hk⟩)) y
          change v ((k : Equiv.Perm P1)⁻¹ y) = v y at hfix
          rw [← hkx, perm_inv_apply, hkx] at hfix
          exact hfix
        let f : Fin n → ℂ := fun r => v (Classical.choose (hsurj r))
        have hf_eq : ∀ x : P1, f (orbId x) = v x := fun x =>
          hv_eq _ x (Classical.choose_spec (hsurj (orbId x)))
        refine ⟨⟨f, ?_⟩, ?_⟩
        · change ∑ x : P1, f (orbId x) = 0
          simp_rw [hf_eq]
          exact hvsum
        · apply Subtype.ext; apply Subtype.ext; ext x
          exact hf_eq x⟩
  rw [← e.finrank_eq, hker_dim]

abbrev Mat4 := ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7

def detM (u : Mat4) : ZMod 7 := u.1 * u.2.2.2 - u.2.1 * u.2.2.1

def mulM (u v : Mat4) : Mat4 :=
  (u.1 * v.1 + u.2.1 * v.2.2.1, u.1 * v.2.1 + u.2.1 * v.2.2.2,
   u.2.2.1 * v.1 + u.2.2.2 * v.2.2.1, u.2.2.1 * v.2.1 + u.2.2.2 * v.2.2.2)

def invM (u : Mat4) : Mat4 := (u.2.2.2, -u.2.1, -u.2.2.1, u.1)

def oneM : Mat4 := (1, 0, 0, 1)

def hM : Mat4 := (0, 6, 1, 0)

def isIdM (u : Mat4) : Bool := u.2.1 == 0 && u.2.2.1 == 0 && u.1 == u.2.2.2

def isOrd3M (u : Mat4) : Bool := !isIdM u && ((u.1 + u.2.2.2) ^ 2 == detM u)

def isOrd7M (u : Mat4) : Bool := !isIdM u && ((u.1 - u.2.2.2) ^ 2 + 4 * u.2.1 * u.2.2.1 == 0)

def isSq7 (x : ZMod 7) : Bool := x == 1 || x == 2 || x == 4

def toTripleM (u : Mat4) : P1 × P1 × P1 :=
  (mob u.1 u.2.1 u.2.2.1 u.2.2.2 none,
   mob u.1 u.2.1 u.2.2.1 u.2.2.2 (some 0),
   mob u.1 u.2.1 u.2.2.1 u.2.2.2 (some 1))

def tripleToM : P1 → P1 → P1 → Mat4
  | none, some y₁, some y₂ => (y₂ - y₁, y₁, 0, 1)
  | some y₀, none, some y₂ => (y₀, y₂ - y₀, 1, 0)
  | some y₀, some y₁, none => (y₀, -y₁, 1, -1)
  | some y₀, some y₁, some y₂ => (y₀ * (y₂ - y₁), y₁ * (y₀ - y₂), y₂ - y₁, y₀ - y₂)
  | _, _, _ => (1, 0, 0, 1)

def eqM (u v : Mat4) : Bool :=
  u.1 * v.2.1 == u.2.1 * v.1 &&
  u.1 * v.2.2.1 == u.2.2.1 * v.1 &&
  u.1 * v.2.2.2 == u.2.2.2 * v.1 &&
  u.2.1 * v.2.2.1 == u.2.2.1 * v.2.1 &&
  u.2.1 * v.2.2.2 == u.2.2.2 * v.2.1 &&
  u.2.2.1 * v.2.2.2 == u.2.2.2 * v.2.2.1

/-- Canonical projective representative: first nonzero entry normalized to 1 (no division in `eqM`). -/
def normM (u : Mat4) : Mat4 :=
  if u.1 != 0 then (1, u.2.1 / u.1, u.2.2.1 / u.1, u.2.2.2 / u.1)
  else (0, 1, u.2.2.1 / u.2.1, u.2.2.2 / u.2.1)

/-- Canonical BFS-ordered matrix lists for the 34 small subgroups `K 0 .. K 33` in `[H, PGL27]`. -/
def subMats (i : Fin 34) : List Mat4 :=
  match i.val with
  | 0 => [(1, 0, 0, 1), (0, 6, 1, 0)]
  | 1 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 1, 1, 0), (6, 0, 0, 1)]
  | 2 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 6, 1, 1), (6, 6, 1, 6)]
  | 3 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 1, 1, 6), (1, 6, 6, 6)]
  | 4 => [(1, 0, 0, 1), (0, 6, 1, 0), (2, 1, 1, 5), (2, 3, 3, 5)]
  | 5 => [(1, 0, 0, 1), (0, 6, 1, 0), (6, 5, 5, 1), (4, 5, 5, 3)]
  | 6 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 3, 1, 0), (2, 0, 0, 1), (4, 0, 0, 1), (0, 5, 1, 0)]
  | 7 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 4, 1, 6), (2, 5, 5, 6), (3, 1, 1, 1), (1, 1, 4, 6)]
  | 8 => [(1, 0, 0, 1), (0, 6, 1, 0), (6, 6, 6, 4), (6, 4, 1, 1), (2, 5, 6, 5), (4, 1, 1, 6)]
  | 9 => [(1, 0, 0, 1), (0, 6, 1, 0), (4, 5, 2, 3), (2, 3, 3, 2), (3, 6, 6, 3), (1, 4, 3, 6)]
  | 10 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 1, 1, 0), (1, 6, 1, 1), (6, 0, 0, 1), (6, 6, 1, 6), (1, 1, 1, 6), (1, 6, 6, 6)]
  | 11 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 5, 1, 6), (3, 4, 4, 6), (1, 4, 4, 4), (1, 1, 5, 6), (4, 5, 5, 3), (6, 5, 5, 1)]
  | 12 => [(1, 0, 0, 1), (0, 6, 1, 0), (2, 2, 2, 3), (5, 4, 2, 2), (4, 3, 6, 3), (4, 5, 5, 3), (2, 1, 1, 6), (6, 5, 5, 1)]
  | 13 => [(1, 0, 0, 1), (0, 6, 1, 0), (6, 6, 6, 5), (3, 6, 4, 4), (3, 4, 6, 4), (2, 3, 3, 5), (5, 1, 1, 6), (2, 1, 1, 5)]
  | 14 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 2, 1, 6), (4, 3, 3, 6), (3, 2, 2, 2), (5, 5, 3, 2), (2, 3, 3, 5), (2, 1, 1, 5)]
  | 15 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 6, 1, 1), (2, 1, 1, 5), (6, 6, 1, 6), (2, 3, 3, 5), (4, 5, 5, 3), (6, 5, 5, 1)]
  | 16 => [(1, 0, 0, 1), (0, 6, 1, 0), (4, 5, 2, 4), (6, 5, 2, 6), (6, 6, 1, 6), (1, 6, 1, 1), (2, 3, 4, 2), (2, 1, 6, 2)]
  | 17 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 6, 2, 3), (2, 3, 0, 1), (5, 0, 6, 3), (2, 3, 1, 0), (3, 5, 1, 0), (5, 0, 4, 6), (0, 4, 5, 6), (4, 2, 0, 1), (2, 3, 3, 5), (2, 1, 1, 5)]
  | 18 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 3, 3, 1), (6, 2, 0, 1), (6, 0, 2, 1), (3, 1, 1, 1), (2, 1, 1, 0), (1, 1, 4, 6), (1, 4, 1, 6), (1, 1, 1, 6), (2, 5, 5, 6), (1, 6, 6, 6)]
  | 19 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 2, 6, 4), (4, 5, 0, 1), (3, 0, 6, 5), (4, 5, 1, 0), (5, 3, 1, 0), (1, 0, 3, 2), (0, 2, 3, 6), (2, 4, 0, 1), (4, 5, 5, 3), (6, 5, 5, 1)]
  | 20 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 1, 1, 2), (6, 5, 0, 1), (4, 0, 1, 3), (4, 1, 1, 6), (5, 1, 1, 0), (2, 5, 6, 5), (6, 4, 1, 1), (1, 6, 6, 6), (6, 6, 6, 4), (1, 1, 1, 6)]
  | 21 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 2, 1, 0), (3, 0, 0, 1), (5, 0, 0, 1), (0, 4, 1, 0), (0, 3, 1, 0), (2, 0, 0, 1), (4, 0, 0, 1), (0, 5, 1, 0), (0, 1, 1, 0), (6, 0, 0, 1)]
  | 22 => [(1, 0, 0, 1), (0, 6, 1, 0), (1, 4, 4, 1), (3, 6, 1, 4), (2, 3, 4, 5), (2, 3, 3, 2), (4, 5, 5, 4), (4, 5, 2, 3), (1, 4, 3, 6), (0, 1, 1, 0), (3, 6, 6, 3), (6, 0, 0, 1)]
  | 23 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 3, 3, 3), (6, 6, 0, 1), (1, 0, 1, 6), (6, 6, 6, 5), (6, 1, 1, 0), (3, 6, 4, 4), (3, 4, 6, 4), (3, 6, 6, 2), (5, 1, 1, 6), (5, 4, 1, 2), (5, 1, 4, 2), (2, 3, 3, 5), (2, 1, 1, 3), (2, 1, 1, 5)]
  | 24 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 1, 1, 4), (6, 3, 0, 1), (3, 0, 5, 4), (2, 1, 1, 6), (3, 1, 1, 0), (4, 3, 6, 3), (5, 4, 2, 2), (5, 2, 2, 6), (2, 2, 2, 3), (1, 3, 1, 6), (3, 3, 2, 4), (4, 5, 5, 3), (6, 5, 5, 5), (6, 5, 5, 1)]
  | 25 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 4, 4, 5), (6, 4, 0, 1), (6, 0, 4, 1), (3, 2, 2, 2), (4, 1, 1, 0), (5, 5, 3, 2), (1, 2, 1, 6), (4, 4, 4, 2), (4, 3, 3, 6), (2, 1, 5, 5), (5, 2, 6, 2), (2, 1, 1, 5), (3, 1, 1, 6), (2, 3, 3, 5)]
  | 26 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 1, 1, 6), (6, 1, 0, 1), (4, 0, 3, 3), (3, 4, 4, 6), (1, 1, 1, 0), (1, 5, 1, 6), (1, 1, 5, 6), (6, 2, 2, 4), (1, 4, 4, 4), (6, 5, 3, 1), (1, 4, 2, 6), (6, 5, 5, 1), (3, 2, 2, 1), (4, 5, 5, 3)]
  | 27 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 1, 1, 0), (2, 1, 1, 5), (6, 0, 0, 1), (2, 3, 3, 5), (2, 3, 4, 2), (6, 5, 2, 6), (2, 1, 6, 2), (4, 5, 2, 4), (4, 5, 5, 3), (1, 1, 1, 6), (6, 5, 5, 1), (1, 6, 6, 6), (1, 6, 1, 1), (6, 6, 1, 6)]
  | 28 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 5, 1, 5), (4, 6, 0, 1), (3, 0, 3, 5), (1, 5, 1, 6), (6, 3, 1, 0), (3, 4, 4, 6), (0, 6, 2, 2), (1, 4, 4, 4), (2, 5, 1, 0), (2, 2, 0, 1), (1, 1, 5, 6), (3, 0, 1, 6), (2, 3, 3, 2), (6, 6, 6, 4), (4, 5, 2, 3), (6, 4, 1, 1), (1, 4, 3, 6), (2, 5, 6, 5), (4, 5, 5, 3), (3, 6, 6, 3), (4, 1, 1, 6), (6, 5, 5, 1)]
  | 29 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 6, 2, 3), (6, 6, 6, 5), (2, 3, 0, 1), (3, 6, 4, 4), (5, 0, 6, 3), (2, 3, 1, 0), (6, 5, 5, 1), (3, 4, 6, 4), (5, 5, 3, 2), (2, 3, 3, 5), (3, 5, 1, 0), (5, 0, 4, 6), (4, 5, 5, 3), (5, 1, 1, 6), (3, 2, 2, 2), (2, 1, 1, 5), (0, 4, 5, 6), (6, 6, 1, 6), (4, 2, 0, 1), (1, 2, 1, 6), (4, 3, 3, 6), (1, 6, 1, 1)]
  | 30 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 2, 6, 4), (1, 5, 1, 6), (4, 5, 0, 1), (3, 4, 4, 6), (3, 0, 6, 5), (4, 5, 1, 0), (4, 3, 6, 3), (1, 4, 4, 4), (2, 1, 1, 5), (5, 3, 1, 0), (1, 0, 3, 2), (2, 1, 1, 6), (1, 1, 5, 6), (2, 3, 3, 5), (0, 2, 3, 6), (5, 4, 2, 2), (2, 4, 0, 1), (2, 2, 2, 3), (1, 6, 1, 1), (4, 5, 5, 3), (6, 6, 1, 6), (6, 5, 5, 1)]
  | 31 => [(1, 0, 0, 1), (0, 6, 1, 0), (0, 3, 1, 6), (2, 5, 0, 1), (1, 0, 2, 2), (3, 4, 6, 4), (5, 5, 1, 0), (5, 1, 1, 6), (0, 4, 5, 3), (6, 6, 6, 5), (1, 3, 1, 0), (4, 1, 0, 1), (3, 6, 4, 4), (2, 0, 5, 1), (2, 5, 5, 6), (3, 6, 6, 3), (1, 4, 1, 6), (1, 4, 3, 6), (1, 1, 4, 6), (4, 5, 2, 3), (2, 1, 1, 5), (3, 1, 1, 1), (2, 3, 3, 2), (2, 3, 3, 5)]
  | 32 => [(1, 0, 0, 1), (0, 6, 1, 0), (3, 6, 3, 2), (1, 3, 6, 5), (2, 6, 3, 6), (5, 4, 2, 2), (5, 3, 6, 4), (2, 2, 2, 3), (4, 4, 1, 5), (2, 1, 1, 6), (4, 2, 1, 6), (6, 2, 4, 4), (4, 3, 6, 3), (1, 6, 3, 5), (2, 5, 5, 6), (4, 0, 0, 1), (1, 4, 1, 6), (0, 5, 1, 0), (1, 1, 4, 6), (0, 3, 1, 0), (6, 5, 5, 1), (3, 1, 1, 1), (2, 0, 0, 1), (4, 5, 5, 3)]
  | 33 => [(1, 0, 0, 1), (0, 6, 1, 0), (4, 2, 4, 6), (1, 5, 6, 3), (4, 6, 5, 6), (2, 4, 1, 6), (1, 4, 2, 3), (1, 6, 5, 3), (4, 3, 3, 6), (5, 1, 4, 4), (1, 2, 1, 6), (3, 3, 5, 1), (5, 5, 3, 2), (0, 5, 1, 0), (6, 4, 1, 1), (3, 2, 2, 2), (4, 0, 0, 1), (6, 6, 6, 4), (2, 0, 0, 1), (4, 1, 1, 6), (0, 3, 1, 0), (2, 5, 6, 5), (2, 1, 1, 5), (2, 3, 3, 5)]
  | _ => []

/-- Extra generators over `H` for `K 0 .. K 33` (at most 2 per subgroup). -/
def subGens (i : Fin 34) : List Mat4 :=
  match i.val with
  | 0 => []
  | 1 => [(0, 1, 1, 0)]
  | 2 => [(1, 6, 1, 1)]
  | 3 => [(1, 1, 1, 6)]
  | 4 => [(2, 1, 1, 5)]
  | 5 => [(6, 5, 5, 1)]
  | 6 => [(0, 3, 1, 0)]
  | 7 => [(1, 4, 1, 6)]
  | 8 => [(6, 6, 6, 4)]
  | 9 => [(4, 5, 2, 3)]
  | 10 => [(0, 1, 1, 0), (1, 6, 1, 1)]
  | 11 => [(1, 5, 1, 6)]
  | 12 => [(2, 2, 2, 3)]
  | 13 => [(6, 6, 6, 5)]
  | 14 => [(1, 2, 1, 6)]
  | 15 => [(1, 6, 1, 1), (2, 1, 1, 5)]
  | 16 => [(4, 5, 2, 4)]
  | 17 => [(0, 6, 2, 3)]
  | 18 => [(0, 3, 3, 1)]
  | 19 => [(0, 2, 6, 4)]
  | 20 => [(0, 1, 1, 2)]
  | 21 => [(0, 2, 1, 0)]
  | 22 => [(1, 4, 4, 1)]
  | 23 => [(0, 3, 3, 3)]
  | 24 => [(0, 1, 1, 4)]
  | 25 => [(0, 4, 4, 5)]
  | 26 => [(0, 1, 1, 6)]
  | 27 => [(0, 1, 1, 0), (2, 1, 1, 5)]
  | 28 => [(0, 5, 1, 5)]
  | 29 => [(0, 6, 2, 3), (6, 6, 6, 5)]
  | 30 => [(0, 2, 6, 4), (1, 5, 1, 6)]
  | 31 => [(0, 3, 1, 6)]
  | 32 => [(3, 6, 3, 2)]
  | 33 => [(4, 2, 4, 6)]
  | _ => []

def subSize (i : Fin 36) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 6
  | 7 => 6
  | 8 => 6
  | 9 => 6
  | 10 => 8
  | 11 => 8
  | 12 => 8
  | 13 => 8
  | 14 => 8
  | 15 => 8
  | 16 => 8
  | 17 => 12
  | 18 => 12
  | 19 => 12
  | 20 => 12
  | 21 => 12
  | 22 => 12
  | 23 => 16
  | 24 => 16
  | 25 => 16
  | 26 => 16
  | 27 => 16
  | 28 => 24
  | 29 => 24
  | 30 => 24
  | 31 => 24
  | 32 => 24
  | 33 => 24
  | 34 => 168
  | 35 => 336
  | _ => 0

def muVal (i : Fin 36) : ℤ :=
  match i.val with
  | 0 => -4
  | 1 => 2
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 0
  | 17 => 0
  | 18 => -1
  | 19 => 0
  | 20 => -1
  | 21 => -1
  | 22 => -1
  | 23 => -1
  | 24 => -1
  | 25 => -1
  | 26 => -1
  | 27 => -1
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => -1
  | 35 => 1
  | _ => 0

def inPSL36 (i : Fin 36) : Bool :=
  match i.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => true
  | 6 => true
  | 7 => true
  | 8 => true
  | 9 => true
  | 10 => false
  | 11 => true
  | 12 => true
  | 13 => true
  | 14 => true
  | 15 => true
  | 16 => false
  | 17 => true
  | 18 => false
  | 19 => true
  | 20 => false
  | 21 => false
  | 22 => false
  | 23 => false
  | 24 => false
  | 25 => false
  | 26 => false
  | 27 => false
  | 28 => true
  | 29 => true
  | 30 => true
  | 31 => true
  | 32 => true
  | 33 => true
  | 34 => true
  | 35 => false
  | _ => false

def numOrbs36 (i : Fin 36) : ℕ :=
  match i.val with
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | _ => 1

/-- Explicit orbit-ID map `P1 → ℕ` (bounded by `numOrbs36 i`) for each subgroup `i : Fin 36`. -/
def orbIdNat (i : Fin 36) (p : P1) : ℕ :=
  match i.val with
  | 0 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 2 | some 3 => 2 | some 4 => 3 | some 5 => 3 | some 6 => 1
  | 1 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 2 | some 3 => 2 | some 4 => 2 | some 5 => 2 | some 6 => 1
  | 2 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 1 | some 3 => 1 | some 4 => 1 | some 5 => 1 | some 6 => 0
  | 3 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 1 | some 3 => 1 | some 4 => 2 | some 5 => 2 | some 6 => 0
  | 4 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 0 | some 3 => 0 | some 4 => 1 | some 5 => 1 | some 6 => 1
  | 5 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 1 | some 3 => 1 | some 4 => 0 | some 5 => 0 | some 6 => 1
  | 6 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 1 | some 3 => 1 | some 4 => 1 | some 5 => 1 | some 6 => 1
  | 7 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 0 | some 3 => 0 | some 4 => 1 | some 5 => 1 | some 6 => 0
  | 8 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 1 | some 3 => 1 | some 4 => 0 | some 5 => 0 | some 6 => 0
  | 9 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 0 | some 3 => 0 | some 4 => 0 | some 5 => 0 | some 6 => 1
  | 10 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 1 | some 3 => 1 | some 4 => 1 | some 5 => 1 | some 6 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 0 | some 3 => 0 | some 4 => 1 | some 5 => 1 | some 6 => 1
  | 18 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 0 | some 3 => 0 | some 4 => 1 | some 5 => 1 | some 6 => 0
  | 19 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 1 | some 3 => 1 | some 4 => 0 | some 5 => 0 | some 6 => 1
  | 20 => match p with | none => 0 | some 0 => 0 | some 1 => 0 | some 2 => 1 | some 3 => 1 | some 4 => 0 | some 5 => 0 | some 6 => 0
  | 21 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 1 | some 3 => 1 | some 4 => 1 | some 5 => 1 | some 6 => 1
  | 22 => match p with | none => 0 | some 0 => 0 | some 1 => 1 | some 2 => 0 | some 3 => 0 | some 4 => 0 | some 5 => 0 | some 6 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | _ => 0

def s3Reps : List (Fin 34) := [⟨6, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩]

def s3ConjRep (i : Fin 34) : Fin 34 × Mat4 :=
  match i.val with
  | 6 => (⟨6, by decide⟩, (0, 1, 1, 0))
  | 7 => (⟨6, by decide⟩, (6, 5, 2, 6))
  | 8 => (⟨6, by decide⟩, (2, 1, 1, 5))
  | 9 => (⟨6, by decide⟩, (6, 6, 1, 6))
  | 17 => (⟨17, by decide⟩, (0, 6, 1, 0))
  | 18 => (⟨18, by decide⟩, (0, 6, 1, 0))
  | 19 => (⟨17, by decide⟩, (0, 1, 1, 0))
  | 20 => (⟨18, by decide⟩, (0, 1, 1, 0))
  | 21 => (⟨18, by decide⟩, (2, 1, 6, 2))
  | 22 => (⟨18, by decide⟩, (2, 1, 1, 5))
  | 28 => (⟨28, by decide⟩, (0, 6, 1, 0))
  | 29 => (⟨29, by decide⟩, (0, 6, 1, 0))
  | 30 => (⟨29, by decide⟩, (0, 1, 1, 0))
  | 31 => (⟨28, by decide⟩, (0, 1, 1, 0))
  | 32 => (⟨28, by decide⟩, (6, 6, 1, 6))
  | 33 => (⟨28, by decide⟩, (1, 1, 1, 6))
  | _ => (⟨0, by decide⟩, oneM)

def toPGL (u : Mat4) (hu : detM u ≠ 0) : PGL27 :=
  mkPGL u.1 u.2.1 u.2.2.1 u.2.2.2 hu

lemma detM_mul (u v : Mat4) : detM (mulM u v) = detM u * detM v := by
  simp only [detM, mulM]; ring

lemma detM_inv (u : Mat4) : detM (invM u) = detM u := by
  simp only [detM, invM]; ring

lemma detM_one : detM oneM ≠ 0 := by decide

lemma detM_hM : detM hM ≠ 0 := by decide

lemma toPGL_apply (u : Mat4) (hu : detM u ≠ 0) (p : P1) :
    (toPGL u hu : Equiv.Perm P1) p = mob u.1 u.2.1 u.2.2.1 u.2.2.2 p := rfl

lemma toPGL_one : toPGL oneM detM_one = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro p
  exact mob_one p

lemma toPGL_mul (u v : Mat4) (hu : detM u ≠ 0) (hv : detM v ≠ 0) :
    toPGL (mulM u v) (by rw [detM_mul]; exact mul_ne_zero hu hv) = toPGL u hu * toPGL v hv := by
  apply Subtype.ext; apply Equiv.ext; intro p
  exact mob_mul hu hv p

lemma toPGL_inv (u : Mat4) (hu : detM u ≠ 0) :
    toPGL (invM u) (by rw [detM_inv]; exact hu) = (toPGL u hu)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_left
  rw [← toPGL_mul]
  apply Subtype.ext; apply Equiv.ext; intro p
  have h1 : mulM (invM u) u = (detM u, 0, 0, detM u) := by
    simp only [mulM, invM, detM]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  change mob (mulM (invM u) u).1 (mulM (invM u) u).2.1 (mulM (invM u) u).2.2.1
      (mulM (invM u) u).2.2.2 p = p
  rw [h1]
  cases p with
  | none => simp [mob]
  | some x =>
    simp only [mob, zero_mul, zero_add, hu, ↓reduceIte, add_zero]
    congr 1; field_simp

lemma toPGL_eq_one_iff (u : Mat4) (hu : detM u ≠ 0) :
    toPGL u hu = 1 ↔ isIdM u = true := by
  rcases u with ⟨a, b, c, d⟩
  simp only [isIdM, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    have h0 : mob a b c d none = none :=
      congrArg (fun g : PGL27 => (g : Equiv.Perm P1) none) h
    have h1 : mob a b c d (some 0) = some 0 :=
      congrArg (fun g : PGL27 => (g : Equiv.Perm P1) (some 0)) h
    have h2 : mob a b c d (some 1) = some 1 :=
      congrArg (fun g : PGL27 => (g : Equiv.Perm P1) (some 1)) h
    have hc : c = 0 := by by_contra hcn; simp [mob, hcn] at h0
    subst hc
    have hd0 : d ≠ 0 := by intro hd'; subst hd'; exact hu (by simp [detM])
    have hb : b = 0 := by simp [mob, hd0] at h1; exact h1
    subst hb
    have had : a = d := by simp [mob, hd0] at h2; exact (div_eq_one_iff_eq hd0).mp h2
    exact ⟨⟨rfl, rfl⟩, had⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    have ha0 : a ≠ 0 := by intro h; subst h; exact hu (by simp [detM])
    apply Subtype.ext; apply Equiv.ext; intro p
    change mob a 0 0 a p = p
    cases p with
    | none => simp [mob]
    | some x =>
      simp only [mob, zero_mul, zero_add, ha0, ↓reduceIte, add_zero]
      congr 1; field_simp

lemma toPGL_scale (k : ZMod 7) (hk : k ≠ 0) (u : Mat4) (hu : detM u ≠ 0) :
    toPGL (k * u.1, k * u.2.1, k * u.2.2.1, k * u.2.2.2)
      (by simp only [detM]; have : k * u.1 * (k * u.2.2.2) - k * u.2.1 * (k * u.2.2.1) =
          k * k * detM u := by simp only [detM]; ring
          rw [this]; exact mul_ne_zero (mul_ne_zero hk hk) hu) = toPGL u hu := by
  have hku : (k * u.1, k * u.2.1, k * u.2.2.1, k * u.2.2.2) = mulM (k, 0, 0, k) u := by
    simp only [mulM]; refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  have hk_det : detM (k, 0, 0, k) ≠ 0 := by simp [detM, mul_ne_zero hk hk]
  have h1 : toPGL (k, 0, 0, k) hk_det = 1 :=
    (toPGL_eq_one_iff (k, 0, 0, k) hk_det).mpr (by simp [isIdM])
  have h2 := toPGL_mul (k, 0, 0, k) u hk_det hu
  rw [h1, one_mul] at h2
  rw [← h2]
  congr 1

lemma toPGL_eq_iff (u v : Mat4) (hu : detM u ≠ 0) (hv : detM v ≠ 0) :
    toPGL u hu = toPGL v hv ↔ eqM u v = true := by
  constructor
  · intro heq
    have hv' : detM (invM v) ≠ 0 := by rw [detM_inv]; exact hv
    have h1 : toPGL (mulM u (invM v)) (by rw [detM_mul]; exact mul_ne_zero hu hv') = 1 := by
      rw [toPGL_mul u (invM v) hu hv', toPGL_inv v hv, heq, mul_inv_cancel]
    have hid := (toPGL_eq_one_iff _ _).mp h1
    rcases u with ⟨a₁, b₁, c₁, d₁⟩
    rcases v with ⟨a₂, b₂, c₂, d₂⟩
    simp only [isIdM, mulM, invM, Bool.and_eq_true, beq_iff_eq] at hid
    rcases hid with ⟨⟨h12, h21⟩, hdiag⟩
    let s : ZMod 7 := a₁ * d₂ - b₁ * c₂
    have hmul : mulM (mulM (a₁, b₁, c₁, d₁) (invM (a₂, b₂, c₂, d₂))) (a₂, b₂, c₂, d₂) =
        (s * a₂, s * b₂, s * c₂, s * d₂) := by
      simp only [mulM, invM, s]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · linear_combination c₂ * h12
      · linear_combination d₂ * h12
      · linear_combination a₂ * h21 + c₂ * (-hdiag)
      · linear_combination b₂ * h21 + d₂ * (-hdiag)
    have hmul2 : mulM (mulM (a₁, b₁, c₁, d₁) (invM (a₂, b₂, c₂, d₂))) (a₂, b₂, c₂, d₂) =
        (detM (a₂, b₂, c₂, d₂) * a₁, detM (a₂, b₂, c₂, d₂) * b₁,
         detM (a₂, b₂, c₂, d₂) * c₁, detM (a₂, b₂, c₂, d₂) * d₁) := by
      simp only [mulM, invM, detM]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    rw [hmul2] at hmul
    have ha : detM (a₂, b₂, c₂, d₂) * a₁ = s * a₂ := congrArg Prod.fst hmul
    have hb : detM (a₂, b₂, c₂, d₂) * b₁ = s * b₂ := congrArg (fun x => x.2.1) hmul
    have hc : detM (a₂, b₂, c₂, d₂) * c₁ = s * c₂ := congrArg (fun x => x.2.2.1) hmul
    have hd : detM (a₂, b₂, c₂, d₂) * d₁ = s * d₂ := congrArg (fun x => x.2.2.2) hmul
    have hcancel : ∀ x y : ZMod 7, detM (a₂, b₂, c₂, d₂) * x = detM (a₂, b₂, c₂, d₂) * y → x = y :=
      fun x y h => mul_left_cancel₀ hv h
    simp only [eqM, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> apply hcancel
    · linear_combination b₂ * ha - a₂ * hb
    · linear_combination c₂ * ha - a₂ * hc
    · linear_combination d₂ * ha - a₂ * hd
    · linear_combination c₂ * hb - b₂ * hc
    · linear_combination d₂ * hb - b₂ * hd
    · linear_combination d₂ * hc - c₂ * hd
  · intro heqm
    rcases u with ⟨a₁, b₁, c₁, d₁⟩
    rcases v with ⟨a₂, b₂, c₂, d₂⟩
    simp only [eqM, Bool.and_eq_true, beq_iff_eq] at heqm
    rcases heqm with ⟨⟨⟨⟨⟨m12, m13⟩, m14⟩, m23⟩, m24⟩, m34⟩
    by_cases ha2 : a₂ ≠ 0
    · let k : ZMod 7 := a₁ / a₂
      have hu_eq : (a₁, b₁, c₁, d₁) = (k * a₂, k * b₂, k * c₂, k * d₂) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp only [k]; field_simp
        · simp only [k]; field_simp; linear_combination -m12
        · simp only [k]; field_simp; linear_combination -m13
        · simp only [k]; field_simp; linear_combination -m14
      have hk : k ≠ 0 := by
        intro hk0
        rw [hk0] at hu_eq
        simp only [zero_mul] at hu_eq
        rw [hu_eq] at hu
        exact hu (by simp [detM])
      have hsc := toPGL_scale k hk (a₂, b₂, c₂, d₂) hv
      rw [← hsc]
      congr 1
    · push Not at ha2
      have hb2 : b₂ ≠ 0 := by
        intro hb2'
        rw [ha2, hb2'] at hv
        exact hv (by simp [detM])
      let k : ZMod 7 := b₁ / b₂
      have hu_eq : (a₁, b₁, c₁, d₁) = (k * a₂, k * b₂, k * c₂, k * d₂) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp only [k]; field_simp; linear_combination m12
        · simp only [k]; field_simp
        · simp only [k]; field_simp; linear_combination -m23
        · simp only [k]; field_simp; linear_combination -m24
      have hk : k ≠ 0 := by
        intro hk0
        rw [hk0] at hu_eq
        simp only [zero_mul] at hu_eq
        rw [hu_eq] at hu
        exact hu (by simp [detM])
      have hsc := toPGL_scale k hk (a₂, b₂, c₂, d₂) hv
      rw [← hsc]
      congr 1

def powM (u : Mat4) : ℕ → Mat4
  | 0 => oneM
  | n + 1 => mulM (powM u n) u

lemma detM_pow (u : Mat4) (n : ℕ) : detM (powM u n) = detM u ^ n := by
  induction n with
  | zero => simp [powM, oneM, detM]
  | succ n ih => rw [powM, detM_mul, ih, pow_succ]

lemma toPGL_pow (u : Mat4) (hu : detM u ≠ 0) (n : ℕ) :
    toPGL (powM u n) (by rw [detM_pow]; exact pow_ne_zero n hu) = (toPGL u hu) ^ n := by
  induction n with
  | zero => simp [powM, toPGL_one]
  | succ n ih =>
    have h1 : toPGL (mulM (powM u n) u)
        (by rw [detM_mul, detM_pow]; exact mul_ne_zero (pow_ne_zero n hu) hu) =
        toPGL (powM u n) (by rw [detM_pow]; exact pow_ne_zero n hu) * toPGL u hu :=
      toPGL_mul (powM u n) u (by rw [detM_pow]; exact pow_ne_zero n hu) hu
    calc
      toPGL (powM u (n + 1)) (by rw [detM_pow]; exact pow_ne_zero (n + 1) hu)
          = toPGL (mulM (powM u n) u)
              (by rw [detM_mul, detM_pow]; exact mul_ne_zero (pow_ne_zero n hu) hu) := rfl
      _ = toPGL (powM u n) (by rw [detM_pow]; exact pow_ne_zero n hu) * toPGL u hu := h1
      _ = (toPGL u hu) ^ n * toPGL u hu := by rw [ih]
      _ = (toPGL u hu) ^ (n + 1) := by rw [pow_succ]

-- Matrix linear combination `s • u + r • I` for Cayley-Hamilton
def linCombM (s r : ZMod 7) (u : Mat4) : Mat4 :=
  (s * u.1 + r, s * u.2.1, s * u.2.2.1, s * u.2.2.2 + r)

lemma linCombM_eq {s₁ s₂ r₁ r₂ : ZMod 7} {u : Mat4} (hs : s₁ = s₂) (hr : r₁ = r₂) :
    linCombM s₁ r₁ u = linCombM s₂ r₂ u := by
  subst hs; subst hr; rfl

lemma mulM_linCombM (s r : ZMod 7) (u : Mat4) :
    mulM (linCombM s r u) u = linCombM (s * (u.1 + u.2.2.2) + r) (-s * detM u) u := by
  rcases u with ⟨a, b, c, d⟩
  simp only [mulM, linCombM, detM]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

lemma powM_linComb (u : Mat4) :
    ∀ k : ℕ, ∃ r : ZMod 7,
      (k = 3 → powM u 3 = linCombM ((u.1 + u.2.2.2) ^ 2 - detM u) r u) ∧
      (k = 7 → powM u 7 = linCombM (((u.1 - u.2.2.2) ^ 2 + 4 * u.2.1 * u.2.2.1) ^ 3) r u) := by
  intro k
  set t : ZMod 7 := u.1 + u.2.2.2
  set D : ZMod 7 := detM u
  have hp1 : powM u 1 = linCombM 1 0 u := by
    rcases u with ⟨a, b, c, d⟩; simp [powM, mulM, oneM, linCombM]
  have hp2 : powM u 2 = linCombM t (-D) u := by
    rw [powM, hp1, mulM_linCombM]; exact linCombM_eq (by ring) (by ring)
  have hp3 : powM u 3 = linCombM (t ^ 2 - D) (-t * D) u := by
    rw [powM, hp2, mulM_linCombM]; exact linCombM_eq (by ring) (by ring)
  have hp4 : powM u 4 = linCombM (t ^ 3 - 2 * t * D) (D ^ 2 - t ^ 2 * D) u := by
    rw [powM, hp3, mulM_linCombM]; exact linCombM_eq (by ring) (by ring)
  have hp5 : powM u 5 = linCombM (t ^ 4 - 3 * t ^ 2 * D + D ^ 2) (-t ^ 3 * D + 2 * t * D ^ 2) u := by
    rw [powM, hp4, mulM_linCombM]; exact linCombM_eq (by ring) (by ring)
  have hp6 : powM u 6 = linCombM (t ^ 5 - 4 * t ^ 3 * D + 3 * t * D ^ 2)
      (-t ^ 4 * D + 3 * t ^ 2 * D ^ 2 - D ^ 3) u := by
    rw [powM, hp5, mulM_linCombM]; exact linCombM_eq (by ring) (by ring)
  have hp7 : powM u 7 = linCombM (t ^ 6 - 5 * t ^ 4 * D + 6 * t ^ 2 * D ^ 2 - D ^ 3)
      (-t ^ 5 * D + 4 * t ^ 3 * D ^ 2 - 3 * t * D ^ 3) u := by
    rw [powM, hp6, mulM_linCombM]; exact linCombM_eq (by ring) (by ring)
  have hmod7 : t ^ 6 - 5 * t ^ 4 * D + 6 * t ^ 2 * D ^ 2 - D ^ 3 =
      ((u.1 - u.2.2.2) ^ 2 + 4 * u.2.1 * u.2.2.1) ^ 3 := by
    have hΔ : (u.1 - u.2.2.2) ^ 2 + 4 * u.2.1 * u.2.2.1 = t ^ 2 - 4 * D := by
      simp only [t, D, detM]; ring
    rw [hΔ]
    have h7 : (7 : ZMod 7) = 0 := by decide
    have hdiff : (t ^ 6 - 5 * t ^ 4 * D + 6 * t ^ 2 * D ^ 2 - D ^ 3) - (t ^ 2 - 4 * D) ^ 3 =
        7 * (t ^ 4 * D - 6 * t ^ 2 * D ^ 2 + 9 * D ^ 3) := by ring
    rw [h7, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  by_cases hk3 : k = 3
  · exact ⟨-t * D, fun _ => hp3, fun h => by omega⟩
  · exact ⟨-t ^ 5 * D + 4 * t ^ 3 * D ^ 2 - 3 * t * D ^ 3, fun h => False.elim (hk3 h),
      fun _ => by rw [hp7, hmod7]⟩

lemma isIdM_linCombM (s r : ZMod 7) (u : Mat4) (hnot : isIdM u = false) :
    isIdM (linCombM s r u) = true ↔ s = 0 := by
  rcases u with ⟨a, b, c, d⟩
  simp only [isIdM, linCombM, Bool.and_eq_true, Bool.and_eq_false_iff, beq_iff_eq,
    beq_eq_false_iff_ne] at hnot ⊢
  constructor
  · rintro ⟨⟨hb, hc⟩, had⟩
    by_contra hs
    have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_left hs
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_left hs
    have had0 : a = d := by
      have : s * (a - d) = 0 := by linear_combination had
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs)
    rcases hnot with (h1 | h1) | h1
    · exact h1 hb0
    · exact h1 hc0
    · exact h1 had0
  · rintro rfl; simp

lemma ord3_iff (u : Mat4) (hu : detM u ≠ 0) :
    ((toPGL u hu) ^ 3 = 1 ∧ toPGL u hu ≠ 1) ↔ isOrd3M u = true := by
  rw [← toPGL_pow u hu 3, toPGL_eq_one_iff, ne_eq, toPGL_eq_one_iff]
  obtain ⟨r, hr3, _⟩ := powM_linComb u 3
  rw [hr3 rfl]
  simp only [isOrd3M, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h2f : isIdM u = false := Bool.eq_false_iff.mpr h2
    have hs := (isIdM_linCombM _ r u h2f).mp h1
    exact ⟨h2f, sub_eq_zero.mp hs⟩
  · rintro ⟨h2f, hsq⟩
    have h2 : ¬ isIdM u = true := by rw [h2f]; decide
    exact ⟨(isIdM_linCombM _ r u h2f).mpr (sub_eq_zero.mpr hsq), h2⟩

lemma ord7_iff (u : Mat4) (hu : detM u ≠ 0) :
    ((toPGL u hu) ^ 7 = 1 ∧ toPGL u hu ≠ 1) ↔ isOrd7M u = true := by
  rw [← toPGL_pow u hu 7, toPGL_eq_one_iff, ne_eq, toPGL_eq_one_iff]
  obtain ⟨r, _, hr7⟩ := powM_linComb u 7
  rw [hr7 rfl]
  simp only [isOrd7M, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h2f : isIdM u = false := Bool.eq_false_iff.mpr h2
    have hs := (isIdM_linCombM _ r u h2f).mp h1
    exact ⟨h2f, eq_zero_of_pow_eq_zero hs⟩
  · rintro ⟨h2f, h0⟩
    have h2 : ¬ isIdM u = true := by rw [h2f]; decide
    exact ⟨(isIdM_linCombM _ r u h2f).mpr (by rw [h0]; simp), h2⟩

lemma orderOf_eq_three_of_isOrd3M (u : Mat4) (hu : detM u ≠ 0) (h : isOrd3M u = true) :
    orderOf (toPGL u hu) = 3 := by
  have ⟨h3, hne⟩ := (ord3_iff u hu).mpr h
  exact orderOf_eq_prime h3 hne

lemma orderOf_eq_seven_of_isOrd7M (u : Mat4) (hu : detM u ≠ 0) (h : isOrd7M u = true) :
    orderOf (toPGL u hu) = 7 := by
  have ⟨h7, hne⟩ := (ord7_iff u hu).mpr h
  exact orderOf_eq_prime h7 hne

-- ===================== DIVISION-FREE MÖBIUS EVALUATION =====================

def mobEq (u : Mat4) : P1 → P1 → Bool
  | none, none => u.2.2.1 == 0
  | none, some y => u.2.2.1 != 0 && u.1 == u.2.2.1 * y
  | some x, none => u.2.2.1 * x + u.2.2.2 == 0
  | some x, some y => u.2.2.1 * x + u.2.2.2 != 0 && u.1 * x + u.2.1 == (u.2.2.1 * x + u.2.2.2) * y

lemma mobEq_iff (u : Mat4) (x y : P1) :
    mobEq u x y = true ↔ mob u.1 u.2.1 u.2.2.1 u.2.2.2 x = y := by
  rcases u with ⟨a, b, c, d⟩
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [mobEq, mob, beq_iff_eq]
      by_cases hc : c = 0 <;> simp [hc]
    | some y =>
      simp only [mobEq, mob, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte, Option.some.injEq, ne_eq, not_false_eq_true, true_and]
        rw [div_eq_iff hc, mul_comm]
  | some x =>
    cases y with
    | none =>
      simp only [mobEq, mob, beq_iff_eq]
      by_cases hcd : c * x + d = 0 <;> simp [hcd]
    | some y =>
      simp only [mobEq, mob, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      by_cases hcd : c * x + d = 0
      · simp [hcd]
      · simp only [hcd, ↓reduceIte, Option.some.injEq, ne_eq, not_false_eq_true, true_and]
        rw [div_eq_iff hcd]
        constructor <;> intro h <;> linear_combination h

-- ===================== SIGN = LEGENDRE SYMBOL OF DET (VIA BRUHAT) =====================

lemma signHom_T (b : ZMod 7) :
    signHom (toPGL (1, b, 0, 1) (by simp [detM])) = 1 := by
  by_cases hb : b = 0
  · subst hb
    have h1 : toPGL (1, 0, 0, 1) (by simp [detM]) = 1 := toPGL_one
    rw [h1, map_one]
  · have hpow : (toPGL (1, b, 0, 1) (by simp [detM])) ^ 7 = 1 := by
      refine ((ord7_iff (1, b, 0, 1) (by simp [detM])).mpr ?_).1
      simp [isOrd7M, isIdM, hb]
    have hs7 : (signHom (toPGL (1, b, 0, 1) (by simp [detM]))) ^ 7 = 1 := by
      rw [← map_pow, hpow, map_one]
    rcases Int.units_eq_one_or (signHom (toPGL (1, b, 0, 1) (by simp [detM]))) with h | h
    · exact h
    · rw [h] at hs7
      have : (-1 : ℤˣ) ^ 7 ≠ 1 := by decide
      exact False.elim (this hs7)

lemma signHom_S : signHom (toPGL (0, -1, 1, 0) (by decide)) = 1 := by
  let s : Equiv.Perm P1 := (toPGL (0, -1, 1, 0) (by decide) : Equiv.Perm P1)
  have hs_eq : s =
      Equiv.swap (none : P1) (some 0) * Equiv.swap (some 1) (some 6) *
      Equiv.swap (some 2) (some 3) * Equiv.swap (some 4) (some 5) := by
    apply Equiv.ext; intro p
    change mob 0 (-1) 1 0 p = _
    rw [← mobEq_iff (0, -1, 1, 0)]
    cases p with
    | none => decide
    | some x => fin_cases x <;> decide
  change Equiv.Perm.sign s = 1
  rw [hs_eq, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

lemma signHom_D (a : ZMod 7) (ha : a ≠ 0) :
    signHom (toPGL (a, 0, 0, 1) (by simp [detM, ha])) = if isSq7 a then 1 else -1 := by
  let d3 : PGL27 := toPGL (3, 0, 0, 1) (by decide)
  have hd3_sign : signHom d3 = -1 := by
    let p3 : Equiv.Perm P1 := (d3 : Equiv.Perm P1)
    have hp3 : p3 =
        Equiv.swap (some 1 : P1) (some 5) * Equiv.swap (some 1) (some 4) *
        Equiv.swap (some 1) (some 6) * Equiv.swap (some 1) (some 2) *
        Equiv.swap (some 1) (some 3) := by
      apply Equiv.ext; intro p
      change mob 3 0 0 1 p = _
      rw [← mobEq_iff (3, 0, 0, 1)]
      cases p with
      | none => decide
      | some x => fin_cases x <;> decide
    change Equiv.Perm.sign p3 = -1
    rw [hp3, map_mul, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  have hpow : ∀ n : ℕ,
      toPGL ((3 : ZMod 7) ^ n, 0, 0, 1)
        (by simp only [detM, mul_one, zero_mul, sub_zero]; exact pow_ne_zero n (by decide)) = d3 ^ n := by
    intro n
    induction n with
    | zero => exact toPGL_one
    | succ n ih =>
      have hdn : detM ((3 : ZMod 7) ^ n, 0, 0, 1) ≠ 0 := by
        simp only [detM, mul_one, zero_mul, sub_zero]; exact pow_ne_zero n (by decide)
      have hmul := toPGL_mul ((3 : ZMod 7) ^ n, 0, 0, 1) (3, 0, 0, 1) hdn (by decide)
      have hm : mulM ((3 : ZMod 7) ^ n, 0, 0, 1) (3, 0, 0, 1) = ((3 : ZMod 7) ^ (n + 1), 0, 0, 1) := by
        simp [mulM, pow_succ]
      calc
        toPGL ((3 : ZMod 7) ^ (n + 1), 0, 0, 1) _
            = toPGL (mulM ((3 : ZMod 7) ^ n, 0, 0, 1) (3, 0, 0, 1))
                (by rw [detM_mul]; exact mul_ne_zero hdn (by decide)) := by congr 1; exact hm.symm
        _ = toPGL ((3 : ZMod 7) ^ n, 0, 0, 1) hdn * d3 := hmul
        _ = d3 ^ n * d3 := by rw [ih]
        _ = d3 ^ (n + 1) := by rw [pow_succ]
  have hex : ∃ n : Fin 6, a = (3 : ZMod 7) ^ n.val ∧ isSq7 a = (n.val % 2 == 0) := by
    revert a ha; decide
  obtain ⟨n, rfl, hsq⟩ := hex
  rw [hpow n.val, map_pow, hd3_sign, hsq]
  fin_cases n <;> decide

lemma isSq7_mul_sq (x y : ZMod 7) (hy : y ≠ 0) : isSq7 (x * (y * y)) = isSq7 x := by
  revert x y; decide

lemma isSq7_div_sq (x y : ZMod 7) (hy : y ≠ 0) : isSq7 (x / (y * y)) = isSq7 x := by
  have hx : x = (x / (y * y)) * (y * y) := by field_simp
  conv_rhs => rw [hx]
  exact (isSq7_mul_sq (x / (y * y)) y hy).symm

lemma signHom_toPGL (u : Mat4) (hu : detM u ≠ 0) :
    signHom (toPGL u hu) = if isSq7 (detM u) then 1 else -1 := by
  rcases u with ⟨a, b, c, d⟩
  by_cases hc : c = 0
  · subst hc
    have hd0 : d ≠ 0 := by intro h; subst h; exact hu (by simp [detM])
    have ha0 : a ≠ 0 := by intro h; subst h; exact hu (by simp [detM])
    have hfact : (a, b, 0, d) =
        (d * (mulM (1, b / d, 0, 1) (a / d, 0, 0, 1)).1,
         d * (mulM (1, b / d, 0, 1) (a / d, 0, 0, 1)).2.1,
         d * (mulM (1, b / d, 0, 1) (a / d, 0, 0, 1)).2.2.1,
         d * (mulM (1, b / d, 0, 1) (a / d, 0, 0, 1)).2.2.2) := by
      simp only [mulM]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by ring) (by ring)))
      · field_simp; ring
      · field_simp; ring
    have h1 := toPGL_scale d hd0 (mulM (1, b / d, 0, 1) (a / d, 0, 0, 1))
      (by rw [detM_mul]; simp [detM, div_ne_zero ha0 hd0])
    have heq : toPGL (a, b, 0, d) hu =
        toPGL (1, b / d, 0, 1) (by simp [detM]) * toPGL (a / d, 0, 0, 1) (by simp [detM, div_ne_zero ha0 hd0]) := by
      rw [← toPGL_mul, ← h1]
      congr 1
    rw [heq, map_mul, signHom_T, one_mul, signHom_D (a / d) (div_ne_zero ha0 hd0)]
    have hsq : isSq7 (a / d) = isSq7 (detM (a, b, 0, d)) := by
      have : detM (a, b, 0, d) = (a / d) * (d * d) := by simp only [detM]; field_simp; ring
      rw [this, isSq7_mul_sq _ d hd0]
    rw [hsq]
  · let D0 := detM (a, b, c, d)
    have hD0 : D0 ≠ 0 := hu
    let r : ZMod 7 := D0 / (c * c)
    have hr : r ≠ 0 := div_ne_zero hD0 (mul_ne_zero hc hc)
    let m1 : Mat4 := (1, a / c, 0, 1)
    let m2 : Mat4 := (r, 0, 0, 1)
    let m3 : Mat4 := (0, -1, 1, 0)
    let m4 : Mat4 := (1, d / c, 0, 1)
    let prodM : Mat4 := mulM (mulM (mulM m1 m2) m3) m4
    have hm1 : detM m1 ≠ 0 := by simp [m1, detM]
    have hm2 : detM m2 ≠ 0 := by simp [m2, detM, hr]
    have hm3 : detM m3 ≠ 0 := by decide
    have hm4 : detM m4 ≠ 0 := by simp [m4, detM]
    have hprod_det : detM prodM ≠ 0 := by
      simp only [prodM, detM_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm1 hm2) hm3) hm4
    have hfact : (a, b, c, d) =
        (c * prodM.1, c * prodM.2.1, c * prodM.2.2.1, c * prodM.2.2.2) := by
      simp only [prodM, mulM, m1, m2, m3, m4, r, D0, detM]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · field_simp; ring
      · field_simp; ring
      · ring
      · field_simp; ring
    have h1 := toPGL_scale c hc prodM hprod_det
    have heq : toPGL (a, b, c, d) hu =
        toPGL m1 hm1 * toPGL m2 hm2 * toPGL m3 hm3 * toPGL m4 hm4 := by
      rw [← toPGL_mul, ← toPGL_mul, ← toPGL_mul, ← h1]
      congr 1
    rw [heq, map_mul, map_mul, map_mul, signHom_T, signHom_D r hr, signHom_S, signHom_T]
    simp only [one_mul, mul_one]
    have hsq : isSq7 r = isSq7 (detM (a, b, c, d)) := isSq7_div_sq _ c hc
    rw [hsq]

lemma signHom_eq_one_iff_isSq7 (u : Mat4) (hu : detM u ≠ 0) :
    signHom (toPGL u hu) = 1 ↔ isSq7 (detM u) = true := by
  rw [signHom_toPGL u hu]
  cases isSq7 (detM u) <;> simp

lemma pgl_psl_index : PSL27.index = 2 := by
  have hsurj : Function.Surjective signHom := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨toPGL (3, 0, 0, 1) (by decide), by rw [signHom_toPGL]; decide⟩
  have hcard : Nat.card (PGL27 ⧸ PSL27) = 2 := by
    change Nat.card (PGL27 ⧸ signHom.ker) = 2
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective signHom hsurj).toEquiv,
      Nat.card_eq_fintype_card]
    decide
  rw [Subgroup.index_eq_card, hcard]

lemma card_psl27 : Nat.card PSL27 = 168 := by
  have h := Subgroup.card_mul_index PSL27
  rw [card_pgl27, pgl_psl_index] at h
  omega

-- ===================== SUBGROUP H AND THE 36 SUBGROUPS K 0..35 =====================

def hG : PGL27 := toPGL hM detM_hM

def H : Subgroup PGL27 := Subgroup.zpowers hG

lemma hG_sq : hG * hG = 1 := by
  rw [hG, ← toPGL_mul, toPGL_eq_one_iff]; decide

lemma hG_inv : hG⁻¹ = hG := by
  apply inv_eq_of_mul_eq_one_left; exact hG_sq

lemma hG_ne_one : hG ≠ 1 := by
  rw [hG, ne_eq, toPGL_eq_one_iff]; decide

lemma hG_mem_PSL27 : hG ∈ PSL27 := by
  change signHom hG = 1
  rw [hG, signHom_eq_one_iff_isSq7]; decide

lemma H_le_iff (L : Subgroup PGL27) : H ≤ L ↔ hG ∈ L := by
  simp [H, Subgroup.zpowers_le]

-- Division-free list membership, distinctness, and BFS validation
def memMatList (L : List Mat4) (u : Mat4) : Bool :=
  L.any (fun v => eqM v u)

def nodupM : List Mat4 → Bool
  | [] => true
  | u :: rest => rest.all (fun v => !eqM u v) && nodupM rest

lemma nodupM_get_eq : ∀ (L : List Mat4), nodupM L = true →
    ∀ (i j : Fin L.length), eqM (L.get i) (L.get j) = true → i = j := by
  intro L
  induction L with
  | nil => intro _ i; exact Fin.elim0 i
  | cons u rest ih =>
    intro hnd i j heq
    simp only [nodupM, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        have hfalse := hnd.1 (rest.get j') (List.get_mem rest j')
        have heq' : eqM u (rest.get j') = true := heq
        rw [heq'] at hfalse; cases hfalse
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hfalse := hnd.1 (rest.get i') (List.get_mem rest i')
        have heq' : eqM (rest.get i') u = true := heq
        have hsym : eqM u (rest.get i') = true := by
          simp only [eqM, Bool.and_eq_true, beq_iff_eq] at heq' ⊢
          rcases heq' with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          exact ⟨⟨⟨⟨⟨by linear_combination -h1, by linear_combination -h2⟩,
            by linear_combination -h3⟩, by linear_combination -h4⟩,
            by linear_combination -h5⟩, by linear_combination -h6⟩
        rw [hsym] at hfalse; cases hfalse
      | succ j' =>
        exact congrArg Fin.succ (ih hnd.2 i' j' heq)

def bfsStepOk (pref : List Mat4) (gens : List Mat4) (u : Mat4) : Bool :=
  eqM u oneM || pref.any (fun p => gens.any (fun s => detM p != 0 && detM s != 0 && eqM (mulM p s) u))

def bfsValidAux (pref : List Mat4) (gens : List Mat4) : List Mat4 → Bool
  | [] => true
  | u :: rest => bfsStepOk pref gens u && bfsValidAux (u :: pref) gens rest

def allBfsValid : Bool :=
  (List.finRange 34).all fun i => bfsValidAux [] (hM :: subGens i) (subMats i)

lemma allBfsValid_true : allBfsValid = true := by decide

-- Closure under generators `hM :: subGens i` + BFS generation implies full subgroup closure!
def subMatsValid : Bool :=
  (List.finRange 34).all fun i =>
    let L := subMats i
    let G := subGens i
    L.all (fun u => detM u != 0) &&
    G.all (fun u => detM u != 0) &&
    memMatList L oneM &&
    memMatList L hM &&
    L.all (fun u => (hM :: G).all (fun s => memMatList L (mulM u s))) &&
    L.all (fun u => memMatList L (invM u)) &&
    nodupM L &&
    (L.length == subSize ⟨i.val, by omega⟩)

lemma subMatsValid_true : subMatsValid = true := by decide

lemma subMats_det_ne_zero (i : Fin 34) (u : Mat4) (hu : u ∈ subMats i) : detM u ≠ 0 := by
  have hv := subMatsValid_true
  simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hv
  exact (hv i (List.mem_finRange i)).1.1.1.1.1.1.1 u hu

lemma subGens_det_ne_zero (i : Fin 34) (u : Mat4) (hu : u ∈ subGens i) : detM u ≠ 0 := by
  have hv := subMatsValid_true
  simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hv
  exact (hv i (List.mem_finRange i)).1.1.1.1.1.1.2 u hu

-- Generic BFS induction on any predicate `P : PGL27 → Prop` closed under right-multiplication by `gens`!
lemma bfsValidAux_ind {P : PGL27 → Prop} {gens : List Mat4}
    (h1 : P 1)
    (hstep : ∀ x, P x → ∀ s ∈ gens, ∀ hs, P (x * toPGL s hs)) :
    ∀ (pref rest : List Mat4),
      (∀ p ∈ pref, ∀ hp, P (toPGL p hp)) →
      bfsValidAux pref gens rest = true →
      ∀ u ∈ rest, ∀ hu, P (toPGL u hu) := by
  intro pref rest
  induction rest generalizing pref with
  | nil => intro _ _ _ hu; cases hu
  | cons u rest ih =>
    intro hpref hval x hx hxdet
    simp only [bfsValidAux, Bool.and_eq_true] at hval
    have hu_in : ∀ hu, P (toPGL u hu) := by
      intro hu
      have hst := hval.1
      simp only [bfsStepOk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hst
      rcases hst with hid | ⟨p, hp, s, hs, ⟨hdp, hds⟩, heq⟩
      · have : toPGL u hu = 1 := by
          rw [← toPGL_one]; exact (toPGL_eq_iff u oneM hu detM_one).mpr hid
        rw [this]; exact h1
      · have hprod : toPGL (mulM p s) (by rw [detM_mul]; exact mul_ne_zero hdp hds) = toPGL u hu :=
          (toPGL_eq_iff _ _ _ _).mpr heq
        rw [← hprod, toPGL_mul p s hdp hds]
        exact hstep (toPGL p hdp) (hpref p hp hdp) s hs hds
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu_in hxdet
    · exact ih (u :: pref) (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hu_in
        · exact hpref y hy') hval.2 x hx' hxdet

def subK (i : Fin 34) : Subgroup PGL27 where
  carrier := { g : PGL27 | ∃ u, ∃ hu : u ∈ subMats i, toPGL u (subMats_det_ne_zero i u hu) = g }
  one_mem' := by
    have hv := subMatsValid_true
    simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true] at hv
    have h1 := (hv i (List.mem_finRange i)).1.1.1.1.1.2
    simp only [memMatList, List.any_eq_true] at h1
    obtain ⟨u, hu, heq⟩ := h1
    refine ⟨u, hu, ?_⟩
    rw [← toPGL_one]
    exact (toPGL_eq_iff u oneM (subMats_det_ne_zero i u hu) detM_one).mpr heq
  mul_mem' {a b} ha hb := by
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have hdu := subMats_det_ne_zero i u hu
    have hdv := subMats_det_ne_zero i v hv
    let P : PGL27 → Prop := fun x =>
      ∃ w, ∃ hw : w ∈ subMats i, toPGL w (subMats_det_ne_zero i w hw) = toPGL u hdu * x
    have hP1 : P 1 := ⟨u, hu, by rw [mul_one]⟩
    have hPstep : ∀ x, P x → ∀ s ∈ hM :: subGens i, ∀ hs, P (x * toPGL s hs) := by
      rintro x ⟨w, hw, hwx⟩ s hs hds
      have hval := subMatsValid_true
      simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true] at hval
      have hcl := (hval i (List.mem_finRange i)).1.1.1.2 w hw s hs
      simp only [memMatList, List.any_eq_true] at hcl
      obtain ⟨w', hw', heq⟩ := hcl
      refine ⟨w', hw', ?_⟩
      rw [← mul_assoc, ← hwx, ← toPGL_mul w s (subMats_det_ne_zero i w hw) hds]
      exact (toPGL_eq_iff w' (mulM w s) (subMats_det_ne_zero i w' hw')
        (by rw [detM_mul]; exact mul_ne_zero (subMats_det_ne_zero i w hw) hds)).mpr heq
    have hall := allBfsValid_true
    simp only [allBfsValid, List.all_eq_true] at hall
    exact bfsValidAux_ind hP1 hPstep [] (subMats i) (fun _ h => by cases h)
      (hall i (List.mem_finRange i)) v hv hdv
  inv_mem' {a} ha := by
    obtain ⟨u, hu, rfl⟩ := ha
    have hdu := subMats_det_ne_zero i u hu
    have hval := subMatsValid_true
    simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true] at hval
    have hcl := (hval i (List.mem_finRange i)).1.1.2 u hu
    simp only [memMatList, List.any_eq_true] at hcl
    obtain ⟨w, hw, heq⟩ := hcl
    refine ⟨w, hw, ?_⟩
    rw [← toPGL_inv u hdu]
    exact (toPGL_eq_iff w (invM u) (subMats_det_ne_zero i w hw)
      (by rw [detM_inv]; exact hdu)).mpr heq

def K (i : Fin 36) : Subgroup PGL27 :=
  if hi : i.val < 34 then subK ⟨i.val, hi⟩
  else if i.val = 34 then PSL27
  else ⊤

lemma mem_subK_toPGL (i : Fin 34) (u : Mat4) (hu : detM u ≠ 0) :
    toPGL u hu ∈ subK i ↔ memMatList (subMats i) u = true := by
  simp only [subK, Subgroup.mem_mk, memMatList, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, heq⟩
    exact ⟨v, hv, (toPGL_eq_iff v u (subMats_det_ne_zero i v hv) hu).mp heq⟩
  · rintro ⟨v, hv, heq⟩
    exact ⟨v, hv, (toPGL_eq_iff v u (subMats_det_ne_zero i v hv) hu).mpr heq⟩

lemma toPGL_mem_subK_of_mem (i : Fin 34) (u : Mat4) (hu : u ∈ subMats i) :
    toPGL u (subMats_det_ne_zero i u hu) ∈ subK i :=
  ⟨u, hu, rfl⟩

lemma exists_mem_subMats_of_mem_subK (i : Fin 34) {g : PGL27} (hg : g ∈ subK i) :
    ∃ u, ∃ hu : u ∈ subMats i, toPGL u (subMats_det_ne_zero i u hu) = g := hg

lemma subK_le_of_gens (i : Fin 34) {L : Subgroup PGL27} (hH : H ≤ L)
    (hgens : ∀ s ∈ subGens i, ∀ hs, toPGL s hs ∈ L) : subK i ≤ L := by
  intro g hg
  obtain ⟨u, hu, rfl⟩ := exists_mem_subMats_of_mem_subK i hg
  have hall := allBfsValid_true
  simp only [allBfsValid, List.all_eq_true] at hall
  refine bfsValidAux_ind (P := fun x => x ∈ L) L.one_mem ?_ [] (subMats i) (fun _ h => by cases h)
    (hall i (List.mem_finRange i)) u hu (subMats_det_ne_zero i u hu)
  intro x hx s hs hds
  refine L.mul_mem hx ?_
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact (H_le_iff L).mp hH
  · exact hgens s hs' hds

lemma subK_card (i : Fin 34) : Nat.card (subK i) = subSize ⟨i.val, by omega⟩ := by
  have hval := subMatsValid_true
  simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hval
  have hnodup : nodupM (subMats i) = true := (hval i (List.mem_finRange i)).1.2
  have hlen : (subMats i).length = subSize ⟨i.val, by omega⟩ := (hval i (List.mem_finRange i)).2
  let f : Fin (subMats i).length → subK i := fun j =>
    let u := (subMats i).get j
    ⟨toPGL u (subMats_det_ne_zero i u (List.get_mem _ j)),
     toPGL_mem_subK_of_mem i u (List.get_mem _ j)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro j₁ j₂ heq
      have h1 : toPGL ((subMats i).get j₁) (subMats_det_ne_zero i _ (List.get_mem _ j₁)) =
          toPGL ((subMats i).get j₂) (subMats_det_ne_zero i _ (List.get_mem _ j₂)) :=
        congrArg Subtype.val heq
      exact nodupM_get_eq (subMats i) hnodup j₁ j₂ ((toPGL_eq_iff _ _ _ _).mp h1)
    · intro ⟨g, hg⟩
      obtain ⟨u, hu, rfl⟩ := exists_mem_subMats_of_mem_subK i hg
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin, hlen]

lemma K_card (i : Fin 36) : Nat.card (K i) = subSize i := by
  unfold K
  split_ifs with h1 h2
  · exact subK_card ⟨i.val, h1⟩
  · have hi : i = ⟨34, by decide⟩ := Fin.ext h2
    subst hi; exact card_psl27
  · have hi : i = ⟨35, by decide⟩ := Fin.ext (by change i.val = 35; have := i.isLt; omega)
    subst hi
    rw [Subgroup.card_top]
    exact card_pgl27

-- ===================== ORDER, INJECTIVITY, PSL, AND INVARIANT DIMENSIONS =====================

def inPSL36Valid : Bool :=
  (List.finRange 34).all fun i =>
    (subMats i).all (fun u => isSq7 (detM u)) == inPSL36 ⟨i.val, by omega⟩

lemma inPSL36Valid_true : inPSL36Valid = true := by decide

lemma K_le_PSL_iff (i : Fin 36) : K i ≤ PSL27 ↔ inPSL36 i = true := by
  unfold K
  split_ifs with h1 h2
  · have hv := inPSL36Valid_true
    simp only [inPSL36Valid, List.all_eq_true, beq_iff_eq] at hv
    have heq := hv ⟨i.val, h1⟩ (List.mem_finRange _)
    have heq' : ((subMats ⟨i.val, h1⟩).all fun u => isSq7 (detM u)) = inPSL36 i := by
      simpa using heq
    rw [← heq', List.all_eq_true]
    constructor
    · intro hle u hu
      have hmem : toPGL u (subMats_det_ne_zero ⟨i.val, h1⟩ u hu) ∈ PSL27 :=
        hle (toPGL_mem_subK_of_mem ⟨i.val, h1⟩ u hu)
      exact (signHom_eq_one_iff_isSq7 u _).mp hmem
    · intro hall g hg
      obtain ⟨u, hu, rfl⟩ := exists_mem_subMats_of_mem_subK ⟨i.val, h1⟩ hg
      exact (signHom_eq_one_iff_isSq7 u _).mpr (hall u hu)
  · have hi : i = ⟨34, by decide⟩ := Fin.ext h2
    subst hi; simp [inPSL36]
  · have hi : i = ⟨35, by decide⟩ := Fin.ext (by change i.val = 35; have := i.isLt; omega)
    subst hi
    simp only [inPSL36, Bool.false_eq_true, iff_false]
    intro hle
    have hc : Nat.card (⊤ : Subgroup PGL27) ≤ Nat.card PSL27 := Subgroup.card_le_of_le hle
    rw [Subgroup.card_top, card_pgl27, card_psl27] at hc
    omega

def le36 (i j : Fin 36) : Bool :=
  if hi : i.val < 34 then
    if hj : j.val < 34 then
      (subMats ⟨i.val, hi⟩).all (fun u => memMatList (subMats ⟨j.val, hj⟩) u)
    else if j.val == 34 then inPSL36 i
    else true
  else if i.val == 34 then j.val == 34 || j.val == 35
  else j.val == 35

lemma subSize_lt_168 : ∀ j : Fin 36, j.val < 34 → subSize j < 168 := by decide

lemma subSize_lt_336 : ∀ j : Fin 36, j.val < 35 → subSize j < 336 := by decide

lemma K_le_iff (i j : Fin 36) : K i ≤ K j ↔ le36 i j = true := by
  unfold le36
  split_ifs with hi hj hj34 hi34
  · simp only [K, hi, hj, ↓reduceDIte]
    rw [List.all_eq_true]
    constructor
    · intro hle u hu
      exact (mem_subK_toPGL ⟨j.val, hj⟩ u _).mp (hle (toPGL_mem_subK_of_mem ⟨i.val, hi⟩ u hu))
    · intro hall g hg
      obtain ⟨u, hu, rfl⟩ := exists_mem_subMats_of_mem_subK ⟨i.val, hi⟩ hg
      exact (mem_subK_toPGL ⟨j.val, hj⟩ u _).mpr (hall u hu)
  · have hj' : j = ⟨34, by decide⟩ := Fin.ext (beq_iff_eq.mp hj34)
    subst hj'
    exact K_le_PSL_iff i
  · have hj' : j = ⟨35, by decide⟩ := by
      have : j.val ≠ 34 := by simpa using hj34
      exact Fin.ext (by change j.val = 35; have := j.isLt; omega)
    subst hj'
    have : K ⟨35, by decide⟩ = ⊤ := by simp [K]
    rw [this]; simp
  · have hi' : i = ⟨34, by decide⟩ := Fin.ext (beq_iff_eq.mp hi34)
    subst hi'
    by_cases hj34' : j.val < 34
    · have hf : (j.val == 34 || j.val == 35) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      rw [hf]; simp only [Bool.false_eq_true, iff_false]
      intro hle
      have hc := Subgroup.card_le_of_le hle
      rw [K_card, K_card] at hc
      have hlt := subSize_lt_168 j hj34'
      change 168 ≤ subSize j at hc
      omega
    · have hcase : j.val = 34 ∨ j.val = 35 := by have := j.isLt; omega
      rcases hcase with hj34'' | hj35''
      · have hj' : j = ⟨34, by decide⟩ := Fin.ext hj34''
        subst hj'; simp
      · have hj' : j = ⟨35, by decide⟩ := Fin.ext hj35''
        subst hj'
        have htop : K ⟨35, by decide⟩ = ⊤ := by simp [K]
        rw [htop]; simp
  · have hi' : i = ⟨35, by decide⟩ := by
      have : i.val ≠ 34 := by simpa using hi34
      exact Fin.ext (by change i.val = 35; have := i.isLt; omega)
    subst hi'
    by_cases hj35 : j.val = 35
    · have hj' : j = ⟨35, by decide⟩ := Fin.ext hj35
      subst hj'; simp
    · have hf : (j.val == 35) = false := beq_false_of_ne hj35
      rw [hf]; simp only [Bool.false_eq_true, iff_false]
      intro hle
      have hc := Subgroup.card_le_of_le hle
      rw [K_card, K_card] at hc
      have hlt := subSize_lt_336 j (by have := j.isLt; omega)
      change 336 ≤ subSize j at hc
      omega

lemma le36_antisymm : ∀ i j : Fin 36, le36 i j = true → le36 j i = true → i = j := by decide

lemma K_injective : Function.Injective K := by
  intro i j h
  exact le36_antisymm i j ((K_le_iff i j).mp h.le) ((K_le_iff j i).mp h.ge)

lemma H_le_K (i : Fin 36) : H ≤ K i := by
  rw [H_le_iff]
  unfold K
  split_ifs with h1 h2
  · rw [hG, mem_subK_toPGL]
    have hv := subMatsValid_true
    simp only [subMatsValid, List.all_eq_true, Bool.and_eq_true] at hv
    exact (hv ⟨i.val, h1⟩ (List.mem_finRange _)).1.1.1.1.2
  · exact hG_mem_PSL27
  · trivial

lemma K_zero_eq_H : K ⟨0, by decide⟩ = H := by
  apply le_antisymm
  · intro g hg
    have hg' : g ∈ subK ⟨0, by decide⟩ := hg
    obtain ⟨u, hu, rfl⟩ := exists_mem_subMats_of_mem_subK ⟨0, by decide⟩ hg'
    simp only [subMats, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have h1 : toPGL (1, 0, 0, 1) (subMats_det_ne_zero ⟨0, by decide⟩ (1, 0, 0, 1) hu) = 1 :=
        toPGL_one
      rw [h1]; exact H.one_mem
    · exact Subgroup.mem_zpowers hG
  · exact H_le_K ⟨0, by decide⟩

lemma K_finrank_signRep (i : Fin 36) :
    Module.finrank ℂ (Representation.invariants (signRep.comp (K i).subtype)) =
      if inPSL36 i then 1 else 0 := by
  rw [finrank_invariants_signRep (K i)]
  by_cases h : inPSL36 i = true
  · simp [h, (K_le_PSL_iff i).mpr h]
  · have hf : inPSL36 i = false := Bool.eq_false_iff.mpr h
    have hnot : ¬ K i ≤ PSL27 := fun hle => h ((K_le_PSL_iff i).mp hle)
    simp [hf, hnot]

def allP1 : List P1 := [none, some 0, some 1, some 2, some 3, some 4, some 5, some 6]

lemma mem_allP1 (p : P1) : p ∈ allP1 := by
  cases p with
  | none => decide
  | some x => fin_cases x <;> decide

def orbValid34 : Bool :=
  (List.finRange 34).all fun i =>
    let n := numOrbs36 ⟨i.val, by omega⟩
    let L := subMats i
    allP1.all (fun x => orbIdNat ⟨i.val, by omega⟩ x < n) &&
    (List.finRange n).all (fun r => allP1.any (fun x => orbIdNat ⟨i.val, by omega⟩ x == r.val)) &&
    L.all (fun u => allP1.all (fun x => allP1.all (fun y =>
      !mobEq u x y || orbIdNat ⟨i.val, by omega⟩ y == orbIdNat ⟨i.val, by omega⟩ x))) &&
    allP1.all (fun x => allP1.all (fun y =>
      orbIdNat ⟨i.val, by omega⟩ x != orbIdNat ⟨i.val, by omega⟩ y || L.any (fun u => mobEq u x y)))

lemma orbValid34_true : orbValid34 = true := by decide

lemma K_finrank_delPermRep (i : Fin 36) :
    Module.finrank ℂ (Representation.invariants (delPermRep.comp (K i).subtype)) =
      numOrbs36 i - 1 := by
  by_cases hi : i.val < 34
  · have hv := orbValid34_true
    simp only [orbValid34, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hv
    have hvi := hv ⟨i.val, hi⟩ (List.mem_finRange _)
    have hlt : ∀ x : P1, orbIdNat i x < numOrbs36 i := fun x => hvi.1.1.1 x (mem_allP1 x)
    let f : P1 → Fin (numOrbs36 i) := fun x => ⟨orbIdNat i x, hlt x⟩
    refine finrank_invariants_delPermRep (K i) (numOrbs36 i) f ?_ ?_ ?_
    · intro r
      obtain ⟨x, _, hx⟩ := hvi.1.1.2 r (List.mem_finRange r)
      exact ⟨x, Fin.ext hx⟩
    · intro k hk x
      have hk' : k ∈ subK ⟨i.val, hi⟩ := by simpa [K, hi] using hk
      obtain ⟨u, hu, rfl⟩ := exists_mem_subMats_of_mem_subK ⟨i.val, hi⟩ hk'
      let y := (toPGL u (subMats_det_ne_zero ⟨i.val, hi⟩ u hu) : Equiv.Perm P1) x
      have hmob : mobEq u x y = true := (mobEq_iff u x y).mpr rfl
      have horb := hvi.1.2 u hu x (mem_allP1 x) y (mem_allP1 y)
      rcases horb with hfalse | heq
      · rw [hmob] at hfalse; cases hfalse
      · exact Fin.ext heq
    · intro x y hxy
      have hor := hvi.2 x (mem_allP1 x) y (mem_allP1 y)
      rcases hor with hne | ⟨u, hu, hmob⟩
      · exact False.elim (hne (congrArg Fin.val hxy))
      · refine ⟨toPGL u (subMats_det_ne_zero ⟨i.val, hi⟩ u hu), ?_, (mobEq_iff u x y).mp hmob⟩
        simpa [K, hi] using toPGL_mem_subK_of_mem ⟨i.val, hi⟩ u hu
  · have hnum : numOrbs36 i = 1 := by
      have : i.val = 34 ∨ i.val = 35 := by have := i.isLt; omega
      rcases this with h34 | h35
      · have : i = ⟨34, by decide⟩ := Fin.ext h34; subst this; rfl
      · have : i = ⟨35, by decide⟩ := Fin.ext h35; subst this; rfl
    rw [hnum]
    have hle28 : K ⟨28, by decide⟩ ≤ K i := by
      rw [K_le_iff]
      have : i.val = 34 ∨ i.val = 35 := by have := i.isLt; omega
      rcases this with h34 | h35
      · have : i = ⟨34, by decide⟩ := Fin.ext h34; subst this; decide
      · have : i = ⟨35, by decide⟩ := Fin.ext h35; subst this; decide
    have hv := orbValid34_true
    simp only [orbValid34, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hv
    have hv28 := hv ⟨28, by decide⟩ (List.mem_finRange _)
    refine finrank_invariants_delPermRep (K i) 1 (fun _ => ⟨0, by decide⟩)
      (fun r => ⟨none, Fin.ext (by omega)⟩) (fun _ _ _ => rfl) ?_
    intro x y _
    have hor := hv28.2 x (mem_allP1 x) y (mem_allP1 y)
    rcases hor with hne | ⟨u, hu, hmob⟩
    · exact False.elim (hne (by simp [orbIdNat]))
    · refine ⟨toPGL u (subMats_det_ne_zero ⟨28, by decide⟩ u hu), ?_, (mobEq_iff u x y).mp hmob⟩
      exact hle28 (by simpa [K] using toPGL_mem_subK_of_mem ⟨28, by decide⟩ u hu)

abbrev S3Wit := ℕ × ℕ × ℕ

def s3Wit1_6 : List (List (List S3Wit)) := [
  [[(0,0,0),(0,0,0),(0,4,0),(3,0,0),(0,3,0),(3,0,0),(3,0,0)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,2),(1,4,0),(2,0,4),(2,1,3)],
   [(0,0,0),(1,0,0),(1,3,0),(2,0,1),(1,2,0),(2,0,2),(2,3,4)],
   [(0,0,0),(1,0,0),(1,2,0),(2,0,3),(1,1,0),(2,0,1),(2,2,3)],
   [(0,0,0),(1,0,0),(1,2,0),(2,0,3),(1,1,0),(2,0,1),(2,2,3)],
   [(0,0,0),(1,0,0),(1,3,0),(2,0,1),(1,2,0),(2,0,2),(2,3,4)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,2),(1,4,0),(2,0,4),(2,1,3)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,3),(1,2,0),(2,0,2),(2,1,3)],
   [(2,0,2),(0,0,0),(1,2,0),(3,2,0),(2,2,4),(3,1,0),(2,2,3)],
   [(2,1,3),(2,0,1),(0,0,0),(3,1,0),(1,1,0),(2,0,1),(3,2,0)],
   [(1,3,0),(2,0,1),(2,0,3),(0,0,0),(1,0,0),(1,0,0),(2,3,4)],
   [(2,1,2),(1,1,0),(2,1,2),(2,0,1),(0,0,0),(3,2,0),(3,1,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,0,2),(0,0,0),(1,3,0)],
   [(1,1,0),(1,2,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)]],
  [[(0,0,0),(1,0,0),(1,2,0),(2,0,1),(1,4,0),(2,0,4),(2,2,3)],
   [(2,1,2),(2,0,1),(0,0,0),(3,1,0),(1,1,0),(2,0,1),(3,2,0)],
   [(2,2,4),(1,2,0),(2,2,3),(2,0,2),(0,0,0),(3,2,0),(3,1,0)],
   [(1,2,0),(1,1,0),(2,0,2),(1,0,0),(2,0,2),(2,0,2),(0,0,0)],
   [(2,0,1),(0,0,0),(1,1,0),(3,2,0),(2,1,4),(3,1,0),(2,1,3)],
   [(1,1,0),(2,0,2),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,3),(2,0,4),(0,0,0),(1,3,0)]],
  [[(0,0,0),(1,0,0),(1,3,0),(2,0,2),(1,1,0),(2,0,1),(2,3,4)],
   [(1,2,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,2,3)],
   [(1,4,0),(1,1,0),(2,0,3),(1,0,0),(2,0,4),(2,0,4),(0,0,0)],
   [(2,2,3),(2,0,2),(0,0,0),(3,2,0),(1,2,0),(2,0,2),(3,1,0)],
   [(1,0,0),(2,0,2),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(1,3,0)],
   [(2,0,1),(0,0,0),(1,1,0),(3,1,0),(2,1,2),(3,2,0),(2,1,3)],
   [(2,1,4),(1,1,0),(2,1,3),(2,0,1),(0,0,0),(3,1,0),(3,2,0)]],
  [[(0,0,0),(1,0,0),(1,3,0),(2,0,2),(1,1,0),(2,0,1),(2,3,4)],
   [(2,1,4),(1,1,0),(2,1,3),(2,0,1),(0,0,0),(3,2,0),(3,1,0)],
   [(2,0,1),(0,0,0),(1,1,0),(3,2,0),(2,1,2),(3,1,0),(2,1,3)],
   [(1,0,0),(2,0,2),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(1,3,0)],
   [(2,2,3),(2,0,2),(0,0,0),(3,1,0),(1,2,0),(2,0,2),(3,2,0)],
   [(1,4,0),(1,1,0),(2,0,3),(1,0,0),(2,0,4),(2,0,4),(0,0,0)],
   [(1,2,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,2,3)]],
  [[(0,0,0),(1,0,0),(1,2,0),(2,0,1),(1,4,0),(2,0,4),(2,2,3)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,3),(2,0,4),(0,0,0),(1,3,0)],
   [(1,1,0),(2,0,2),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(2,0,1),(0,0,0),(1,1,0),(3,1,0),(2,1,4),(3,2,0),(2,1,3)],
   [(1,2,0),(1,1,0),(2,0,2),(1,0,0),(2,0,2),(2,0,2),(0,0,0)],
   [(2,2,4),(1,2,0),(2,2,3),(2,0,2),(0,0,0),(3,1,0),(3,2,0)],
   [(2,1,2),(2,0,1),(0,0,0),(3,2,0),(1,1,0),(2,0,1),(3,1,0)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,3),(1,2,0),(2,0,2),(2,1,3)],
   [(1,1,0),(1,2,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,0,2),(0,0,0),(1,3,0)],
   [(2,1,2),(1,1,0),(2,1,2),(2,0,1),(0,0,0),(3,1,0),(3,2,0)],
   [(1,3,0),(2,0,1),(2,0,3),(0,0,0),(1,0,0),(1,0,0),(2,3,4)],
   [(2,1,3),(2,0,1),(0,0,0),(3,2,0),(1,1,0),(2,0,1),(3,1,0)],
   [(2,0,2),(0,0,0),(1,2,0),(3,1,0),(2,2,4),(3,2,0),(2,2,3)]]
]

def s3Wit0_6 : List (List S3Wit) := [
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(3,0,0),(2,0,2),(2,2,4),(2,2,3),(2,2,3),(2,2,4),(2,0,2)],
  [(3,0,0),(2,1,4),(2,1,3),(2,0,1),(2,0,1),(2,1,3),(2,1,4)],
  [(0,5,0),(1,4,0),(1,3,0),(1,0,0),(1,0,0),(1,3,0),(1,4,0)],
  [(3,0,0),(2,1,2),(2,0,1),(2,1,2),(2,1,2),(2,0,1),(2,1,2)],
  [(0,2,0),(1,0,0),(1,2,0),(1,2,0),(1,2,0),(1,2,0),(1,0,0)],
  [(0,1,0),(1,1,0),(1,0,0),(1,1,0),(1,1,0),(1,0,0),(1,1,0)]
]

def s3Wit1_17 : List (List (List S3Wit)) := [
  [[(0,0,0),(0,0,0),(1,3,0),(2,0,3),(1,2,0),(2,0,2),(2,2,3)],
   [(0,0,0),(1,0,0),(1,1,0),(2,1,2),(1,3,0),(2,0,4),(2,2,4)],
   [(0,0,0),(1,0,0),(1,2,0),(2,0,1),(1,3,0),(2,1,5),(2,1,2)],
   [(0,0,0),(1,0,0),(1,2,0),(2,0,7),(1,1,0),(2,0,1),(2,2,3)],
   [(0,0,0),(1,0,0),(0,4,0),(2,0,2),(1,1,0),(2,0,1),(2,1,3)],
   [(0,0,0),(1,0,0),(1,7,0),(2,0,1),(0,7,0),(2,0,3),(2,1,2)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,2),(1,4,0),(2,0,3),(2,1,2)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,1,5),(1,7,0),(2,0,4),(2,2,4)],
   [(2,0,3),(0,0,0),(3,0,0),(1,2,0),(2,2,3),(1,2,0),(2,2,3)],
   [(2,0,5),(2,0,1),(0,0,0),(1,7,0),(1,1,0),(2,0,1),(3,0,0)],
   [(1,4,0),(2,0,1),(2,0,5),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(2,0,2),(1,1,0),(2,0,3),(2,0,1),(0,0,0),(1,2,0),(1,4,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,0,2),(0,0,0),(1,2,0)],
   [(1,1,0),(3,0,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)]],
  [[(0,0,0),(1,0,0),(1,2,0),(2,0,1),(1,2,0),(2,1,2),(2,1,3)],
   [(2,0,2),(2,0,1),(0,0,0),(1,3,0),(1,1,0),(2,0,1),(3,0,0)],
   [(2,2,3),(1,2,0),(2,0,2),(2,2,4),(0,0,0),(1,3,0),(3,0,0)],
   [(1,2,0),(1,1,0),(2,1,3),(1,0,0),(2,0,5),(2,0,2),(0,0,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,3),(1,3,0),(2,1,2)],
   [(1,1,0),(2,2,3),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,1,2)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,5),(2,1,3),(0,0,0),(3,0,0)]],
  [[(0,0,0),(1,0,0),(1,3,0),(2,0,3),(1,1,0),(2,0,1),(2,2,3)],
   [(1,2,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(1,3,0),(1,1,0),(2,1,7),(1,0,0),(2,0,2),(2,0,4),(0,0,0)],
   [(2,0,2),(2,0,2),(0,0,0),(3,0,0),(3,0,0),(2,0,3),(3,0,0)],
   [(1,0,0),(2,2,3),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(1,2,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,2,0),(2,0,7),(1,2,0),(2,2,4)],
   [(2,0,3),(1,1,0),(2,0,3),(2,0,1),(0,0,0),(1,2,0),(1,2,0)]],
  [[(0,0,0),(1,0,0),(0,9,0),(2,0,2),(1,1,0),(2,0,1),(2,1,3)],
   [(2,0,3),(1,1,0),(2,0,7),(2,0,1),(0,0,0),(1,2,0),(1,2,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,2),(1,7,0),(2,1,2)],
   [(1,0,0),(2,2,3),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(1,4,0)],
   [(2,0,4),(2,0,4),(0,0,0),(1,2,0),(1,3,0),(2,2,4),(0,11,0)],
   [(0,6,0),(1,1,0),(2,0,2),(1,0,0),(2,0,4),(2,0,2),(0,0,0)],
   [(1,2,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,2,3)]],
  [[(0,0,0),(1,0,0),(1,3,0),(2,0,1),(0,3,0),(2,0,2),(2,1,4)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,4),(2,0,3),(0,0,0),(1,2,0)],
   [(1,1,0),(2,2,3),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,1,4)],
   [(2,0,1),(0,0,0),(1,1,0),(1,5,0),(2,0,3),(1,3,0),(2,2,4)],
   [(0,5,0),(1,1,0),(2,0,3),(1,0,0),(2,0,2),(2,0,5),(0,0,0)],
   [(2,0,2),(1,4,0),(2,2,3),(2,0,3),(0,0,0),(1,2,0),(0,10,0)],
   [(2,0,3),(2,0,1),(0,0,0),(1,2,0),(1,1,0),(2,0,1),(1,3,0)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,3),(1,4,0),(2,0,7),(2,1,2)],
   [(1,1,0),(3,0,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,1,7),(0,0,0),(3,0,0)],
   [(2,0,7),(1,1,0),(2,0,2),(2,0,1),(0,0,0),(1,5,0),(1,3,0)],
   [(1,5,0),(2,0,1),(2,0,4),(0,0,0),(1,0,0),(1,0,0),(2,2,3)],
   [(2,0,3),(2,0,1),(0,0,0),(1,3,0),(1,1,0),(2,0,1),(1,3,0)],
   [(2,2,4),(0,0,0),(1,3,0),(1,4,0),(2,0,2),(3,0,0),(2,2,3)]]
]

def s3Wit0_17 : List (List S3Wit) := [
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(2,2,3),(2,2,4),(2,0,3),(2,2,3),(2,0,2),(2,0,2),(2,0,3)],
  [(2,1,3),(2,0,2),(2,0,7),(2,0,1),(2,0,1),(2,0,3),(2,0,2)],
  [(1,3,0),(1,2,0),(1,2,0),(1,0,0),(1,0,0),(0,8,0),(1,4,0)],
  [(2,1,2),(2,0,3),(2,0,1),(2,0,5),(2,0,2),(2,0,1),(2,0,2)],
  [(1,2,0),(1,0,0),(1,2,0),(1,3,0),(0,2,0),(1,5,0),(1,0,0)],
  [(0,1,0),(1,1,0),(1,0,0),(1,1,0),(1,1,0),(1,0,0),(1,1,0)]
]

def s3Wit1_18 : List (List (List S3Wit)) := [
  [[(0,0,0),(0,0,0),(2,2,3),(1,9,0),(2,2,6),(1,9,0),(1,2,0)],
   [(0,0,0),(1,0,0),(1,1,0),(1,3,0),(1,7,0),(1,3,0),(1,4,0)],
   [(0,0,0),(1,0,0),(2,2,3),(1,2,0),(1,5,0),(1,2,0),(1,3,0)],
   [(0,0,0),(1,0,0),(1,8,0),(1,2,0),(1,1,0),(2,0,1),(1,2,0)],
   [(0,0,0),(1,0,0),(1,7,0),(1,3,0),(1,1,0),(1,2,0),(1,4,0)],
   [(0,0,0),(1,0,0),(1,5,0),(2,0,1),(1,5,0),(2,0,5),(0,4,0)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,8),(2,2,4),(1,6,0),(1,4,0)]],
  [[(0,0,0),(1,0,0),(1,1,0),(1,4,0),(1,8,0),(1,4,0),(1,3,0)],
   [(1,2,0),(0,0,0),(2,2,6),(1,7,0),(1,6,0),(2,2,3),(0,9,0)],
   [(1,4,0),(1,4,0),(0,0,0),(2,2,4),(1,1,0),(2,0,1),(1,5,0)],
   [(2,2,3),(1,3,0),(2,0,8),(0,0,0),(1,0,0),(1,0,0),(1,3,0)],
   [(2,0,5),(1,1,0),(1,2,0),(2,0,1),(0,0,0),(1,5,0),(0,7,0)],
   [(1,0,0),(1,2,0),(1,0,0),(1,6,0),(1,2,0),(0,0,0),(1,5,0)],
   [(1,1,0),(1,5,0),(1,2,0),(1,0,0),(1,2,0),(1,3,0),(0,0,0)]],
  [[(0,0,0),(1,0,0),(2,2,4),(1,2,0),(1,5,0),(1,2,0),(1,3,0)],
   [(1,3,0),(1,3,0),(0,0,0),(2,2,3),(1,1,0),(2,0,1),(1,5,0)],
   [(1,2,0),(2,2,3),(1,6,0),(1,2,0),(0,0,0),(1,7,0),(2,2,9)],
   [(1,5,0),(1,1,0),(2,0,5),(1,0,0),(2,0,5),(1,2,0),(0,0,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,7,0),(1,3,0),(2,2,3),(1,2,0)],
   [(1,1,0),(2,0,5),(1,4,0),(0,0,0),(1,0,0),(1,0,0),(1,9,0)],
   [(1,0,0),(1,4,0),(1,0,0),(1,4,0),(2,0,7),(0,0,0),(2,2,3)]],
  [[(0,0,0),(1,0,0),(1,7,0),(1,2,0),(1,1,0),(2,0,1),(1,2,0)],
   [(2,2,4),(1,4,0),(2,0,7),(0,0,0),(1,0,0),(1,0,0),(1,4,0)],
   [(1,5,0),(1,1,0),(2,0,5),(1,0,0),(2,0,5),(1,2,0),(0,0,0)],
   [(1,2,0),(1,9,0),(0,0,0),(1,7,0),(2,2,3),(1,2,0),(2,2,9)],
   [(1,0,0),(2,0,5),(1,0,0),(1,2,0),(1,4,0),(0,0,0),(2,2,3)],
   [(1,3,0),(0,0,0),(1,1,0),(2,2,3),(1,6,0),(1,5,0),(1,3,0)],
   [(1,3,0),(1,1,0),(1,3,0),(2,0,1),(0,0,0),(2,2,3),(1,5,0)]],
  [[(0,0,0),(1,0,0),(1,8,0),(1,4,0),(1,1,0),(1,2,0),(1,3,0)],
   [(2,0,5),(1,1,0),(1,2,0),(2,0,1),(0,0,0),(1,5,0),(0,8,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,8,0),(1,4,0),(2,2,4),(1,2,0)],
   [(1,0,0),(2,0,5),(1,0,0),(1,2,0),(1,3,0),(0,0,0),(2,2,4)],
   [(0,6,0),(1,9,0),(0,0,0),(2,2,6),(1,7,0),(1,6,0),(2,2,9)],
   [(1,7,0),(1,1,0),(1,3,0),(1,0,0),(1,2,0),(1,4,0),(0,0,0)],
   [(1,7,0),(1,2,0),(1,4,0),(0,0,0),(1,0,0),(1,0,0),(1,3,0)]],
  [[(0,0,0),(1,0,0),(1,5,0),(2,0,1),(1,5,0),(2,0,5),(0,3,0)],
   [(1,0,0),(1,2,0),(1,0,0),(1,6,0),(1,2,0),(0,0,0),(1,5,0)],
   [(1,1,0),(2,0,5),(1,3,0),(0,0,0),(1,0,0),(1,0,0),(1,9,0)],
   [(1,3,0),(0,0,0),(1,1,0),(2,2,4),(1,6,0),(1,5,0),(1,4,0)],
   [(1,8,0),(1,1,0),(1,4,0),(1,0,0),(1,2,0),(1,3,0),(0,0,0)],
   [(1,2,0),(2,2,6),(1,2,0),(1,3,0),(0,0,0),(0,5,0),(2,2,9)],
   [(1,6,0),(1,2,0),(0,0,0),(1,8,0),(1,1,0),(2,0,1),(2,2,4)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,7),(2,2,3),(1,6,0),(1,3,0)],
   [(1,1,0),(1,5,0),(1,2,0),(1,0,0),(1,2,0),(1,4,0),(0,0,0)],
   [(1,0,0),(1,3,0),(1,0,0),(1,3,0),(2,0,8),(0,0,0),(2,2,4)],
   [(1,4,0),(1,1,0),(1,4,0),(2,0,1),(0,0,0),(2,2,4),(1,5,0)],
   [(1,8,0),(1,2,0),(1,3,0),(0,0,0),(1,0,0),(1,0,0),(1,4,0)],
   [(1,6,0),(1,2,0),(0,0,0),(1,7,0),(1,1,0),(2,0,1),(2,2,3)],
   [(1,2,0),(0,0,0),(1,7,0),(0,10,0),(1,2,0),(1,7,0),(0,11,0)]]
]

def s3Wit0_18 : List (List S3Wit) := [
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(1,2,0),(1,6,0),(1,2,0),(1,3,0),(1,6,0),(0,2,0),(1,6,0)],
  [(1,9,0),(1,2,0),(1,2,0),(2,0,1),(1,3,0),(2,0,7),(1,4,0)],
  [(2,2,4),(1,5,0),(1,7,0),(1,0,0),(1,0,0),(1,5,0),(2,2,4)],
  [(1,9,0),(1,2,0),(1,3,0),(1,3,0),(1,2,0),(2,0,1),(2,0,8)],
  [(2,2,3),(1,0,0),(2,2,3),(1,8,0),(1,5,0),(1,5,0),(1,0,0)],
  [(0,1,0),(1,1,0),(1,0,0),(1,1,0),(1,1,0),(1,0,0),(1,1,0)]
]

def s3Wit1_28 : List (List (List S3Wit)) := [
  [[(0,0,0),(0,0,0),(1,2,0),(2,0,2),(1,3,0),(2,0,3),(2,2,5)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,3),(0,4,0),(2,0,7),(2,1,4)],
   [(0,0,0),(1,0,0),(1,4,0),(2,0,1),(1,2,0),(2,0,7),(2,2,3)],
   [(0,0,0),(1,0,0),(1,2,0),(2,1,5),(1,1,0),(2,0,1),(2,1,2)],
   [(0,0,0),(1,0,0),(1,3,0),(2,0,4),(1,1,0),(2,0,1),(2,1,2)],
   [(0,0,0),(1,0,0),(0,13,0),(2,0,1),(1,7,0),(2,0,2),(2,1,2)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,2),(1,7,0),(2,1,2),(2,2,3)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,7),(0,11,0),(2,0,2),(2,1,2)],
   [(2,2,4),(0,0,0),(1,4,0),(0,15,0),(2,0,2),(1,3,0),(2,2,5)],
   [(2,0,7),(2,0,1),(0,0,0),(1,5,0),(1,1,0),(2,0,1),(1,3,0)],
   [(1,2,0),(2,0,1),(2,1,7),(0,0,0),(1,0,0),(1,0,0),(2,1,2)],
   [(2,0,5),(1,1,0),(2,0,2),(2,0,1),(0,0,0),(1,8,0),(1,4,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,7),(2,0,4),(0,0,0),(0,12,0)],
   [(1,1,0),(1,14,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)]],
  [[(0,0,0),(1,0,0),(1,5,0),(2,0,1),(1,3,0),(2,0,3),(2,2,3)],
   [(2,0,3),(2,0,1),(0,0,0),(1,2,0),(1,1,0),(2,0,1),(1,2,0)],
   [(2,0,2),(0,21,0),(2,0,3),(2,0,2),(0,0,0),(0,22,0),(0,23,0)],
   [(1,4,0),(1,1,0),(2,0,2),(1,0,0),(2,1,7),(2,0,4),(0,0,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,5,0),(2,0,3),(1,2,0),(2,2,3)],
   [(1,1,0),(2,0,14),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,2,4)],
   [(1,0,0),(2,0,1),(1,0,0),(2,1,7),(2,0,2),(0,0,0),(1,2,0)]],
  [[(0,0,0),(1,0,0),(1,4,0),(2,1,2),(1,1,0),(2,0,1),(2,1,3)],
   [(1,7,0),(2,0,1),(2,1,3),(0,0,0),(1,0,0),(1,0,0),(2,1,2)],
   [(1,2,0),(1,1,0),(2,0,5),(1,0,0),(2,1,3),(2,0,5),(0,0,0)],
   [(2,2,3),(2,2,4),(0,0,0),(1,3,0),(1,2,0),(2,2,3),(0,20,0)],
   [(1,0,0),(2,0,14),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(0,16,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,5),(1,5,0),(2,1,2)],
   [(2,0,2),(1,1,0),(2,0,8),(2,0,1),(0,0,0),(1,3,0),(0,17,0)]],
  [[(0,0,0),(1,0,0),(1,7,0),(2,0,5),(1,1,0),(2,0,1),(2,1,2)],
   [(2,0,3),(1,1,0),(2,0,5),(2,0,1),(0,0,0),(1,2,0),(1,2,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,5),(1,5,0),(2,2,14)],
   [(1,0,0),(2,0,14),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(0,18,0)],
   [(2,0,4),(2,2,4),(0,0,0),(1,3,0),(0,9,0),(2,0,4),(1,2,0)],
   [(1,2,0),(1,1,0),(2,0,2),(1,0,0),(2,0,5),(2,1,3),(0,0,0)],
   [(0,6,0),(2,0,1),(2,0,7),(0,0,0),(1,0,0),(1,0,0),(2,1,2)]],
  [[(0,0,0),(1,0,0),(0,3,0),(2,0,1),(1,3,0),(2,0,3),(2,1,4)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,0,2),(0,0,0),(0,5,0)],
   [(1,1,0),(2,0,14),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,2,4)],
   [(2,0,1),(0,0,0),(1,1,0),(1,7,0),(2,0,2),(1,3,0),(2,1,4)],
   [(1,5,0),(1,1,0),(2,0,3),(1,0,0),(2,0,4),(2,1,7),(0,0,0)],
   [(2,0,3),(0,14,0),(2,0,3),(2,2,4),(0,0,0),(1,2,0),(1,2,0)],
   [(2,0,3),(2,0,1),(0,0,0),(1,2,0),(1,1,0),(2,0,1),(1,2,0)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,4),(1,2,0),(2,1,5),(2,2,14)],
   [(1,1,0),(1,14,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,1,3),(2,0,5),(0,0,0),(1,4,0)],
   [(2,0,5),(1,1,0),(2,0,2),(2,0,1),(0,0,0),(1,7,0),(0,19,0)],
   [(0,10,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(2,0,5),(2,0,1),(0,0,0),(1,8,0),(1,1,0),(2,0,1),(1,2,0)],
   [(2,0,2),(0,0,0),(0,7,0),(1,4,0),(2,0,3),(1,2,0),(2,2,8)]]
]

def s3Wit0_28 : List (List S3Wit) := [
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(2,2,7),(2,0,4),(2,2,3),(2,0,3),(2,0,3),(2,0,2),(2,2,3)],
  [(2,1,2),(2,0,2),(2,0,5),(2,0,1),(2,0,1),(2,0,8),(2,0,3)],
  [(1,2,0),(0,2,0),(1,2,0),(1,0,0),(1,0,0),(1,5,0),(1,5,0)],
  [(2,1,3),(2,0,2),(2,0,1),(2,0,7),(2,0,8),(2,0,1),(2,0,2)],
  [(1,3,0),(1,0,0),(1,4,0),(1,3,0),(1,2,0),(0,8,0),(1,0,0)],
  [(0,1,0),(1,1,0),(1,0,0),(1,1,0),(1,1,0),(1,0,0),(1,1,0)]
]

def s3Wit1_29 : List (List (List S3Wit)) := [
  [[(0,0,0),(0,0,0),(1,4,0),(2,0,4),(1,2,0),(2,0,2),(2,2,4)],
   [(0,0,0),(1,0,0),(1,1,0),(2,1,2),(1,3,0),(2,0,6),(2,2,6)],
   [(0,0,0),(1,0,0),(1,2,0),(2,0,1),(1,3,0),(2,1,7),(2,1,2)],
   [(0,0,0),(1,0,0),(1,2,0),(2,0,9),(1,1,0),(2,0,1),(2,2,4)],
   [(0,0,0),(1,0,0),(0,6,0),(2,0,2),(1,1,0),(2,0,1),(2,1,3)],
   [(0,0,0),(1,0,0),(1,9,0),(2,0,1),(0,13,0),(2,0,3),(2,1,2)],
   [(0,0,0),(1,0,0),(1,1,0),(2,0,2),(1,6,0),(2,0,3),(2,1,2)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,1,3),(1,3,0),(2,0,6),(2,2,6)],
   [(2,0,4),(0,0,0),(0,3,0),(1,2,0),(2,2,3),(1,2,0),(2,2,3)],
   [(2,0,3),(2,0,1),(0,0,0),(1,9,0),(1,1,0),(2,0,1),(0,10,0)],
   [(1,6,0),(2,0,1),(2,0,3),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(2,0,2),(1,1,0),(2,0,4),(2,0,1),(0,0,0),(1,2,0),(1,6,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,0,2),(0,0,0),(1,2,0)],
   [(1,1,0),(0,19,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)]],
  [[(0,0,0),(1,0,0),(1,2,0),(2,0,1),(1,2,0),(2,1,2),(2,1,3)],
   [(2,0,2),(2,0,1),(0,0,0),(1,4,0),(1,1,0),(2,0,1),(0,21,0)],
   [(2,2,3),(1,2,0),(2,0,2),(2,2,6),(0,0,0),(1,4,0),(0,8,0)],
   [(1,2,0),(1,1,0),(2,1,4),(1,0,0),(2,0,7),(2,0,2),(0,0,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,4),(1,3,0),(2,1,2)],
   [(1,1,0),(2,2,4),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,1,2)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,3),(2,1,3),(0,0,0),(0,5,0)]],
  [[(0,0,0),(1,0,0),(1,3,0),(2,0,4),(1,1,0),(2,0,1),(2,2,3)],
   [(1,2,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,1,3)],
   [(1,4,0),(1,1,0),(2,1,9),(1,0,0),(2,0,2),(2,0,6),(0,0,0)],
   [(2,0,2),(2,0,2),(0,0,0),(0,16,0),(0,15,0),(2,0,4),(0,14,0)],
   [(1,0,0),(2,2,4),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(1,2,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,2,0),(2,0,3),(1,2,0),(2,2,6)],
   [(2,0,3),(1,1,0),(2,0,4),(2,0,1),(0,0,0),(1,2,0),(1,2,0)]],
  [[(0,0,0),(1,0,0),(0,20,0),(2,0,2),(1,1,0),(2,0,1),(2,1,3)],
   [(2,0,4),(1,1,0),(2,0,9),(2,0,1),(0,0,0),(1,2,0),(1,2,0)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,2),(1,3,0),(2,1,2)],
   [(1,0,0),(2,2,3),(1,0,0),(2,0,1),(2,0,1),(0,0,0),(1,6,0)],
   [(2,0,6),(2,0,6),(0,0,0),(1,2,0),(1,4,0),(2,2,6),(0,17,0)],
   [(0,12,0),(1,1,0),(2,0,2),(1,0,0),(2,0,6),(2,0,2),(0,0,0)],
   [(1,2,0),(2,0,1),(2,0,2),(0,0,0),(1,0,0),(1,0,0),(2,2,4)]],
  [[(0,0,0),(1,0,0),(1,4,0),(2,0,1),(0,4,0),(2,0,2),(2,1,6)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,6),(2,0,4),(0,0,0),(1,2,0)],
   [(1,1,0),(2,2,3),(2,0,1),(0,0,0),(1,0,0),(1,0,0),(2,1,6)],
   [(2,0,1),(0,0,0),(1,1,0),(1,3,0),(2,0,3),(1,4,0),(2,2,6)],
   [(0,7,0),(1,1,0),(2,0,4),(1,0,0),(2,0,2),(2,0,7),(0,0,0)],
   [(2,0,2),(1,6,0),(2,2,4),(2,0,4),(0,0,0),(1,2,0),(0,11,0)],
   [(2,0,3),(2,0,1),(0,0,0),(1,2,0),(1,1,0),(2,0,1),(1,3,0)]],
  [[(0,0,0),(1,0,0),(1,1,0),(2,0,3),(1,6,0),(2,0,3),(2,1,2)],
   [(1,1,0),(0,23,0),(2,0,1),(1,0,0),(2,0,1),(2,0,1),(0,0,0)],
   [(1,0,0),(2,0,1),(1,0,0),(2,0,2),(2,1,3),(0,0,0),(0,9,0)],
   [(2,0,3),(1,1,0),(2,0,2),(2,0,1),(0,0,0),(1,7,0),(1,3,0)],
   [(1,3,0),(2,0,1),(2,0,6),(0,0,0),(1,0,0),(1,0,0),(2,2,3)],
   [(2,0,3),(2,0,1),(0,0,0),(1,4,0),(1,1,0),(2,0,1),(1,3,0)],
   [(2,2,6),(0,0,0),(1,4,0),(1,6,0),(2,0,2),(0,22,0),(2,2,3)]]
]

def s3Wit0_29 : List (List S3Wit) := [
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(2,2,4),(2,2,6),(2,0,4),(2,2,4),(2,0,2),(2,0,2),(2,0,4)],
  [(2,1,3),(2,0,2),(2,0,9),(2,0,1),(2,0,1),(2,0,4),(2,0,2)],
  [(1,3,0),(1,2,0),(1,2,0),(1,0,0),(1,0,0),(0,18,0),(1,6,0)],
  [(2,1,2),(2,0,4),(2,0,1),(2,0,7),(2,0,2),(2,0,1),(2,0,2)],
  [(1,2,0),(1,0,0),(1,2,0),(1,4,0),(0,2,0),(1,7,0),(1,0,0)],
  [(0,1,0),(1,1,0),(1,0,0),(1,1,0),(1,1,0),(1,0,0),(1,1,0)]
]

-- ===================== DIVISION-FREE ENUMERATION OF ALL 336 ELEMENTS OF PGL(2,7) =====================

def allZ7 : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]

lemma mem_allZ7 (x : ZMod 7) : x ∈ allZ7 := by
  revert x; decide

def zipAll {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && zipAll p as bs
  | _, _ => false

lemma zipAll_spec {α β : Type} {p : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, zipAll p xs ys = true →
      ∀ x ∈ xs, ∃ y ∈ ys, p x y = true := by
  intro xs ys
  induction xs generalizing ys with
  | nil => intro _ _ hx; cases hx
  | cons a as ih =>
    cases ys with
    | nil => intro h; cases h
    | cons b bs =>
      intro h x hx
      simp only [zipAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨b, List.mem_cons_self, h.1⟩
      · obtain ⟨y, hy, hp⟩ := ih h.2 x hx'
        exact ⟨y, List.mem_cons_of_mem b hy, hp⟩

/-- Low-recursion-depth universal quantifier over all 336 projective normal forms in PGL(2,7). -/
def allNormForall (P : Mat4 → Bool) : Bool :=
  allZ7.all (fun b => allZ7.all (fun c => allZ7.all (fun d => d == b * c || P (1, b, c, d)))) &&
  allZ7.all (fun c => c == 0 || allZ7.all (fun d => P (0, 1, c, d)))

def allNormForallW {α : Type} (w1 : List (List (List α))) (w0 : List (List α))
    (P : Mat4 → α → Bool) : Bool :=
  zipAll (fun b wb =>
    zipAll (fun c wc =>
      zipAll (fun d wd => d == b * c || P (1, b, c, d) wd) allZ7 wc) allZ7 wb) allZ7 w1 &&
  zipAll (fun c wc =>
    c == 0 || zipAll (fun d wd => P (0, 1, c, d) wd) allZ7 wc) allZ7 w0

lemma exists_norm_mat (g : PGL27) :
    (∃ b c d : ZMod 7, ∃ hne : d ≠ b * c,
      toPGL (1, b, c, d) (by simp only [detM, one_mul]; exact sub_ne_zero.mpr hne) = g) ∨
    (∃ c d : ZMod 7, ∃ hne : c ≠ 0,
      toPGL (0, 1, c, d) (by simp only [detM, zero_mul, one_mul, zero_sub, neg_ne_zero]; exact hne) = g) := by
  rcases g with ⟨p, A, hA⟩
  let a : ZMod 7 := A.1 0 0
  let b : ZMod 7 := A.1 0 1
  let c : ZMod 7 := A.1 1 0
  let d : ZMod 7 := A.1 1 1
  have hdet : detM (a, b, c, d) ≠ 0 := gl_det_ne_zero A
  have hg_eq : toPGL (a, b, c, d) hdet = ⟨p, A, hA⟩ := by
    apply Subtype.ext
    change mobHom (mkGL a b c d hdet) = p
    rw [← hA]
    apply Equiv.ext; intro x
    rfl
  by_cases ha : a ≠ 0
  · left
    have hdu : d / a ≠ (b / a) * (c / a) := by
      intro heq
      apply hdet
      simp only [detM]
      have h1 : a * d = b * c := by
        have h2 : a * a * (d / a) = a * a * ((b / a) * (c / a)) := congrArg (fun z => a * a * z) heq
        have h3 : a * a * (d / a) = a * d := by field_simp
        have h4 : a * a * ((b / a) * (c / a)) = b * c := by field_simp
        rw [h3, h4] at h2; exact h2
      exact sub_eq_zero.mpr h1
    refine ⟨b / a, c / a, d / a, hdu, ?_⟩
    rw [← hg_eq]
    have hsc := toPGL_scale a ha (1, b / a, c / a, d / a)
      (by simp only [detM, one_mul]; exact sub_ne_zero.mpr hdu)
    rw [← hsc]
    congr 1
    refine Prod.ext (by ring) (Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp)))
  · right
    push Not at ha
    have hb : b ≠ 0 := by intro hb0; apply hdet; simp [detM, ha, hb0]
    have hc : c ≠ 0 := by intro hc0; apply hdet; simp [detM, ha, hc0]
    have hcb : c / b ≠ 0 := div_ne_zero hc hb
    refine ⟨c / b, d / b, hcb, ?_⟩
    rw [← hg_eq]
    have hsc := toPGL_scale b hb (0, 1, c / b, d / b)
      (by simp only [detM, zero_mul, one_mul, zero_sub, neg_ne_zero]; exact hcb)
    rw [← hsc]
    congr 1
    refine Prod.ext (by simp [ha]) (Prod.ext (by ring) (Prod.ext (by field_simp) (by field_simp)))

lemma allNormForall_spec {P : Mat4 → Bool} (h : allNormForall P = true) (g : PGL27) :
    ∃ u : Mat4, ∃ hu : detM u ≠ 0, toPGL u hu = g ∧ P u = true := by
  simp only [allNormForall, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases exists_norm_mat g with ⟨b, c, d, hne, rfl⟩ | ⟨c, d, hne, rfl⟩
  · exact ⟨(1, b, c, d), _, rfl, (h.1 b (mem_allZ7 b) c (mem_allZ7 c) d (mem_allZ7 d)).resolve_left hne⟩
  · exact ⟨(0, 1, c, d), _, rfl, ((h.2 c (mem_allZ7 c)).resolve_left hne) d (mem_allZ7 d)⟩

lemma allNormForallW_spec {α : Type} {w1 : List (List (List α))} {w0 : List (List α)}
    {P : Mat4 → α → Bool} (h : allNormForallW w1 w0 P = true) (g : PGL27) :
    ∃ u : Mat4, ∃ hu : detM u ≠ 0, toPGL u hu = g ∧ ∃ w : α, P u w = true := by
  simp only [allNormForallW, Bool.and_eq_true] at h
  rcases exists_norm_mat g with ⟨b, c, d, hne, rfl⟩ | ⟨c, d, hne, rfl⟩
  · obtain ⟨wb, _, hwb⟩ := zipAll_spec h.1 b (mem_allZ7 b)
    obtain ⟨wc, _, hwc⟩ := zipAll_spec hwb c (mem_allZ7 c)
    obtain ⟨wd, _, hwd⟩ := zipAll_spec hwc d (mem_allZ7 d)
    simp only [Bool.or_eq_true, beq_iff_eq] at hwd
    exact ⟨(1, b, c, d), _, rfl, wd, hwd.resolve_left hne⟩
  · obtain ⟨wc, _, hwc⟩ := zipAll_spec h.2 c (mem_allZ7 c)
    simp only [Bool.or_eq_true, beq_iff_eq] at hwc
    obtain ⟨wd, _, hwd⟩ := zipAll_spec (hwc.resolve_left hne) d (mem_allZ7 d)
    exact ⟨(0, 1, c, d), _, rfl, wd, hwd⟩

-- ===================== FINITE SUBGROUP UTILITIES =====================

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  have hsub : Nat.card (A.subgroupOf B) = Nat.card B := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcard]
  have hmul := Subgroup.card_mul_index (A.subgroupOf B)
  rw [hsub] at hmul
  have hpos : 0 < Nat.card B := Nat.card_pos
  have hidx : (A.subgroupOf B).index = 1 := by
    have : Nat.card B * (A.subgroupOf B).index = Nat.card B * 1 := by simpa using hmul
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have htop : A.subgroupOf B = ⊤ := Subgroup.index_eq_one.mp hidx
  apply le_antisymm hle
  intro x hx
  have : (⟨x, hx⟩ : B) ∈ A.subgroupOf B := by rw [htop]; trivial
  exact this

lemma card_H : Nat.card H = 2 := by
  rw [← K_zero_eq_H, K_card]; rfl

lemma not_isOrd7M_of_mem {L : Subgroup PGL27} (h7 : ¬ 7 ∣ Nat.card L)
    (u : Mat4) (hu : detM u ≠ 0) (hmem : toPGL u hu ∈ L) (ho : isOrd7M u = true) : False := by
  apply h7
  let x : L := ⟨toPGL u hu, hmem⟩
  have hord : orderOf x = 7 := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_eq_seven_of_isOrd7M u hu ho
  rw [← hord]
  exact orderOf_dvd_natCard x

lemma card_sub_dvd_of_le {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (hle : A ≤ B) :
    Nat.card A ∣ Nat.card B := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
  exact Subgroup.card_subgroup_dvd_card (A.subgroupOf B)

lemma card_sub_lt_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hne : A ≠ B) : Nat.card A < Nat.card B := by
  have hdvd := card_sub_dvd_of_le hle
  have hpos : 0 < Nat.card B := Nat.card_pos
  have hle_c : Nat.card A ≤ Nat.card B := Nat.le_of_dvd hpos hdvd
  rcases eq_or_lt_of_le hle_c with heq | hlt
  · exact False.elim (hne (subgroup_eq_of_le_of_card_eq hle heq))
  · exact hlt

lemma factorization_prime_pow_mul {p k m : ℕ} (hp : Nat.Prime p) (hm : m ≠ 0) (hnd : ¬ p ∣ m) :
    (p ^ k * m).factorization p = k := by
  rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd,
    add_zero]

-- ===================== CASE 1: 7 ∣ Nat.card L → L = K 34 ∨ L = K 35 =====================

def ord7Check : Bool :=
  allNormForall fun u =>
    !isOrd7M u ||
    ((!(List.range 7).any fun k => eqM (mulM (mulM hM u) hM) (powM u k)) &&
     ([1, 2, 3, 4, 5, 6].any fun k => isOrd3M (mulM hM (powM u k))))

lemma ord7Check_true : ord7Check = true := by decide

lemma case1_seven_dvd {L : Subgroup PGL27} (hH : H ≤ L) (h7 : 7 ∣ Nat.card L) :
    ∃ i : Fin 36, K i = L := by
  have _ : Fintype L := Fintype.ofFinite L
  have h7' : 7 ∣ Fintype.card L := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨⟨g, hgL⟩, hord_sub⟩ := exists_prime_orderOf_dvd_card 7 h7'
  have hord_g : orderOf g = 7 := (Subgroup.orderOf_coe ⟨g, hgL⟩).trans hord_sub
  obtain ⟨u, hdu, rfl, hcheck⟩ := allNormForall_spec ord7Check_true g
  have hg7 : (toPGL u hdu) ^ 7 = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one _
  have hgne : toPGL u hdu ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hord_g; omega
  have his7 : isOrd7M u = true := (ord7_iff u hdu).mp ⟨hg7, hgne⟩
  simp only [his7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, List.any_eq_true] at hcheck
  rcases hcheck with ⟨hconj_not, ⟨k, _, hk3⟩⟩
  have hgPSL : toPGL u hdu ∈ PSL27 := by
    change signHom (toPGL u hdu) = 1
    have hs7 : (signHom (toPGL u hdu)) ^ 7 = 1 := by rw [← map_pow, hg7, map_one]
    rcases Int.units_eq_one_or (signHom (toPGL u hdu)) with h | h
    · exact h
    · rw [h] at hs7
      have : (-1 : ℤˣ) ^ 7 ≠ 1 := by decide
      exact False.elim (this hs7)
  let M : Subgroup PGL27 := H ⊔ Subgroup.zpowers (toPGL u hdu)
  have hHM : H ≤ M := le_sup_left
  have hZM : Subgroup.zpowers (toPGL u hdu) ≤ M := le_sup_right
  have hML : M ≤ L := sup_le hH (Subgroup.zpowers_le.mpr hgL)
  have hMPSL : M ≤ PSL27 := sup_le (by rw [H_le_iff]; exact hG_mem_PSL27) (Subgroup.zpowers_le.mpr hgPSL)
  have hM_dvd : Nat.card M ∣ 168 := by
    rw [← card_psl27]; exact card_sub_dvd_of_le hMPSL
  have h2M : 2 ∣ Nat.card M := by rw [← card_H]; exact card_sub_dvd_of_le hHM
  have h7M : 7 ∣ Nat.card M := by
    have : Nat.card (Subgroup.zpowers (toPGL u hdu)) = 7 := by rw [Nat.card_zpowers, hord_g]
    rw [← this]; exact card_sub_dvd_of_le hZM
  have h3M : 3 ∣ Nat.card M := by
    have hdk : detM (mulM hM (powM u k)) ≠ 0 := by
      rw [detM_mul, detM_pow]; exact mul_ne_zero detM_hM (pow_ne_zero k hdu)
    have hmem : toPGL (mulM hM (powM u k)) hdk ∈ M := by
      rw [toPGL_mul hM (powM u k) detM_hM (by rw [detM_pow]; exact pow_ne_zero k hdu),
        toPGL_pow u hdu k]
      exact M.mul_mem (hHM (Subgroup.mem_zpowers hG))
        (hZM (Subgroup.npow_mem_zpowers (toPGL u hdu) k))
    let y : M := ⟨toPGL (mulM hM (powM u k)) hdk, hmem⟩
    have hy3 : orderOf y = 3 := by
      rw [← Subgroup.orderOf_coe]; exact orderOf_eq_three_of_isOrd3M _ hdk hk3
    rw [← hy3]; exact orderOf_dvd_natCard y
  have h42M : 42 ∣ Nat.card M := by
    have h6 : 6 ∣ Nat.card M := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2M h3M
    exact (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6 h7M
  have hM_cases : Nat.card M = 42 ∨ Nat.card M = 84 ∨ Nat.card M = 168 := by
    obtain ⟨q, hq⟩ := h42M
    have hq_dvd : q ∣ 4 := by
      rw [hq] at hM_dvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 42)).mp hM_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · rw [mul_zero] at hq; exact absurd hq (ne_of_gt Nat.card_pos)
      · exact hp
    have hle := Nat.le_of_dvd (by decide) hq_dvd
    interval_cases q <;> simp_all
  have hfac7 : (Nat.card M).factorization 7 = 1 := by
    rcases hM_cases with h | h | h <;> rw [h]
    · rw [show (42 : ℕ) = 7 ^ 1 * 6 by decide]
      exact factorization_prime_pow_mul (by decide) (by decide) (by decide)
    · rw [show (84 : ℕ) = 7 ^ 1 * 12 by decide]
      exact factorization_prime_pow_mul (by decide) (by decide) (by decide)
    · rw [show (168 : ℕ) = 7 ^ 1 * 24 by decide]
      exact factorization_prime_pow_mul (by decide) (by decide) (by decide)
  let g2 : PGL27 := hG * toPGL u hdu * hG⁻¹
  have hg2M : g2 ∈ M :=
    M.mul_mem (M.mul_mem (hHM (Subgroup.mem_zpowers hG)) (hZM (Subgroup.mem_zpowers (toPGL u hdu))))
      (M.inv_mem (hHM (Subgroup.mem_zpowers hG)))
  have hord_g2 : orderOf g2 = 7 := by
    have hinj := orderOf_injective (MulAut.conj hG).toMonoidHom (MulAut.conj hG).injective (toPGL u hdu)
    exact hinj.trans hord_g
  let P1_sub : Subgroup M := (Subgroup.zpowers (toPGL u hdu)).subgroupOf M
  let P2_sub : Subgroup M := (Subgroup.zpowers g2).subgroupOf M
  have hcardP1 : Nat.card P1_sub = 7 ^ (Nat.card M).factorization 7 := by
    rw [hfac7, pow_one, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZM).toEquiv,
      Nat.card_zpowers, hord_g]
  have hcardP2 : Nat.card P2_sub = 7 ^ (Nat.card M).factorization 7 := by
    rw [hfac7, pow_one,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hg2M)).toEquiv,
      Nat.card_zpowers, hord_g2]
  let S1 : Sylow 7 M := Sylow.ofCard P1_sub hcardP1
  let S2 : Sylow 7 M := Sylow.ofCard P2_sub hcardP2
  have hS12 : S1 ≠ S2 := by
    intro heq
    have hmem1 : (⟨g2, hg2M⟩ : M) ∈ (S1 : Subgroup M) := by
      rw [heq]; exact Subgroup.mem_zpowers g2
    have hmem_z : g2 ∈ Subgroup.zpowers (toPGL u hdu) := hmem1
    rw [Subgroup.mem_zpowers_iff] at hmem_z
    obtain ⟨n, hn⟩ := hmem_z
    have hmod : (toPGL u hdu) ^ n = (toPGL u hdu) ^ (n % 7).toNat := by
      have hnonneg : 0 ≤ n % (7 : ℤ) := Int.emod_nonneg n (by decide)
      have hdiv : (toPGL u hdu) ^ (n % (7 : ℤ)) = (toPGL u hdu) ^ (n % (7 : ℤ)).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
      have hsplit : n = 7 * (n / 7) + n % 7 := by omega
      conv_lhs => rw [hsplit]
      rw [zpow_add, zpow_mul, ← hdiv]
      have h7z : (toPGL u hdu) ^ (7 : ℤ) = 1 := by simpa using hg7
      rw [h7z, one_zpow, one_mul]
    rw [hmod] at hn
    have hk_lt : (n % (7 : ℤ)).toNat < 7 := by
      have hlt : n % (7 : ℤ) < 7 := Int.emod_lt_of_pos n (by decide)
      omega
    have hfalse := hconj_not (n % (7 : ℤ)).toNat (List.mem_range.mpr hk_lt)
    have hdk : detM (mulM (mulM hM u) hM) ≠ 0 := by
      rw [detM_mul, detM_mul]; exact mul_ne_zero (mul_ne_zero detM_hM hdu) detM_hM
    have heq_pgl : toPGL (mulM (mulM hM u) hM) hdk =
        toPGL (powM u (n % (7 : ℤ)).toNat) (by rw [detM_pow]; exact pow_ne_zero _ hdu) := by
      rw [toPGL_mul (mulM hM u) hM (by rw [detM_mul]; exact mul_ne_zero detM_hM hdu) detM_hM,
        toPGL_mul hM u detM_hM hdu, toPGL_pow u hdu]
      change hG * toPGL u hdu * hG = _
      change toPGL u hdu ^ (n % (7 : ℤ)).toNat = hG * toPGL u hdu * hG⁻¹ at hn
      rw [hG_inv] at hn
      exact hn.symm
    exact hfalse ((toPGL_eq_iff _ _ _ _).mp heq_pgl)
  have hn7_ge2 : 2 ≤ Nat.card (Sylow 7 M) := by
    open Classical in
    have _ : Fintype (Sylow 7 M) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hsub : ({S1, S2} : Finset (Sylow 7 M)) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hS12] at hc
    exact hc
  have hn7_mod : Nat.card (Sylow 7 M) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 M
  have hn7_dvd : Nat.card (Sylow 7 M) ∣ P1_sub.index := Sylow.card_dvd_index S1
  have hP1_idx : 7 * P1_sub.index = Nat.card M := by
    have h := Subgroup.card_mul_index P1_sub
    rw [hcardP1, hfac7, pow_one] at h
    exact h
  have hM_card : Nat.card M = 168 := by
    rcases hM_cases with h42 | h84 | h168
    · rw [h42] at hP1_idx
      have hidx6 : P1_sub.index = 6 := by omega
      rw [hidx6] at hn7_dvd
      have hle := Nat.le_of_dvd (by decide) hn7_dvd
      rw [Nat.ModEq] at hn7_mod
      omega
    · rw [h84] at hP1_idx
      have hidx12 : P1_sub.index = 12 := by omega
      rw [hidx12] at hn7_dvd
      have hle := Nat.le_of_dvd (by decide) hn7_dvd
      rw [Nat.ModEq] at hn7_mod
      have h8 : Nat.card (Sylow 7 M) = 8 := by omega
      rw [h8] at hn7_dvd
      exact absurd hn7_dvd (by decide)
    · exact h168
  have hM_eq_PSL : M = PSL27 := subgroup_eq_of_le_of_card_eq hMPSL (by rw [hM_card, card_psl27])
  have hPSL_le : PSL27 ≤ L := hM_eq_PSL ▸ hML
  have h168_dvd : 168 ∣ Nat.card L := by rw [← card_psl27]; exact card_sub_dvd_of_le hPSL_le
  have hL_dvd : Nat.card L ∣ 336 := by
    rw [← card_pgl27]; exact Subgroup.card_subgroup_dvd_card L
  obtain ⟨r, hr⟩ := h168_dvd
  have hr_dvd : r ∣ 2 := by
    rw [hr] at hL_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 168)).mp hL_dvd
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hp
    · rw [mul_zero] at hr; exact absurd hr (ne_of_gt Nat.card_pos)
    · exact hp
  have hr_cases : r = 1 ∨ r = 2 := by
    have hle := Nat.le_of_dvd (by decide) hr_dvd
    omega
  rcases hr_cases with rfl | rfl
  · refine ⟨⟨34, by decide⟩, ?_⟩
    change PSL27 = L
    exact subgroup_eq_of_le_of_card_eq hPSL_le (by rw [card_psl27, hr])
  · refine ⟨⟨35, by decide⟩, ?_⟩
    have htop : K ⟨35, by decide⟩ = ⊤ := by simp [K]
    rw [htop]
    exact (subgroup_eq_of_le_of_card_eq le_top (by rw [hr, Subgroup.card_top, card_pgl27])).symm

-- ===================== CASE 2: ¬ 7 ∣ |L| ∧ ¬ 3 ∣ |L| → L = K i (i ∈ S2) =====================

def sylow2List : List (Fin 34) :=
  [⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩]

def s2List : List (Fin 34) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
   ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
   ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩,
   ⟨26, by decide⟩, ⟨27, by decide⟩]

def sylow2ConjValid : Bool :=
  allNormForall fun u =>
    !memMatList (subMats ⟨23, by decide⟩) (mulM (mulM (invM u) hM) u) ||
    sylow2List.any fun j =>
      (hM :: subGens ⟨23, by decide⟩).all fun v =>
        memMatList (subMats j) (mulM (mulM u v) (invM u))

lemma sylow2ConjValid_true : sylow2ConjValid = true := by decide

def s2Words (i : Fin 34) (u : Mat4) : List Mat4 :=
  let Ki := subMats i
  let W1 := Ki.map (fun a => mulM a u)
  let W2 := W1.flatMap (fun w => (Ki ++ W1).map (fun x => mulM w x))
  let W3 := if i.val == 0 then W1.flatMap (fun w => W2.map (fun x => mulM w x)) else []
  Ki ++ W1 ++ W2 ++ W3

def s2SmallList : List (Fin 34) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

def s2SmallStepValid : Bool :=
  s2SmallList.all fun i =>
    sylow2List.all fun j =>
      !le36 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ||
      (subMats j).all fun u =>
        memMatList (subMats i) u ||
        let W := s2Words i u
        s2List.any fun i' =>
          (subSize ⟨i.val, by omega⟩ < subSize ⟨i'.val, by omega⟩) &&
          (subGens i').all fun g => W.any fun w => eqM w g

lemma s2SmallStepValid_true : s2SmallStepValid = true := by decide

lemma s2Words_mem {L : Subgroup PGL27} {i : Fin 34} {u : Mat4} (hdu : detM u ≠ 0)
    (hKi : subK i ≤ L) (huL : toPGL u hdu ∈ L) :
    ∀ w ∈ s2Words i u, ∃ hdw : detM w ≠ 0, toPGL w hdw ∈ L := by
  have hKi_mem : ∀ a ∈ subMats i, ∃ hda : detM a ≠ 0, toPGL a hda ∈ L := fun a ha =>
    ⟨subMats_det_ne_zero i a ha, hKi (toPGL_mem_subK_of_mem i a ha)⟩
  have hW1_mem : ∀ w ∈ (subMats i).map (fun a => mulM a u), ∃ hdw : detM w ≠ 0, toPGL w hdw ∈ L := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨hda, haL⟩ := hKi_mem a ha
    refine ⟨by rw [detM_mul]; exact mul_ne_zero hda hdu, ?_⟩
    rw [toPGL_mul a u hda hdu]
    exact L.mul_mem haL huL
  have hW2_mem : ∀ w ∈ ((subMats i).map (fun a => mulM a u)).flatMap
      (fun w => (subMats i ++ (subMats i).map (fun a => mulM a u)).map (fun x => mulM w x)),
      ∃ hdw : detM w ≠ 0, toPGL w hdw ∈ L := by
    intro w hw
    rw [List.mem_flatMap] at hw
    obtain ⟨w1, hw1, hx⟩ := hw
    rw [List.mem_map] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨hd1, hw1L⟩ := hW1_mem w1 hw1
    have hxL : ∃ hdx : detM x ≠ 0, toPGL x hdx ∈ L := by
      rw [List.mem_append] at hx
      rcases hx with ha | hw'
      · exact hKi_mem x ha
      · exact hW1_mem x hw'
    obtain ⟨hdx, hxL'⟩ := hxL
    refine ⟨by rw [detM_mul]; exact mul_ne_zero hd1 hdx, ?_⟩
    rw [toPGL_mul w1 x hd1 hdx]
    exact L.mul_mem hw1L hxL'
  intro w hw
  unfold s2Words at hw
  simp only [List.mem_append] at hw
  rcases hw with ((ha | hw1) | hw2) | hw3
  · exact hKi_mem w ha
  · exact hW1_mem w hw1
  · exact hW2_mem w hw2
  · split_ifs at hw3 with hi0
    · rw [List.mem_flatMap] at hw3
      obtain ⟨w1, hw1, hx⟩ := hw3
      rw [List.mem_map] at hx
      obtain ⟨w2, hw2, rfl⟩ := hx
      obtain ⟨hd1, hw1L⟩ := hW1_mem w1 hw1
      obtain ⟨hd2, hw2L⟩ := hW2_mem w2 hw2
      refine ⟨by rw [detM_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
      rw [toPGL_mul w1 w2 hd1 hd2]
      exact L.mul_mem hw1L hw2L
    · cases hw3

lemma s2List_cases : ∀ i ∈ s2List,
    i ∈ s2SmallList ∨ subSize ⟨i.val, by omega⟩ = 8 ∨ subSize ⟨i.val, by omega⟩ = 16 := by
  decide

lemma sylow2_card : ∀ j ∈ sylow2List, subSize ⟨j.val, by omega⟩ = 16 := by decide

lemma case2_two_group {L : Subgroup PGL27} (hH : H ≤ L)
    (h7 : ¬ 7 ∣ Nat.card L) (h3 : ¬ 3 ∣ Nat.card L) :
    ∃ i : Fin 36, K i = L := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hL_dvd_336 : Nat.card L ∣ 336 := by
    rw [← card_pgl27]; exact Subgroup.card_subgroup_dvd_card L
  have hcop3 : Nat.Coprime (Nat.card L) 3 :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3 |>.symm
  have hcop7 : Nat.Coprime (Nat.card L) 7 :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7 |>.symm
  have hL_dvd_16 : Nat.card L ∣ 16 := by
    have h1 : Nat.card L ∣ 16 * 3 * 7 := hL_dvd_336
    have h2 : Nat.card L ∣ 16 * 3 := hcop7.dvd_of_dvd_mul_right h1
    exact hcop3.dvd_of_dvd_mul_right h2
  have hp2 : IsPGroup 2 L := by
    have hpos : 0 < Nat.card L := Nat.card_pos
    have hle := Nat.le_of_dvd (by decide) hL_dvd_16
    have hex : ∃ k : ℕ, Nat.card L = 2 ^ k := by
      have : Nat.card L = 1 ∨ Nat.card L = 2 ∨ Nat.card L = 4 ∨ Nat.card L = 8 ∨ Nat.card L = 16 := by
        interval_cases (Nat.card L) <;> simp_all
      rcases this with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨k, hk⟩ := hex
    exact IsPGroup.of_card hk
  obtain ⟨P, hLP⟩ := hp2.exists_le_sylow
  have hfac2 : (Nat.card PGL27).factorization 2 = 4 := by
    rw [card_pgl27, show (336 : ℕ) = 2 ^ 4 * 21 by decide]
    exact factorization_prime_pow_mul (by decide) (by decide) (by decide)
  let P0 : Sylow 2 PGL27 := Sylow.ofCard (K ⟨23, by decide⟩) (by rw [K_card, hfac2]; decide)
  obtain ⟨g, hgP⟩ := MulAction.exists_smul_eq PGL27 P0 P
  obtain ⟨u, hdu, rfl, hconj_u⟩ := allNormForall_spec sylow2ConjValid_true g
  have hsmul_mem : ∀ x : PGL27, x ∈ (P : Subgroup PGL27) ↔
      (toPGL u hdu)⁻¹ * x * toPGL u hdu ∈ subK ⟨23, by decide⟩ := by
    intro x
    rw [← hgP, Sylow.smul_def, Sylow.pointwise_smul_def,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change (MulAut.conj (toPGL u hdu))⁻¹ x ∈ K ⟨23, by decide⟩ ↔ _
    simp [K, MulAut.conj_symm_apply, mul_assoc]
  have hh_in_23 : memMatList (subMats ⟨23, by decide⟩) (mulM (mulM (invM u) hM) u) = true := by
    have h1 : (toPGL u hdu)⁻¹ * hG * toPGL u hdu ∈ subK ⟨23, by decide⟩ :=
      (hsmul_mem hG).mp (hLP ((H_le_iff L).mp hH))
    have hd_conj : detM (mulM (mulM (invM u) hM) u) ≠ 0 := by
      rw [detM_mul, detM_mul, detM_inv]; exact mul_ne_zero (mul_ne_zero hdu detM_hM) hdu
    have heq : toPGL (mulM (mulM (invM u) hM) u) hd_conj = (toPGL u hdu)⁻¹ * hG * toPGL u hdu := by
      rw [toPGL_mul (mulM (invM u) hM) u (by rw [detM_mul, detM_inv]; exact mul_ne_zero hdu detM_hM) hdu,
        toPGL_mul (invM u) hM (by rw [detM_inv]; exact hdu) detM_hM, toPGL_inv u hdu]
      rfl
    rw [← mem_subK_toPGL ⟨23, by decide⟩ _ hd_conj, heq]
    exact h1
  simp only [hh_in_23, Bool.not_true, Bool.false_or, List.any_eq_true, List.all_eq_true] at hconj_u
  obtain ⟨j, hj_mem, hj_all⟩ := hconj_u
  have hP_le_Kj : (P : Subgroup PGL27) ≤ subK j := by
    let Q : Subgroup PGL27 := (subK j).map (MulAut.conj (toPGL u hdu)⁻¹).toMonoidHom
    have h23_le_Q : subK ⟨23, by decide⟩ ≤ Q := by
      have hconj_in_Q : ∀ v, v ∈ hM :: subGens ⟨23, by decide⟩ → ∀ hdv : detM v ≠ 0, toPGL v hdv ∈ Q := by
        intro v hv hdv
        have hd_c : detM (mulM (mulM u v) (invM u)) ≠ 0 := by
          rw [detM_mul, detM_mul, detM_inv]; exact mul_ne_zero (mul_ne_zero hdu hdv) hdu
        have hmem_j : toPGL (mulM (mulM u v) (invM u)) hd_c ∈ subK j :=
          (mem_subK_toPGL j _ hd_c).mpr (hj_all v hv)
        refine ⟨toPGL (mulM (mulM u v) (invM u)) hd_c, hmem_j, ?_⟩
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          toPGL_mul (mulM u v) (invM u) (by rw [detM_mul]; exact mul_ne_zero hdu hdv)
            (by rw [detM_inv]; exact hdu),
          toPGL_mul u v hdu hdv, toPGL_inv u hdu]
        group
      refine subK_le_of_gens ⟨23, by decide⟩ ?_ (fun s hs hds => hconj_in_Q s (List.mem_cons_of_mem hM hs) hds)
      rw [H_le_iff]
      exact hconj_in_Q hM List.mem_cons_self detM_hM
    intro x hx
    have hxQ : (toPGL u hdu)⁻¹ * x * toPGL u hdu ∈ Q := h23_le_Q ((hsmul_mem x).mp hx)
    obtain ⟨y, hyj, hy_eq⟩ := hxQ
    have hxy : y = x := by
      have h1 : (toPGL u hdu)⁻¹ * y * ((toPGL u hdu)⁻¹)⁻¹ = (toPGL u hdu)⁻¹ * x * toPGL u hdu := hy_eq
      rw [inv_inv] at h1
      exact mul_left_cancel (mul_right_cancel h1)
    rwa [← hxy]
  have hL_le_Kj : L ≤ subK j := le_trans hLP hP_le_Kj
  open Classical in
  let S : Finset (Fin 34) := s2List.toFinset.filter (fun i => subK i ≤ L)
  have h0_mem : (⟨0, by decide⟩ : Fin 34) ∈ S := by
    simp only [S, Finset.mem_filter, List.mem_toFinset]
    refine ⟨by decide, ?_⟩
    have h0 : subK ⟨0, by decide⟩ = H := K_zero_eq_H
    rw [h0]; exact hH
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun i => subSize ⟨i.val, by omega⟩) ⟨_, h0_mem⟩
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hiS
  rcases hiS with ⟨hi_s2, hi_le⟩
  by_cases heq : subK i = L
  · exact ⟨⟨i.val, by omega⟩, by simpa [K, i.isLt] using heq⟩
  · have hKj_card : Nat.card (subK j) = 16 := by
      rw [subK_card]; exact sylow2_card j hj_mem
    rcases s2List_cases i hi_s2 with hi_small | hi8 | hi16
    · have hex_x : ∃ x ∈ L, x ∉ subK i := by
        by_contra hall; push Not at hall
        exact heq (le_antisymm hi_le hall)
      obtain ⟨x, hxL, hxnot⟩ := hex_x
      have hxKj : x ∈ subK j := hL_le_Kj hxL
      obtain ⟨v, hv_mem, rfl⟩ := exists_mem_subMats_of_mem_subK j hxKj
      have hdv := subMats_det_ne_zero j v hv_mem
      have hv_not : memMatList (subMats i) v = false := by
        rw [Bool.eq_false_iff]; intro ht
        exact hxnot ((mem_subK_toPGL i v hdv).mpr ht)
      have hle_ij : le36 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true := by
        rw [← K_le_iff]
        simpa [K, i.isLt, j.isLt] using le_trans hi_le hL_le_Kj
      have hstep := s2SmallStepValid_true
      simp only [s2SmallStepValid, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
      have hs1 := hstep i hi_small j hj_mem
      rcases hs1 with hbad | hs2
      · rw [hle_ij] at hbad; cases hbad
      have hs3 := hs2 v hv_mem
      rcases hs3 with hbad | ⟨i', hi'_s2, hsz_lt, hgens_hit⟩
      · rw [hv_not] at hbad; cases hbad
      have hi'_le : subK i' ≤ L := by
        refine subK_le_of_gens i' hH ?_
        intro s hs hds
        obtain ⟨w, hw, heqw⟩ := hgens_hit s hs
        obtain ⟨hdw, hwL⟩ := s2Words_mem hdv hi_le hxL w hw
        have hEq : toPGL w hdw = toPGL s hds := (toPGL_eq_iff w s hdw hds).mpr heqw
        rwa [← hEq]
      have hi'_S : i' ∈ S := by
        simp only [S, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hi'_s2, hi'_le⟩
      have hcontra := himax i' hi'_S
      omega
    · have hlt : 8 < Nat.card L := by
        have h := card_sub_lt_of_lt hi_le heq
        rwa [subK_card, hi8] at h
      have hL16 : Nat.card L = 16 := by
        have hle := Nat.le_of_dvd (by decide) hL_dvd_16
        interval_cases (Nat.card L) <;> simp_all
      exact ⟨⟨j.val, by omega⟩, by
        simpa [K, j.isLt] using (subgroup_eq_of_le_of_card_eq hL_le_Kj (by rw [hL16, hKj_card])).symm⟩
    · have hle_card : Nat.card L ≤ 16 := by
        rw [← hKj_card]; exact Nat.le_of_dvd Nat.card_pos (card_sub_dvd_of_le hL_le_Kj)
      have hge_card : 16 ≤ Nat.card L := by
        have h := Nat.le_of_dvd Nat.card_pos (card_sub_dvd_of_le hi_le)
        rwa [subK_card, hi16] at h
      exact False.elim (heq (subgroup_eq_of_le_of_card_eq hi_le (by rw [subK_card, hi16]; omega)))

-- ===================== CASE 3: ¬ 7 ∣ |L| ∧ 3 ∣ |L| → L = K i (i ∈ S3) =====================

def s3List : List (Fin 34) :=
  [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
   ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩,
   ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩]

def s3OverReps (r : Fin 34) : List (Fin 34) :=
  match r.val with
  | 6 => [⟨21, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩]
  | 17 => [⟨29, by decide⟩]
  | _ => []

def words3 (u : Mat4) : List Mat4 :=
  let base := [oneM, hM, u, mulM u u]
  let w1 := base.flatMap (fun a => base.map (fun b => mulM a b))
  w1.flatMap (fun a => base.map (fun b => mulM a b))

def ord3StepValid : Bool :=
  allNormForall fun u =>
    !isOrd3M u ||
    let W := words3 u
    W.any isOrd7M ||
    s3List.any fun i => (subGens i).all fun g => W.any fun w => eqM w g

lemma ord3StepValid_true : ord3StepValid = true := by decide

lemma words3_mem {L : Subgroup PGL27} {u : Mat4} (hdu : detM u ≠ 0)
    (hH : H ≤ L) (huL : toPGL u hdu ∈ L) :
    ∀ w ∈ words3 u, ∃ hdw : detM w ≠ 0, toPGL w hdw ∈ L := by
  have hbase : ∀ a ∈ [oneM, hM, u, mulM u u], ∃ hda : detM a ≠ 0, toPGL a hda ∈ L := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨detM_one, by rw [toPGL_one]; exact L.one_mem⟩
    · exact ⟨detM_hM, (H_le_iff L).mp hH⟩
    · exact ⟨hdu, huL⟩
    · refine ⟨by rw [detM_mul]; exact mul_ne_zero hdu hdu, ?_⟩
      rw [toPGL_mul u u hdu hdu]; exact L.mul_mem huL huL
  intro w hw
  unfold words3 at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨a, ha, hb⟩ := hw
  rw [List.mem_flatMap] at ha
  obtain ⟨a1, ha1, ha2⟩ := ha
  rw [List.mem_map] at ha2 hb
  obtain ⟨a2, ha2', rfl⟩ := ha2
  obtain ⟨b, hb', rfl⟩ := hb
  obtain ⟨hd1, h1L⟩ := hbase a1 ha1
  obtain ⟨hd2, h2L⟩ := hbase a2 ha2'
  obtain ⟨hdb, hbL⟩ := hbase b hb'
  have hd12 : detM (mulM a1 a2) ≠ 0 := by rw [detM_mul]; exact mul_ne_zero hd1 hd2
  refine ⟨by rw [detM_mul]; exact mul_ne_zero hd12 hdb, ?_⟩
  rw [toPGL_mul (mulM a1 a2) b hd12 hdb, toPGL_mul a1 a2 hd1 hd2]
  exact L.mul_mem (L.mul_mem h1L h2L) hbL

-- N_G(H) conjugation to the 5 orbit representatives [6, 17, 18, 28, 29] (fast: only 14 overgroup pairs!)
def s3ConjValid : Bool :=
  s3List.all fun i =>
    let p := s3ConjRep i
    let r := p.1
    let n := p.2
    (detM n != 0) &&
    s3Reps.any (fun r0 => r0 == r) &&
    eqM (mulM (mulM n hM) (invM n)) hM &&
    (subSize ⟨i.val, by omega⟩ == subSize ⟨r.val, by omega⟩) &&
    (subMats i).all (fun v => memMatList (subMats r) (mulM (mulM n v) (invM n))) &&
    (s3OverReps r).all (fun j =>
      (subSize ⟨r.val, by omega⟩ < subSize ⟨j.val, by omega⟩) &&
      s3List.any fun j' =>
        (subSize ⟨j'.val, by omega⟩ == subSize ⟨j.val, by omega⟩) &&
        (subMats j).all fun v => memMatList (subMats j') (mulM (mulM (invM n) v) n))

lemma s3ConjValid_true : s3ConjValid = true := by decide

-- Explicit O(1)-witness checker for each of the 5 S3 orbit reps r ∈ [6, 17, 18, 28, 29]
def s3WitOk (r : Fin 34) (u : Mat4) (w : S3Wit) : Bool :=
  let Kr := subMats r
  let tag := w.1
  let x := w.2.1
  let y := w.2.2
  if tag == 0 then
    if hx : x < Kr.length then eqM Kr[x] u else false
  else if tag == 1 then
    if hx : x < Kr.length then isOrd7M (mulM Kr[x] u) else false
  else if tag == 2 then
    if hx : x < Kr.length then
      if hy : y < Kr.length then isOrd7M (mulM (mulM Kr[x] u) (mulM Kr[y] u)) else false
    else false
  else
    let overs := s3OverReps r
    if hx : x < overs.length then
      let j := overs[x]
      let W1 := Kr.map (fun a => mulM a u)
      (subGens j).all fun g =>
        memMatList Kr g ||
        W1.any (fun w1 => eqM w1 g) ||
        W1.any (fun w1 => W1.any (fun w2 => eqM (mulM w1 w2) g))
    else false

lemma s3Rep6_valid : allNormForallW s3Wit1_6 s3Wit0_6 (s3WitOk ⟨6, by decide⟩) = true := by decide
lemma s3Rep17_valid : allNormForallW s3Wit1_17 s3Wit0_17 (s3WitOk ⟨17, by decide⟩) = true := by decide
lemma s3Rep18_valid : allNormForallW s3Wit1_18 s3Wit0_18 (s3WitOk ⟨18, by decide⟩) = true := by decide
lemma s3Rep28_valid : allNormForallW s3Wit1_28 s3Wit0_28 (s3WitOk ⟨28, by decide⟩) = true := by decide
lemma s3Rep29_valid : allNormForallW s3Wit1_29 s3Wit0_29 (s3WitOk ⟨29, by decide⟩) = true := by decide

lemma s3Rep_exists_wit (r : Fin 34) (hr : r ∈ s3Reps) (g' : PGL27) :
    ∃ v : Mat4, ∃ hdv : detM v ≠ 0, toPGL v hdv = g' ∧ ∃ w : S3Wit, s3WitOk r v w = true := by
  simp only [s3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact allNormForallW_spec s3Rep6_valid g'
  · exact allNormForallW_spec s3Rep17_valid g'
  · exact allNormForallW_spec s3Rep18_valid g'
  · exact allNormForallW_spec s3Rep28_valid g'
  · exact allNormForallW_spec s3Rep29_valid g'

lemma case3_three_dvd {L : Subgroup PGL27} (hH : H ≤ L)
    (h7 : ¬ 7 ∣ Nat.card L) (h3 : 3 ∣ Nat.card L) :
    ∃ i : Fin 36, K i = L := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fintype L := Fintype.ofFinite L
  have h3' : 3 ∣ Fintype.card L := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨⟨c, hcL⟩, hord_sub⟩ := exists_prime_orderOf_dvd_card 3 h3'
  have hord_c : orderOf c = 3 := (Subgroup.orderOf_coe ⟨c, hcL⟩).trans hord_sub
  obtain ⟨u, hdu, rfl, hstep3⟩ := allNormForall_spec ord3StepValid_true c
  have hc3 : (toPGL u hdu) ^ 3 = 1 := by rw [← hord_c]; exact pow_orderOf_eq_one _
  have hcne : toPGL u hdu ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hord_c; omega
  have his3 : isOrd3M u = true := (ord3_iff u hdu).mp ⟨hc3, hcne⟩
  simp only [his3, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true] at hstep3
  have hex_s3 : ∃ i ∈ s3List, subK i ≤ L := by
    rcases hstep3 with ⟨w, hw, hw7⟩ | ⟨i0, hi0, hgens0⟩
    · obtain ⟨hdw, hwL⟩ := words3_mem hdu hH hcL w hw
      exact False.elim (not_isOrd7M_of_mem h7 w hdw hwL hw7)
    · refine ⟨i0, hi0, subK_le_of_gens i0 hH ?_⟩
      intro s hs hds
      obtain ⟨w, hw, heqw⟩ := hgens0 s hs
      obtain ⟨hdw, hwL⟩ := words3_mem hdu hH hcL w hw
      have hEq : toPGL w hdw = toPGL s hds := (toPGL_eq_iff w s hdw hds).mpr heqw
      rwa [← hEq]
  open Classical in
  let S : Finset (Fin 34) := s3List.toFinset.filter (fun i => subK i ≤ L)
  obtain ⟨i0, hi0_mem, hi0_le⟩ := hex_s3
  have hi0_S : i0 ∈ S := by
    simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hi0_mem, hi0_le⟩
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun i => subSize ⟨i.val, by omega⟩) ⟨i0, hi0_S⟩
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hiS
  rcases hiS with ⟨hi_s3, hi_le⟩
  by_cases heq : subK i = L
  · exact ⟨⟨i.val, by omega⟩, by simpa [K, i.isLt] using heq⟩
  · exfalso
    let r : Fin 34 := (s3ConjRep i).1
    let nM : Mat4 := (s3ConjRep i).2
    have hcv := s3ConjValid_true
    simp only [s3ConjValid, List.all_eq_true, Bool.and_eq_true, bne_iff_ne,
      List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    have hcvi := hcv i hi_s3
    have hdn : detM nM ≠ 0 := hcvi.1.1.1.1.1
    have hr_rep : r ∈ s3Reps := by
      obtain ⟨r0, hr0, hr0_eq⟩ := hcvi.1.1.1.1.2
      change (s3ConjRep i).1 ∈ s3Reps
      rwa [← hr0_eq]
    have hnh : eqM (mulM (mulM nM hM) (invM nM)) hM = true := hcvi.1.1.1.2
    have hsz_ir : subSize ⟨i.val, by omega⟩ = subSize ⟨r.val, by omega⟩ := hcvi.1.1.2
    have hconj_ir : ∀ v ∈ subMats i, memMatList (subMats r) (mulM (mulM nM v) (invM nM)) = true :=
      hcvi.1.2
    have hconj_inv : ∀ j ∈ s3OverReps r,
        subSize ⟨r.val, by omega⟩ < subSize ⟨j.val, by omega⟩ ∧
        ∃ j' ∈ s3List, subSize ⟨j'.val, by omega⟩ = subSize ⟨j.val, by omega⟩ ∧
        ∀ v ∈ subMats j, memMatList (subMats j') (mulM (mulM (invM nM) v) nM) = true :=
      hcvi.2
    let n : PGL27 := toPGL nM hdn
    let L' : Subgroup PGL27 := L.map (MulAut.conj n).toMonoidHom
    have hL'_card : Nat.card L' = Nat.card L := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj n).toMonoidHom (MulAut.conj n).injective).symm.toEquiv]
    have h7' : ¬ 7 ∣ Nat.card L' := by rwa [hL'_card]
    have hH_L' : H ≤ L' := by
      rw [H_le_iff]
      refine ⟨hG, (H_le_iff L).mp hH, ?_⟩
      change n * hG * n⁻¹ = hG
      have hd_c : detM (mulM (mulM nM hM) (invM nM)) ≠ 0 := by
        rw [detM_mul, detM_mul, detM_inv]; exact mul_ne_zero (mul_ne_zero hdn detM_hM) hdn
      have h1 : toPGL (mulM (mulM nM hM) (invM nM)) hd_c = n * hG * n⁻¹ := by
        rw [toPGL_mul (mulM nM hM) (invM nM) (by rw [detM_mul]; exact mul_ne_zero hdn detM_hM)
            (by rw [detM_inv]; exact hdn),
          toPGL_mul nM hM hdn detM_hM, toPGL_inv nM hdn]
        rfl
      rw [← h1]
      exact (toPGL_eq_iff _ hM hd_c detM_hM).mpr hnh
    have hKr_eq_map : subK r = (subK i).map (MulAut.conj n).toMonoidHom := by
      symm
      apply subgroup_eq_of_le_of_card_eq
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨v, hv, rfl⟩ := exists_mem_subMats_of_mem_subK i hx
        have hdv := subMats_det_ne_zero i v hv
        have hd_c : detM (mulM (mulM nM v) (invM nM)) ≠ 0 := by
          rw [detM_mul, detM_mul, detM_inv]; exact mul_ne_zero (mul_ne_zero hdn hdv) hdn
        have h1 : (MulAut.conj n) (toPGL v hdv) = toPGL (mulM (mulM nM v) (invM nM)) hd_c := by
          rw [toPGL_mul (mulM nM v) (invM nM) (by rw [detM_mul]; exact mul_ne_zero hdn hdv)
              (by rw [detM_inv]; exact hdn),
            toPGL_mul nM v hdn hdv, toPGL_inv nM hdn]
          rfl
        rw [MulEquiv.coe_toMonoidHom, h1, mem_subK_toPGL r _ hd_c]
        exact hconj_ir v hv
      · rw [Nat.card_congr (Subgroup.equivMapOfInjective (subK i) (MulAut.conj n).toMonoidHom
            (MulAut.conj n).injective).symm.toEquiv, subK_card, subK_card, hsz_ir]
    have hKr_le : subK r ≤ L' := by
      rw [hKr_eq_map]; exact Subgroup.map_mono hi_le
    have hKr_ne : subK r ≠ L' := by
      intro heq'
      apply heq
      rw [hKr_eq_map] at heq'
      exact Subgroup.map_injective (MulAut.conj n).injective heq'
    have hex_g' : ∃ g' ∈ L', g' ∉ subK r := by
      by_contra hall; push Not at hall
      exact hKr_ne (le_antisymm hKr_le hall)
    obtain ⟨g', hg'L', hg'not⟩ := hex_g'
    obtain ⟨v, hdv, rfl, ⟨tag, x, y⟩, hwit⟩ := s3Rep_exists_wit r hr_rep g'
    have hW1_mem : ∀ w ∈ (subMats r).map (fun a => mulM a v), ∃ hdw : detM w ≠ 0, toPGL w hdw ∈ L' := by
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      have hda := subMats_det_ne_zero r a ha
      refine ⟨by rw [detM_mul]; exact mul_ne_zero hda hdv, ?_⟩
      rw [toPGL_mul a v hda hdv]
      exact L'.mul_mem (hKr_le (toPGL_mem_subK_of_mem r a ha)) hg'L'
    unfold s3WitOk at hwit
    dsimp only at hwit
    by_cases ht0 : tag == 0
    · simp only [ht0, ↓reduceIte] at hwit
      split_ifs at hwit with hx0
      have ha_mem : (subMats r)[x] ∈ subMats r := List.getElem_mem hx0
      have hda := subMats_det_ne_zero r (subMats r)[x] ha_mem
      have heq_v : toPGL (subMats r)[x] hda = toPGL v hdv := (toPGL_eq_iff _ v hda hdv).mpr hwit
      exact hg'not (heq_v ▸ toPGL_mem_subK_of_mem r _ ha_mem)
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hwit
      by_cases ht1 : tag == 1
      · simp only [ht1, ↓reduceIte] at hwit
        split_ifs at hwit with hx1
        have ha_mem : (subMats r)[x] ∈ subMats r := List.getElem_mem hx1
        have hda := subMats_det_ne_zero r (subMats r)[x] ha_mem
        have hdw : detM (mulM (subMats r)[x] v) ≠ 0 := by rw [detM_mul]; exact mul_ne_zero hda hdv
        have hwL' : toPGL (mulM (subMats r)[x] v) hdw ∈ L' := by
          rw [toPGL_mul _ v hda hdv]
          exact L'.mul_mem (hKr_le (toPGL_mem_subK_of_mem r _ ha_mem)) hg'L'
        exact not_isOrd7M_of_mem h7' _ hdw hwL' hwit
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hwit
        by_cases ht2 : tag == 2
        · simp only [ht2, ↓reduceIte] at hwit
          split_ifs at hwit with hx2 hy2
          have ha_mem : (subMats r)[x] ∈ subMats r := List.getElem_mem hx2
          have hb_mem : (subMats r)[y] ∈ subMats r := List.getElem_mem hy2
          have hda := subMats_det_ne_zero r (subMats r)[x] ha_mem
          have hdb := subMats_det_ne_zero r (subMats r)[y] hb_mem
          have hdw1 : detM (mulM (subMats r)[x] v) ≠ 0 := by rw [detM_mul]; exact mul_ne_zero hda hdv
          have hdw2 : detM (mulM (subMats r)[y] v) ≠ 0 := by rw [detM_mul]; exact mul_ne_zero hdb hdv
          have hdw12 : detM (mulM (mulM (subMats r)[x] v) (mulM (subMats r)[y] v)) ≠ 0 := by
            rw [detM_mul]; exact mul_ne_zero hdw1 hdw2
          have hw12L' : toPGL (mulM (mulM (subMats r)[x] v) (mulM (subMats r)[y] v)) hdw12 ∈ L' := by
            rw [toPGL_mul _ _ hdw1 hdw2, toPGL_mul _ v hda hdv, toPGL_mul _ v hdb hdv]
            exact L'.mul_mem (L'.mul_mem (hKr_le (toPGL_mem_subK_of_mem r _ ha_mem)) hg'L')
              (L'.mul_mem (hKr_le (toPGL_mem_subK_of_mem r _ hb_mem)) hg'L')
          exact not_isOrd7M_of_mem h7' _ hdw12 hw12L' hwit
        · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hwit
          split_ifs at hwit with hxo
          let j : Fin 34 := (s3OverReps r)[x]
          have hj_over : j ∈ s3OverReps r := List.getElem_mem hxo
          simp only [List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hwit
          have hKj_le : subK j ≤ L' := by
            refine subK_le_of_gens j hH_L' ?_
            intro s hs hds
            rcases hwit s hs with (hInKr | ⟨w1, hw1, heq1⟩) | ⟨w1, hw1, w2, hw2, heq12⟩
            · exact hKr_le ((mem_subK_toPGL r s hds).mpr hInKr)
            · obtain ⟨hdw1, hw1L'⟩ := hW1_mem w1 hw1
              have hEq : toPGL w1 hdw1 = toPGL s hds := (toPGL_eq_iff w1 s hdw1 hds).mpr heq1
              rwa [← hEq]
            · obtain ⟨hdw1, hw1L'⟩ := hW1_mem w1 hw1
              obtain ⟨hdw2, hw2L'⟩ := hW1_mem w2 hw2
              have hd12 : detM (mulM w1 w2) ≠ 0 := by rw [detM_mul]; exact mul_ne_zero hdw1 hdw2
              have hEq : toPGL (mulM w1 w2) hd12 = toPGL s hds := (toPGL_eq_iff _ s hd12 hds).mpr heq12
              rw [← hEq, toPGL_mul w1 w2 hdw1 hdw2]
              exact L'.mul_mem hw1L' hw2L'
          obtain ⟨hsz_rj, j', hj'_s3, hsz_j'j, hconj_jj'⟩ := hconj_inv j hj_over
          have hKj'_eq : subK j' = (subK j).map (MulAut.conj n⁻¹).toMonoidHom := by
            symm
            apply subgroup_eq_of_le_of_card_eq
            · rintro _ ⟨x0, hx0, rfl⟩
              obtain ⟨w, hw, rfl⟩ := exists_mem_subMats_of_mem_subK j hx0
              have hdw := subMats_det_ne_zero j w hw
              have hd_c : detM (mulM (mulM (invM nM) w) nM) ≠ 0 := by
                rw [detM_mul, detM_mul, detM_inv]; exact mul_ne_zero (mul_ne_zero hdn hdw) hdn
              have h1 : (MulAut.conj n⁻¹) (toPGL w hdw) = toPGL (mulM (mulM (invM nM) w) nM) hd_c := by
                rw [toPGL_mul (mulM (invM nM) w) nM (by rw [detM_mul, detM_inv]; exact mul_ne_zero hdn hdw) hdn,
                  toPGL_mul (invM nM) w (by rw [detM_inv]; exact hdn) hdw, toPGL_inv nM hdn]
                simp [n]
              rw [MulEquiv.coe_toMonoidHom, h1, mem_subK_toPGL j' _ hd_c]
              exact hconj_jj' w hw
            · rw [Nat.card_congr (Subgroup.equivMapOfInjective (subK j) (MulAut.conj n⁻¹).toMonoidHom
                  (MulAut.conj n⁻¹).injective).symm.toEquiv, subK_card, subK_card, hsz_j'j]
          have hKj'_le : subK j' ≤ L := by
            rw [hKj'_eq]
            rintro _ ⟨x0, hx0, rfl⟩
            obtain ⟨y0, hyL, hy_eq⟩ := hKj_le hx0
            change n⁻¹ * x0 * n ∈ L
            have hx_eq : x0 = n * y0 * n⁻¹ := hy_eq.symm
            rw [hx_eq]
            have : n⁻¹ * (n * y0 * n⁻¹) * n = y0 := by group
            rwa [this]
          have hj'_S : j' ∈ S := by
            simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hj'_s3, hKj'_le⟩
          have hcontra := himax j' hj'_S
          omega

-- ===================== COMPLETENESS OF [H, PGL27] = {K 0, ..., K 35} =====================

theorem K_surj (L : Subgroup PGL27) (hH : H ≤ L) : ∃ i : Fin 36, K i = L := by
  by_cases h7 : 7 ∣ Nat.card L
  · exact case1_seven_dvd hH h7
  · by_cases h3 : 3 ∣ Nat.card L
    · exact case3_three_dvd hH h7 h3
    · exact case2_two_group hH h7 h3

-- ===================== MÖBIUS FUNCTION & FINAL CHARACTER SUMS =====================

lemma le36_val_le : ∀ i j : Fin 36, le36 i j = true → i.val ≤ j.val := by decide

lemma muVal_rec : ∀ i : Fin 36, i.val < 35 →
    muVal i = - ∑ j ∈ Finset.univ.filter (fun j : Fin 36 => le36 i j = true ∧ j ≠ i), muVal j := by
  decide

lemma mu_K_top [LocallyFiniteOrder (Subgroup PGL27)] [DecidableEq (Subgroup PGL27)] :
    ∀ i : Fin 36, IncidenceAlgebra.mu ℤ (K i) ⊤ = muVal i := by
  have hstrong : ∀ d : ℕ, ∀ i : Fin 36, 35 - i.val = d → IncidenceAlgebra.mu ℤ (K i) ⊤ = muVal i := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      by_cases hi35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext hi35
        subst hi
        have htop : K ⟨35, by decide⟩ = ⊤ := by simp [K]
        rw [htop, IncidenceAlgebra.mu_self]
        rfl
      · have hi_lt : i.val < 35 := by have := i.isLt; omega
        have hne_top : K i ≠ ⊤ := by
          intro h
          have htop : K ⟨35, by decide⟩ = ⊤ := by simp [K]
          have heq := K_injective (h.trans htop.symm)
          exact hi35 (congrArg Fin.val heq)
        rw [IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hne_top]
        have hIoc_eq : Finset.Ioc (K i) ⊤ =
            (Finset.univ.filter (fun j : Fin 36 => le36 i j = true ∧ j ≠ i)).image K := by
          ext L
          simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hKi_lt, _⟩
            obtain ⟨j, rfl⟩ := K_surj L (le_trans (H_le_K i) hKi_lt.le)
            refine ⟨j, ⟨(K_le_iff i j).mp hKi_lt.le, ?_⟩, rfl⟩
            intro hji; subst hji; exact lt_irrefl _ hKi_lt
          · rintro ⟨j, ⟨hle, hne⟩, rfl⟩
            refine ⟨lt_of_le_of_ne ((K_le_iff i j).mpr hle) ?_, le_top⟩
            intro hEq; exact hne (K_injective hEq).symm
        rw [hIoc_eq, Finset.sum_image (fun a _ b _ h => K_injective h)]
        have hsum_eq :
            ∑ j ∈ Finset.univ.filter (fun j : Fin 36 => le36 i j = true ∧ j ≠ i),
              IncidenceAlgebra.mu ℤ (K j) ⊤ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin 36 => le36 i j = true ∧ j ≠ i), muVal j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hle_val := le36_val_le i j hj.1
          have hlt_val : i.val < j.val := by
            rcases eq_or_lt_of_le hle_val with heq | hlt
            · exact False.elim (hj.2 (Fin.ext heq.symm))
            · exact hlt
          exact ih (35 - j.val) (by have := j.isLt; omega) j rfl
        rw [hsum_eq, ← muVal_rec i hi_lt]
  intro i
  exact hstrong (35 - i.val) i rfl

lemma sum_signRep_val :
    (- ∑ i : Fin 36, muVal i * (if inPSL36 i then (1 : ℤ) else 0)) = -4 := by decide

lemma sum_delPermRep_val :
    (- ∑ i : Fin 36, muVal i * ((numOrbs36 i - 1 : ℕ) : ℤ)) = 4 := by decide

lemma chiRep_eq_sum {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ PGL27 V) :
    OMA.S_mo_280126.chiRep ρ H =
      - ∑ i : Fin 36, muVal i * (Module.finrank ℂ (Representation.invariants (ρ.comp (K i).subtype)) : ℤ) := by
  unfold OMA.S_mo_280126.chiRep
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => K i) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact H_le_K i
  · intro i _ j _ h
    exact K_injective h
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    obtain ⟨i, rfl⟩ := K_surj L hL
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _
    congr 1
    unfold OMA.S_mo_280126.mob
    open Classical in
    let _ : Fintype (Subgroup PGL27) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Subgroup PGL27) := Fintype.toLocallyFiniteOrder
    exact (mu_K_top i).symm

lemma chiRep_signRep_H : OMA.S_mo_280126.chiRep signRep H = -4 := by
  rw [chiRep_eq_sum signRep]
  have hterm : ∀ i : Fin 36,
      muVal i * (Module.finrank ℂ (Representation.invariants (signRep.comp (K i).subtype)) : ℤ) =
        muVal i * (if inPSL36 i then (1 : ℤ) else 0) := by
    intro i
    rw [K_finrank_signRep i]
    cases inPSL36 i <;> simp
  simp_rw [hterm]
  exact sum_signRep_val

lemma chiRep_delPermRep_H : OMA.S_mo_280126.chiRep delPermRep H = 4 := by
  rw [chiRep_eq_sum delPermRep]
  have hterm : ∀ i : Fin 36,
      muVal i * (Module.finrank ℂ (Representation.invariants (delPermRep.comp (K i).subtype)) : ℤ) =
        muVal i * ((numOrbs36 i - 1 : ℕ) : ℤ) := by
    intro i
    rw [K_finrank_delPermRep i]
  simp_rw [hterm]
  exact sum_delPermRep_val

end Mo280126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280126.main) := by
  intro hmain
  have hge := (hmain Mo280126.PGL27 Mo280126.H).2
    ℂ Mo280126.signRep Mo280126.signRep_isIrreducible
    ↥Mo280126.zeroSumSub Mo280126.delPermRep Mo280126.delPermRep_isIrreducible
  rw [Mo280126.chiRep_signRep_H, Mo280126.chiRep_delPermRep_H] at hge
  omega
