import ProximityPrize.SubmissionLower.DdZZ6ou4c

/-!
Full verified `ScalarList 179497 133338308613388` for 69.94 (radius 518/1643)
using `small77 = (77, 105, 33, 16)` certified purely via `P5_8_2.planeSpace`
(zero explicit null-vector matrix files, zero Hall cuts).
Section 1 incorporates director-verified `Dir77.lean` (`e018694f9d9fc8b271d4b01b0d558592f42793ae`,
Codex GPT-6.3 director fix `hm` + builder plane-space reduction).
Sections 2-5 adapt `KListDefs6978`, `KListCompanion6978`, `KListTariff6978`,
`KListCore6978`, and `ScalarList6978` to `A = 179497`, `small77 = (77, 105, 33, 16)`,
`donorMargin = 20185457041653340`, and exact `listCap = 133338308613388`.
-/

/-!
Plane-space (P5_8_2) rank certificate and scalar interpolation theorem for
`small77 = (77, 105, 33, 16)` at `A = 179497` (69.94, radius 518/1643) and
`small80 = (80, 109, 35, 17)` at `A = 179497` and `A = 179497` (69.94).
Zero explicit null-vector matrix files and zero Hall cuts are required:
every block rank is bounded by `min(rows, cols - m5)` using the already-compiled
`P5_8_2.planeSpace`, `qNtJgmd.proof`, `qZtSHva.proof`, and `qHvCGFa.target_entry`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.constructorNameAsVariable false

namespace Koala6993.ScalarPlane

open i4 P5_8_2 Finset MvPolynomial
open scoped BigOperators

section PlaneRank
noncomputable section

local instance : Fact (Nat.Prime i4.p) := ⟨KoalaBear.is_prime⟩
local notation "V" => (MvPolynomial.X (R := P5_8_2.F) : Fin 3 → P5_8_2.lK)

def src (m B J C : ℕ) : i4.Source := ⟨m, B, J, C, i4.aH1 B J C⟩
def degOf (J q : ℕ) : ℕ := min q J
def offOf (J u : ℕ) : ℤ := (u : ℤ) - (J : ℤ)

def flagsOf (m J C q u : ℕ) : P5_8_2.Flags :=
  ![(0, -offOf J u),
    ((degOf J q : ℤ) - (C : ℤ), 2 * (degOf J q : ℤ) - (J : ℤ)),
    (0, (m : ℤ) - (q : ℤ) - offOf J u)]

def srcMap (J q : ℕ) : P5_8_2.lK →ₗ[P5_8_2.F] P5_8_2.lK :=
  (LinearMap.mulLeft P5_8_2.F (V 0 ^ (q - degOf J q))).comp (P5_8_2.bqh 0).toLinearMap

private def invP0 : P5_8_2.lK →ₐ[P5_8_2.F] P5_8_2.lK := aeval ![V 0 + V 1, V 1, V 2]

private theorem invP0_comp : invP0.comp (P5_8_2.bqh 0) = AlgHom.id P5_8_2.F P5_8_2.lK := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [invP0, P5_8_2.bqh]

private theorem srcMap_injective (J q : ℕ) : Function.Injective (srcMap J q) := by
  have hP : Function.Injective (P5_8_2.bqh 0) :=
    (show Function.LeftInverse invP0 (P5_8_2.bqh 0) from
      fun f => AlgHom.congr_fun invP0_comp f).injective
  intro f g h
  apply hP
  exact mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero (R := P5_8_2.F) (0 : Fin 3))) h

private def swapEnds : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem flagQ : (rename (R := P5_8_2.F) swapEnds).comp (P5_8_2.bqh 0) = P5_8_2.bqh 1 := by
  have h0 : swapEnds 0 = 2 := by decide
  have h1 : swapEnds 1 = 1 := by decide
  have h2 : swapEnds 2 = 0 := by decide
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [P5_8_2.bqh, h0, h1, h2]

private theorem flagO : qHvCGFa.target.comp (P5_8_2.bqh 0) = P5_8_2.bqh 2 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [qHvCGFa.target, P5_8_2.bqh]
  ring

private abbrev Forms (m J C q u : ℕ) :=
  ↥(P5_8_2.planeSpace (degOf J q) (flagsOf m J C q u))

private theorem flag_test {m J C q u : ℕ} (f : Forms m J C q u)
    (i : Fin 3) {e : qHvCGFa.Exp} (he : e ∈ (P5_8_2.bqh i f.val).support) :
    ((flagsOf m J C q u i).1 ≤ (e 1 : ℤ) + e 2) ∧
      ((flagsOf m J C q u i).2 ≤ (e 1 : ℤ) + 2 * e 2) := by
  have hh : f.val ∈ P5_8_2.flagSpace i (flagsOf m J C q u i) :=
    (Submodule.mem_iInf _).mp f.property.2 i
  exact (AddMonoidAlgebra.mem_supported.mp hh) he

private theorem P_support {m J C q u : ℕ} (f : Forms m J C q u)
    {e : qHvCGFa.Exp} (he : e ∈ (P5_8_2.bqh 0 f.val).support) :
    e 0 + e 1 + e 2 = degOf J q ∧ e 2 ≤ C ∧ e 1 + 2 * e 2 ≤ J ∧
      0 ≤ offOf J u + (e 1 : ℤ) + 2 * e 2 := by
  have hf : f.val.IsHomogeneous (degOf J q) := f.property.1
  have hX (i : Fin 3) := isHomogeneous_X P5_8_2.F i
  have hP : (P5_8_2.bqh 0 f.val).IsHomogeneous (degOf J q) := by
    have h := hf.aeval (![V 0 - V 1, V 1, V 2] : Fin 3 → P5_8_2.lK)
      (fun i => by fin_cases i <;> first | exact (hX 0).sub (hX 1) | exact hX _)
    simpa [P5_8_2.bqh] using h
  have hd := hP (MvPolynomial.mem_support_iff.mp he)
  change e.weight (fun _ : Fin 3 => 1) = degOf J q at hd
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
  have hp := (flag_test f 0 he).2
  change -offOf J u ≤ (e 1 : ℤ) + 2 * e 2 at hp
  have hswap : e.mapDomain swapEnds = qHvCGFa.ex (e 2) (e 1) (e 0) := by
    have hw (i : Fin 3) := Finsupp.mapDomain_apply_of_injective swapEnds.injective e i
    have h0 : swapEnds 0 = 2 := by decide
    have h1 : swapEnds 1 = 1 := by decide
    have h2 : swapEnds 2 = 0 := by decide
    ext i
    fin_cases i
    · change (e.mapDomain swapEnds) 0 = e 2
      simpa only [h2] using hw 2
    · change (e.mapDomain swapEnds) 1 = e 1
      simpa only [h1] using hw 1
    · change (e.mapDomain swapEnds) 2 = e 0
      simpa only [h0] using hw 0
  have heQ : e.mapDomain swapEnds ∈ (P5_8_2.bqh 1 f.val).support := by
    rw [MvPolynomial.mem_support_iff, ← flagQ, AlgHom.comp_apply,
      coeff_rename_mapDomain _ swapEnds.injective]
    exact MvPolynomial.mem_support_iff.mp he
  have hq := flag_test f 1 heQ
  rw [hswap] at hq
  change (degOf J q : ℤ) - (C : ℤ) ≤ (e 1 : ℤ) + e 0 ∧
    2 * (degOf J q : ℤ) - (J : ℤ) ≤ (e 1 : ℤ) + 2 * e 0 at hq
  exact ⟨hd, by omega, by omega, by omega⟩

private theorem source_indices {m J C q u : ℕ} (f : Forms m J C q u)
    {e : qHvCGFa.Exp} (he : e ∈ (srcMap J q f.val).support) :
    (qHvCGFa.bYa e).q = q ∧ (qHvCGFa.bYa e).c ≤ C ∧ (qHvCGFa.bYa e).v ≤ J ∧
      0 ≤ offOf J u + ((qHvCGFa.bYa e).v : ℤ) := by
  classical
  change e ∈ (V 0 ^ (q - degOf J q) * P5_8_2.bqh 0 f.val).support at he
  let a0 := Finsupp.single (0 : Fin 3) (q - degOf J q)
  have hn := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.X_pow_eq_monomial, coeff_monomial_mul', one_mul] at hn
  change (if a0 ≤ e then (P5_8_2.bqh 0 f.val).coeff (e - a0) else 0) ≠ 0 at hn
  have ha : a0 ≤ e := by
    by_contra hnle
    exact hn (ite_eq_right hnle)
  have hb : e - a0 ∈ (P5_8_2.bqh 0 f.val).support :=
    MvPolynomial.mem_support_iff.mpr (by simpa only [ite_eq_left ha] using hn)
  obtain ⟨hd, ht, hi, hl⟩ := P_support f hb
  have hdeg : degOf J q ≤ q := min_le_left _ _
  have heq : a0 + (e - a0) = e := add_tsub_cancel_of_le ha
  rw [← heq]
  have h0 : a0 0 = q - degOf J q := by simp [a0]
  have h1 : a0 1 = 0 := by simp [a0]
  have h2 : a0 2 = 0 := by simp [a0]
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, qHvCGFa.bYa, Finsupp.add_apply,
    h0, h1, h2, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨by omega, ht, hi, by omega⟩

private theorem apx {m B J C q u : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (hq : q ≤ B)
    (f : Forms m J C q u) {e : qHvCGFa.Exp} (he : e ∈ (srcMap J q f.val).support) :
    qHvCGFa.bYa e ∈ i4.aTf (src m B J C) q (offOf J u) := by
  have hs := source_indices f he
  refine mem_filter.mpr ⟨?_, hs.1, hs.2.2.2⟩
  exact (i4.b8U hBJ hJC _).mpr ⟨hs.1.trans_le hq, hs.2.2.1, hs.2.1⟩

private theorem target_order {m J C q u : ℕ} (f : Forms m J C q u)
    {e : qHvCGFa.Exp} (he : e ∈ (qHvCGFa.target (srcMap J q f.val)).support) :
    (m : ℤ) - (q : ℤ) - offOf J u ≤ (e 1 : ℤ) + 2 * e 2 := by
  classical
  change e ∈ (qHvCGFa.target (V 0 ^ (q - degOf J q) * P5_8_2.bqh 0 f.val)).support at he
  rw [map_mul, ← AlgHom.comp_apply, flagO] at he
  have hs := MvPolynomial.support_mul (qHvCGFa.target (V 0 ^ (q - degOf J q)))
    (P5_8_2.bqh 2 f.val) he
  obtain ⟨a, _, b, hb, rfl⟩ := Finset.mem_add.mp hs
  have h := (flag_test f 2 hb).2
  change (m : ℤ) - (q : ℤ) - offOf J u ≤ (b 1 : ℤ) + 2 * b 2 at h
  simp only [Finsupp.add_apply, Nat.cast_add]
  omega

private abbrev EL (m B J C q u : ℕ) := ↥(i4.aTf (src m B J C) q (offOf J u))
private abbrev dG (m J q u : ℕ) := ↥(i4.aCq m q (offOf J u))

private def vector (m B J C q u : ℕ) : Forms m J C q u →ₗ[P5_8_2.F] (EL m B J C q u → P5_8_2.F) :=
  LinearMap.pi fun j => (lcoeff P5_8_2.F (qHvCGFa.Ac j.val)).comp
    ((srcMap J q).comp (P5_8_2.planeSpace (degOf J q) (flagsOf m J C q u)).subtype)

private theorem Uj {m B J C q u : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (hq : q ≤ B)
    (f : Forms m J C q u) :
    srcMap J q f.val =
      ∑ j : EL m B J C q u, monomial (qHvCGFa.Ac j.val) (vector m B J C q u f j) := by
  classical
  let p := srcMap J q f.val
  apply MvPolynomial.ext
  intro e
  change p.coeff e =
    (∑ j : EL m B J C q u, monomial (qHvCGFa.Ac j.val) (p.coeff (qHvCGFa.Ac j.val))).coeff e
  simp_rw [coeff_sum, coeff_monomial]
  by_cases he : e ∈ p.support
  · let j : EL m B J C q u := ⟨qHvCGFa.bYa e, apx hBJ hJC hq f he⟩
    have hj : qHvCGFa.Ac j.val = e := qHvCGFa.ex_eta e
    rw [sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      exact ite_eq_right (fun hk => hkj (Subtype.ext (qHvCGFa.colExp_injective (hk.trans hj.symm))))
    · simp
  · have hz := MvPolynomial.notMem_support_iff.mp he
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hj
      rwa [hj]
    · rfl

private theorem vector_injective {m B J C q u : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (hq : q ≤ B) :
    Function.Injective (vector m B J C q u) := by
  intro f g h
  apply Subtype.ext
  apply srcMap_injective J q
  rw [Uj hBJ hJC hq f, Uj hBJ hJC hq g, h]

private theorem bvo {m J q u : ℕ} (r : dG m J q u) :
    offOf J u + (q : ℤ) + ((qHvCGFa.rowExp r.val) 1 : ℤ) +
      2 * ((qHvCGFa.rowExp r.val) 2 : ℕ) < (m : ℤ) := by
  obtain ⟨hm, _, hr⟩ := mem_filter.mp r.property
  have hq : r.val.q = q := by
    rcases r with ⟨⟨c, b, a⟩, _⟩
    simp only [mem_sigma, mem_range, mem_singleton] at hm
    simp only [Jet.q, Jet.a, Jet.b, Jet.c]
    omega
  change offOf J u + (r.val.v : ℤ) + 3 * (r.val.a : ℤ) < (m : ℤ) at hr
  simp only [qHvCGFa.rowExp, qHvCGFa.ex_one, qHvCGFa.ex_two]
  simp only [Jet.q] at hq
  simp only [Jet.v, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
  omega

private theorem in_kernel {m B J C q u : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (hq : q ≤ B)
    (f : Forms m J C q u) :
    vector m B J C q u f ∈ (i4.GU (src m B J C) q (offOf J u)).mulVecLin.ker := by
  classical
  apply LinearMap.mem_ker.mpr
  funext r
  have hz : (qHvCGFa.target (srcMap J q f.val)).coeff (qHvCGFa.rowExp r.val) = 0 :=
    MvPolynomial.notMem_support_iff.mp (fun hs => by
      have ho := target_order f hs
      have hr := bvo r
      have hm : (src m B J C).m = m := rfl
      omega)
  rw [Uj hBJ hJC hq f, map_sum] at hz
  simp_rw [coeff_sum, qHvCGFa.target_entry] at hz
  change (∑ j : EL m B J C q u, i4.alu r.val j.val * vector m B J C q u f j) = 0
  simpa only [mul_comm (i4.alu r.val _)] using hz

theorem plane_rank_le {m B J C q u : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (hq : q ≤ B) :
    (i4.GU (src m B J C) q (offOf J u)).rank +
      Module.finrank P5_8_2.F (P5_8_2.planeSpace (degOf J q) (flagsOf m J C q u)) ≤
      (i4.aTf (src m B J C) q (offOf J u)).card := by
  classical
  let M := i4.GU (src m B J C) q (offOf J u)
  let inject := (vector m B J C q u).codRestrict M.mulVecLin.ker (in_kernel hBJ hJC hq)
  have hi : Function.Injective inject :=
    fun _ _ h => vector_injective hBJ hJC hq (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdim
  exact (Nat.add_le_add_left hle M.rank).trans_eq hdim

theorem m5_le_finrank (m J C q u : ℕ) (mult : P5_8_2.Multiplicities) :
    (if P5_8_2.cost mult ≤ degOf J q then
      P5_8_2.expected (degOf J q - P5_8_2.cost mult) (P5_8_2.wD (flagsOf m J C q u) mult)
    else 0) ≤
    Module.finrank P5_8_2.F (P5_8_2.planeSpace (degOf J q) (flagsOf m J C q u)) := by
  split
  · rename_i hc
    exact (qNtJgmd.proof _ _).trans (qZtSHva.proof _ _ _ hc)
  · exact Nat.zero_le _

end
end PlaneRank

section FastNat

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_eq_sum (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, Finset.sum_range_succ, ih]

private theorem card_sigma_fin {n : ℕ} (f : ℕ → ℕ) :
    Fintype.card ((i : Fin n) × Fin (f i)) = sumN f n := by
  simp only [Fintype.card_sigma, Fintype.card_fin, sumN_eq_sum, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

def rowLo (m J q u h : ℕ) : ℕ := u + 2 * q + h + 1 - (m + J)
def rowHi (J q u h : ℕ) : ℕ := min (q + 1 - h) (u + 2 * q + h + 1 - J)
def rowLen (m J q u h : ℕ) : ℕ := rowHi J q u h - rowLo m J q u h
def rows (m J q u : ℕ) : ℕ := sumN (rowLen m J q u) (q + 1)

def colLo (J u b : ℕ) : ℕ := (J + 1 - (u + b)) / 2
def colHi (J C q b : ℕ) : ℕ := min (C + 1) (min (q - b + 1) ((J - b) / 2 + 1))
def colLen (J C q u b : ℕ) : ℕ := colHi J C q b - colLo J u b
def cols (J C q u : ℕ) : ℕ := sumN (colLen J C q u) (min q J + 1)

private theorem row_bounds (m J q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : i4.Jet) ∈ i4.aCq m q (offOf J u)) :
    h < q + 1 ∧ rowLo m J q u h ≤ d ∧ d < rowHi J q u h ∧ q - (h + d) = c := by
  simp only [i4.aCq, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, i4.Jet.v, i4.Jet.b, i4.Jet.c, i4.Jet.a, offOf,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds {m B J C : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : i4.Jet) ∈ i4.aTf (src m B J C) q (offOf J u)) :
    b < min q J + 1 ∧ colLo J u b ≤ c ∧ c < colHi J C q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  rw [show (src m B J C).E = i4.aH1 B J C from rfl, i4.b8U hBJ hJC] at hE
  simp only [i4.Jet.q, i4.Jet.v, i4.Jet.a, i4.Jet.b, i4.Jet.c, offOf,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hE hq hpos
  unfold colLo colHi
  omega

theorem card_rows_le (m J q u : ℕ) :
    Fintype.card ↥(i4.aCq m q (offOf J u)) ≤ rows m J q u := by
  rw [rows, ← card_sigma_fin]
  let f : ↥(i4.aCq m q (offOf J u)) → (h : Fin (q + 1)) × Fin (rowLen m J q u h)
    | ⟨⟨c, d, h⟩, hr⟩ =>
      let H := row_bounds m J q u c d h hr
      ⟨⟨h, H.1⟩, ⟨d - rowLo m J q u h, by
        change d - rowLo m J q u h < rowHi J q u h - rowLo m J q u h
        obtain ⟨_, hlo, hhi, _⟩ := H
        omega⟩⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨c₁, d₁, h₁⟩, hr₁⟩ ⟨⟨c₂, d₂, h₂⟩, hr₂⟩ heq
  have H₁ := row_bounds m J q u c₁ d₁ h₁ hr₁
  have H₂ := row_bounds m J q u c₂ d₂ h₂ hr₂
  have hh : h₁ = h₂ := congrArg (fun p => p.1.val) heq
  subst hh
  have hd_sub : d₁ - rowLo m J q u h₁ = d₂ - rowLo m J q u h₁ :=
    congrArg (fun z : Fin (rowLen m J q u h₁) => z.val)
      (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  have hd : d₁ = d₂ := by omega
  have hc : c₁ = c₂ := by omega
  subst hd; subst hc; rfl

theorem card_cols_le {m B J C : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (q u : ℕ) :
    (i4.aTf (src m B J C) q (offOf J u)).card ≤ cols J C q u := by
  rw [← Fintype.card_coe, cols, ← card_sigma_fin]
  let f : ↥(i4.aTf (src m B J C) q (offOf J u)) →
      (b : Fin (min q J + 1)) × Fin (colLen J C q u b)
    | ⟨⟨c, b, a⟩, hs⟩ =>
      let H := col_bounds hBJ hJC q u c b a hs
      ⟨⟨b, H.1⟩, ⟨c - colLo J u b, by
        change c - colLo J u b < colHi J C q b - colLo J u b
        obtain ⟨_, hlo, hhi, _⟩ := H
        omega⟩⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨c₁, b₁, a₁⟩, hs₁⟩ ⟨⟨c₂, b₂, a₂⟩, hs₂⟩ heq
  have H₁ := col_bounds hBJ hJC q u c₁ b₁ a₁ hs₁
  have H₂ := col_bounds hBJ hJC q u c₂ b₂ a₂ hs₂
  have hb : b₁ = b₂ := congrArg (fun p => p.1.val) heq
  subst hb
  have hc_sub : c₁ - colLo J u b₁ = c₂ - colLo J u b₁ :=
    congrArg (fun z : Fin (colLen J C q u b₁) => z.val)
      (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  have hc : c₁ = c₂ := by omega
  have ha : a₁ = a₂ := by omega
  subst hc; subst ha; rfl

def yCNat (b0 b1 : ℕ) : ℕ :=
  let u := max b0 ((b1 + 1) / 2)
  P5_8_2.tri u + P5_8_2.tri (b1 - u)

theorem yC_eq_yCNat (a : P5_8_2.Orders) : P5_8_2.yC a = yCNat a.1.toNat a.2.toNat := by
  rcases a with ⟨a0, a1⟩
  unfold P5_8_2.yC P5_8_2.normalize yCNat
  dsimp only
  have h1 : (max 0 (max a0 ((a1 + 1) / 2))).toNat = max a0.toNat ((a1.toNat + 1) / 2) := by omega
  have h2 : (max (max 0 (max a0 ((a1 + 1) / 2))) a1 -
      max 0 (max a0 ((a1 + 1) / 2))).toNat =
      a1.toNat - max a0.toNat ((a1.toNat + 1) / 2) := by omega
  rw [h1, h2]

def m5Nat (m J C q u x0 x1 x2 x3 x4 x5 : ℕ) : ℕ :=
  let d := min q J
  let c := x0 + x1 + x2 + x3 + x4 + 2 * x5
  if c ≤ d then
    let f01 := J - (u + 2 * x0 + x1 + x5)
    let f10 := d - (C + x1 + x2 + x3 + x5)
    let f11 := 2 * d - (J + x1 + x2 + 2 * x3 + 2 * x5)
    let f21 := m + J - (q + u + x0 + x2 + 2 * x4 + 2 * x5)
    P5_8_2.tri (d - c + 1) - (yCNat 0 f01 + yCNat f10 f11 + yCNat 0 f21)
  else 0

theorem m5Nat_le_finrank (m J C q u x0 x1 x2 x3 x4 x5 : ℕ) :
    m5Nat m J C q u x0 x1 x2 x3 x4 x5 ≤
      Module.finrank P5_8_2.F (P5_8_2.planeSpace (degOf J q) (flagsOf m J C q u)) := by
  let mult : P5_8_2.Multiplicities := ![x0, x1, x2, x3, x4, x5]
  have hcost : P5_8_2.cost mult = x0 + x1 + x2 + x3 + x4 + 2 * x5 := by
    simp [P5_8_2.cost, P5_8_2.yE, mult, Fin.sum_univ_succ]
    omega
  have h00z : (P5_8_2.wD (flagsOf m J C q u) mult 0).1 =
      -((x0 : ℤ) + x1 + x5) := by
    simp [P5_8_2.wD, flagsOf, P5_8_2.factorFlags, offOf, degOf, mult, Fin.sum_univ_succ]
    ring
  have h01z : (P5_8_2.wD (flagsOf m J C q u) mult 0).2 =
      (J : ℤ) - u - 2 * x0 - x1 - x5 := by
    simp [P5_8_2.wD, flagsOf, P5_8_2.factorFlags, offOf, degOf, mult, Fin.sum_univ_succ]
    ring
  have h10z : (P5_8_2.wD (flagsOf m J C q u) mult 1).1 =
      (min q J : ℤ) - C - x1 - x2 - x3 - x5 := by
    simp [P5_8_2.wD, flagsOf, P5_8_2.factorFlags, offOf, degOf, mult, Fin.sum_univ_succ]
    ring
  have h11z : (P5_8_2.wD (flagsOf m J C q u) mult 1).2 =
      2 * (min q J : ℤ) - J - x1 - x2 - 2 * x3 - 2 * x5 := by
    simp [P5_8_2.wD, flagsOf, P5_8_2.factorFlags, offOf, degOf, mult, Fin.sum_univ_succ]
    ring
  have h20z : (P5_8_2.wD (flagsOf m J C q u) mult 2).1 =
      -((x0 : ℤ) + x2 + x4 + x5) := by
    simp [P5_8_2.wD, flagsOf, P5_8_2.factorFlags, offOf, degOf, mult, Fin.sum_univ_succ]
    ring
  have h21z : (P5_8_2.wD (flagsOf m J C q u) mult 2).2 =
      (m : ℤ) + J - q - u - x0 - x2 - 2 * x4 - 2 * x5 := by
    simp [P5_8_2.wD, flagsOf, P5_8_2.factorFlags, offOf, degOf, mult, Fin.sum_univ_succ]
    ring
  have h00 : (P5_8_2.wD (flagsOf m J C q u) mult 0).1.toNat = 0 := by rw [h00z]; omega
  have h01 : (P5_8_2.wD (flagsOf m J C q u) mult 0).2.toNat = J - (u + 2 * x0 + x1 + x5) := by
    rw [h01z]; omega
  have h10 : (P5_8_2.wD (flagsOf m J C q u) mult 1).1.toNat =
      min q J - (C + x1 + x2 + x3 + x5) := by rw [h10z]; omega
  have h11 : (P5_8_2.wD (flagsOf m J C q u) mult 1).2.toNat =
      2 * min q J - (J + x1 + x2 + 2 * x3 + 2 * x5) := by rw [h11z]; omega
  have h20 : (P5_8_2.wD (flagsOf m J C q u) mult 2).1.toNat = 0 := by rw [h20z]; omega
  have h21 : (P5_8_2.wD (flagsOf m J C q u) mult 2).2.toNat =
      m + J - (q + u + x0 + x2 + 2 * x4 + 2 * x5) := by rw [h21z]; omega
  have hle := m5_le_finrank m J C q u mult
  have heq : m5Nat m J C q u x0 x1 x2 x3 x4 x5 =
      (if P5_8_2.cost mult ≤ degOf J q then
        P5_8_2.expected (degOf J q - P5_8_2.cost mult) (P5_8_2.wD (flagsOf m J C q u) mult)
      else 0) := by
    unfold m5Nat P5_8_2.expected degOf
    dsimp only
    rw [hcost]
    split_ifs with h
    · rw [yC_eq_yCNat, yC_eq_yCNat, yC_eq_yCNat, h00, h01, h10, h11, h20, h21]
    · rfl
  rw [heq]
  exact hle

def bestM5Nat (m J C q u : ℕ) : ℕ :=
  let a := (m + J) - (q + 3 * u + 1)
  let c := (2 * m + J) - (2 * q + 3 * u + 1)
  max (m5Nat m J C q u 0 0 0 0 0 0)
    (max (m5Nat m J C q u 0 0 0 0 ((m + J) - (2 * q + u)) 0)
      (max (m5Nat m J C q u a 0 0 a 0 c)
        (max (m5Nat m J C q u (J - (u + q)) 0 0 0 (m - q) 0)
          (max (m5Nat m J C q u ((J - u) / 2) 0 0 0 0 0)
            (m5Nat m J C q u 0 0 0 0 ((m + J - q - u) / 2) 0)))))

theorem bestM5Nat_le_finrank (m J C q u : ℕ) :
    bestM5Nat m J C q u ≤
      Module.finrank P5_8_2.F (P5_8_2.planeSpace (degOf J q) (flagsOf m J C q u)) := by
  unfold bestM5Nat
  exact max_le (m5Nat_le_finrank ..)
    (max_le (m5Nat_le_finrank ..)
      (max_le (m5Nat_le_finrank ..)
        (max_le (m5Nat_le_finrank ..)
          (max_le (m5Nat_le_finrank ..) (m5Nat_le_finrank ..)))))

def blockCap (m J C q u : ℕ) : ℕ :=
  min (rows m J q u) (cols J C q u - bestM5Nat m J C q u)

def grade (m J C q : ℕ) : ℕ := sumN (blockCap m J C q) (m + J - q)
def prefixCap (m B J C : ℕ) : ℕ := sumN (grade m J C) (B + 1)

theorem block_rank_le {m B J C q u : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) (hq : q ≤ B) :
    (i4.GU (src m B J C) q (offOf J u)).rank ≤ blockCap m J C q u := by
  unfold blockCap
  apply le_min
  · exact (i4.GU (src m B J C) q (offOf J u)).rank_le_card_height.trans (card_rows_le m J q u)
  · have h1 := plane_rank_le (m := m) (B := B) (J := J) (C := C) (q := q) (u := u) hBJ hJC hq
    have h2 := card_cols_le (m := m) (B := B) (J := J) (C := C) hBJ hJC q u
    have h3 := bestM5Nat_le_finrank m J C q u
    omega

theorem prefixRank_le {m B J C : ℕ} (hBJ : J ≤ B) (hJC : 2 * C ≤ J) :
    i4.aWw (src m B J C) (B + 1) ≤ prefixCap m B J C := by
  change (∑ q ∈ Finset.range (B + 1), ∑ u ∈ Finset.range (m + J - q),
    (i4.GU (src m B J C) q (offOf J u)).rank) ≤ prefixCap m B J C
  unfold prefixCap
  rw [sumN_eq_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  unfold grade
  rw [sumN_eq_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  exact block_rank_le hBJ hJC (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))

end FastNat

section Moments

theorem shape_ok {m B J C : ℕ} (hm : 0 < m) (hC : 0 < C)
    (hJC : 2 * C ≤ J) (hBJ : J ≤ B) (hchar : max i4.N (B * (B - 1)) < i4.p) :
    i4.Rz (src m B J C) := by
  have hmem := i4.b8U hBJ hJC
  refine ⟨hm, hC, hJC, hBJ, hchar, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ B
  unfold i4.Jet.q at hq
  omega

def countRow (B J c : ℕ) : ℕ :=
  sumN (fun b => B - (b + c) + 1) (J - 2 * c + 1)

def totalRow (B J c : ℕ) : ℕ :=
  sumN (fun b =>
    let r := B - (b + c) + 1
    r * (r - 1) / 2 + r * (b + c)) (J - 2 * c + 1)

def indexRow (B J c : ℕ) : ℕ :=
  sumN (fun b => (B - (b + c) + 1) * (b + 2 * c)) (J - 2 * c + 1)

theorem box_moments (m B J C : ℕ) :
    (src m B J C).E.card = sumN (countRow B J) (C + 1) ∧
    (∑ j ∈ (src m B J C).E, j.q) = sumN (totalRow B J) (C + 1) ∧
    (∑ j ∈ (src m B J C).E, j.v) = sumN (indexRow B J) (C + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [src, i4.aH1, Finset.card_sigma, Finset.card_range, countRow, sumN_eq_sum]
  · simp only [src, i4.aH1, Finset.sum_sigma, totalRow, sumN_eq_sum,
      i4.Jet.q, i4.Jet.a, i4.Jet.b, i4.Jet.c]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro b _
    simp only [Nat.add_assoc, Finset.sum_add_distrib, Finset.sum_range_id,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_add]
  · simp only [src, i4.aH1, Finset.sum_sigma, indexRow, sumN_eq_sum,
      i4.Jet.v, i4.Jet.b, i4.Jet.c, Finset.sum_const, Finset.card_range, smul_eq_mul]

end Moments

section Equations

theorem equation_of_plane {m B J C A R card sumQ sumV : ℕ}
    (hs : i4.Rz (src m B J C))
    (hw : m ≤ m * A - i4.N * B)
    (hBJ : J ≤ B) (hJC : 2 * C ≤ J)
    (hcard : (src m B J C).E.card = card)
    (hQsum : (∑ j ∈ (src m B J C).E, j.q) = sumQ)
    (hVsum : (∑ j ∈ (src m B J C).E, j.v) = sumV)
    (hpre : prefixCap m B J C ≤ R)
    (hsurp : i4.n * R + i4.N * sumQ < m * A * card + sumV)
    (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato (src m B J C) Q ∧
      ∀ f ∈ i4.close A w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have silent : i4.axY (src m B J C) (B + 1) := by
    intro x hx hq
    have hb : x.q ≤ B := (hs.support x hx).1
    omega
  have pre : i4.aWw (src m B J C) (B + 1) ≤ R := (prefixRank_le hBJ hJC).trans hpre
  have hrank := (a9M.proof A (src m B J C) (B + 1) hs hw le_rfl silent).trans pre
  have hr := (cw9.proof A (src m B J C) hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa A (src m B J C) hs hw
  have surplus : i4.n * R + i4.N * (∑ j ∈ (src m B J C).E, j.q) <
      (src m B J C).m * A * (src m B J C).E.card + ∑ j ∈ (src m B J C).E, j.v := by
    rw [hcard, hQsum, hVsum]
    exact hsurp
  rw [← hdim] at surplus
  have hlt : i4.Vv A (src m B J C) w < Fintype.card (i4.apU A (src m B J C)) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := A) (s := src m B J C) (w := w) hwt hlocal⟩

noncomputable def small77 : i4.Source := src 77 105 33 16

theorem shape77 : i4.Rz small77 :=
  shape_ok (by decide) (by decide) (by decide) (by decide) (by decide)

theorem moments77 :
    small77.E.card = 27387 ∧ (∑ j ∈ small77.E, j.q) = 1655970 ∧
      (∑ j ∈ small77.E, j.v) = 582369 := by
  obtain ⟨hc, hq, hv⟩ := box_moments 77 105 33 16
  exact ⟨hc.trans (by decide +kernel), hq.trans (by decide +kernel), hv.trans (by decide +kernel)⟩

theorem prefix77_le : prefixCap 77 105 33 16 ≤ 615957 := by decide +kernel

theorem small77_equation_179497 (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small77 Q ∧
      ∀ f ∈ i4.close 179497 w, PolynomialDifferential.differentialSpecialization Q f = 0 :=
  equation_of_plane shape77 (by decide) (by decide) (by decide)
    moments77.1 moments77.2.1 moments77.2.2 prefix77_le (by decide +kernel) w

end Equations

#print axioms small77_equation_179497

end Koala6993.ScalarPlane


set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

/-! Scalar list definitions and chart-geometry helpers at agreement 179,497
using the plane-only full-box order-two source `small77 = (77, 105, 33, 16)`. -/

namespace Koala6993.Profile
abbrev agreement : ℕ := 179497
abbrev listCap : ℕ := 133338308613388
end Koala6993.Profile

section Z6978KListDefs
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000

namespace Koala6993.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation bo8 Moments donorCaps donor_shape ke chartOpen tW)
open scoped BigOperators

abbrev A := Profile.agreement
abbrev donorMargin : ℕ := 20185457041653340
abbrev small : Source := Koala6993.ScalarPlane.small77
abbrev small_shape : Rz small := Koala6993.ScalarPlane.shape77
def smallCaps : Jn := ⟨105, 33, 16⟩
def chartCaps : Jn := ⟨a₀ small, D small, e small⟩
def properDegree (a : Jn) : ℕ :=
  tW (smallCaps.wD a).repair (donorCaps.wD a).repair chartCaps
def componentCap (a : Jn) : ℕ := (105 - a.B) * (6251 - a.B)

structure ProperCharts6978 (L R : BL 2) where
  count : ℕ
  component : Fin count → Ideal (BL 2)
  distinct : Function.Injective component
  minimal : ∀ i, component i ∈ (ke L R).minimalPrimes
  bY : Fin count → Chart 2
  den_reg : ∀ i, (bY i).denominator ∉ component i
  bands : ∀ i, bHP small (bY i).denominator ∧
    ∀ j, bHP small ((bY i).numerator j)
  recover : ∀ i x, x ∈ chartOpen (component i) (bY i) →
    ∀ j : Fin 3, awb ((bY i).output x) j.val = x j

def ProperCharts6978.image {L R : BL 2} (F : ProperCharts6978 L R) (i : Fin F.count) :=
  (F.bY i).output '' chartOpen (F.component i) (F.bY i)

def ProperCharts6978.ideal {L R : BL 2} (F : ProperCharts6978 L R) (i : Fin F.count) :
    Ideal jo := vanishingIdeal nU (F.image i)

structure FactorCharts6978 (L R : BL 2) where
  count : ℕ
  factor : Fin count → Equation
  bKQ : (∏ i, apQ.initial (factor i)) ∣ L
  charts : ∀ i, ProperCharts6978 (apQ.initial (factor i)) R

theorem agreement_ok : aRk A := ⟨by decide, by decide, by decide, by decide⟩
theorem donor_width : bo8.m ≤ bo8.m * A - N * bo8.B := by decide

private theorem stack_le {a : ℕ} {s : Source} {r : ℕ} (hs : Rz s)
    (hw : s.m ≤ s.m * a - N * s.B) (hr : aWw s (s.B + 1) ≤ r) (w : Node → K) :
    Vv a s w ≤ n * r := by
  have ht : axY s (s.B + 1) := by
    intro j hj hj'
    have := (hs.support j hj).1
    omega
  exact (cw9.proof a s hs hw w).trans
    (Nat.mul_le_mul_left _ ((a9M.proof a s (s.B + 1) hs hw le_rfl ht).trans hr))

theorem donor_surplus (w : Node → K) :
    Vv A bo8 w + donorMargin ≤ Fintype.card (apU A bo8) := by
  obtain ⟨hr, hm⟩ := P5_8_2.of_children qHvCGFa.proof qNtJgmd.proof qZtSHva.proof P6_8_1.proof
  have hR := stack_le donor_shape donor_width hr w
  have hdim := cqa A bo8 donor_shape donor_width
  rcases hm with ⟨hT, hS, hV⟩
  rw [hT, hS, hV] at hdim
  have hnum : n * 0x62703852f02 + donorMargin + N * 0x1098bf757c00 =
      bo8.m * A * 0x12e20e912 + 0x5e143ee4d6c := by decide
  omega

theorem A9_6978 :
    0 < chartCaps.C ∧ 2 * chartCaps.C < chartCaps.J ∧ chartCaps.J < chartCaps.B := by
  have hB : small.B = 105 := rfl
  have hJ : small.J = 33 := rfl
  have hC : small.C = 16 := rfl
  simp only [chartCaps, a₀, D, e, hB, hJ, hC]
  decide

theorem bct_6978 : chartCaps.C ≤ chartCaps.B ∧ 2 * chartCaps.C ≤ chartCaps.J ∧
    chartCaps.J ≤ chartCaps.B + chartCaps.C := by
  obtain ⟨_, hCJ, hJB⟩ := A9_6978
  refine ⟨?_, hCJ.le, ?_⟩ <;> omega

end
end Koala6993.ProfileList

section Divisibility6978
set_option autoImplicit true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000
namespace Koala6993.ProfileList
noncomputable section
open i4 (K p)
open P5_8 (Equation donorCaps)
open P5_8_3 (mem_nativeBand)
open PolynomialDifferential MvPolynomial

private theorem separant_not_dvd_6978 {F : Equation} {i : Fin 3}
    (hF : F ≠ 0) (hi : 0 < jetDegree F i) (hc : jetDegree F i < ringChar K) :
    ¬ F ∣ separant F i := by
  have hn := separant_ne_zero F i
    (jetDegreeCastsNeZero_of_ringChar (Or.inr hc) _ hi le_rfl)
  have hd := jetDegree_separant_le_sub_one F i
  rintro ⟨S, he⟩
  have hS : S ≠ 0 := fun h => hn (by rw [he, h, mul_zero])
  unfold jetDegree at hd hi
  rw [he, degreeOf_mul_eq hF hS] at hd
  omega

private theorem cNr_6978 (i : Fin 3) {F : Equation} (hF : Prime F)
    (hsep : ¬ F ∣ separant F i) (a : ℕ) (ha : a < ringChar K)
    {S : Equation} (hS : ¬ F ∣ S) :
    ¬ F ∣ jetDerivative (F ^ a * S) i a := by
  induction a generalizing S with
  | zero => simpa only [pow_zero, one_mul, jetDerivative_zero] using hS
  | succ a ih =>
    let V := ((a + 1 : ℕ) : Equation) * (separant F i * S) + F * separant S i
    have hstep : separant (F ^ (a + 1) * S) i = F ^ a * V := by
      rw [separant, pderiv_mul, pderiv_pow, Nat.add_sub_cancel, pow_succ F a]
      dsimp only [V, separant]
      ring
    have hu : IsUnit ((a + 1 : ℕ) : Equation) := by
      rw [← map_natCast (C : K →+* Equation)]
      exact (isUnit_iff_ne_zero.mpr
        (natCast_ne_zero_of_ringChar_eq_zero_or_lt (Or.inr ha) (Nat.succ_pos _) le_rfl)).map C
    have hV : ¬ F ∣ V := by
      intro hd
      have h := (dvd_add_left (dvd_mul_right F (separant S i))).mp hd
      exact (hF.dvd_or_dvd (hu.dvd_mul_left.mp h)).elim hsep hS
    rw [jetDerivative_eq_iterate, Function.iterate_succ_apply]
    change ¬ F ∣ jetDerivative (separant (F ^ (a + 1) * S) i) i a
    rw [hstep]
    exact ih (Nat.lt_of_succ_lt ha) hV

private theorem exact_power_6978 {F R : Equation} {l : ℕ}
    (h : ¬ F ^ l ∣ R) : ∃ a < l, F ^ a ∣ R ∧ ¬ F ^ (a + 1) ∣ R := by
  induction l with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases hd : F ^ a ∣ R
    · exact ⟨a, Nat.lt_succ_self a, hd, h⟩
    · obtain ⟨b, hb, hdiv, hnext⟩ := ih hd
      exact ⟨b, hb.trans (Nat.lt_succ_self a), hdiv, hnext⟩

theorem c3_6978 :
    ∀ (F R : Equation) (l : ℕ), Irreducible F → 0 < jetTotalDegree F →
      jetTotalDegree F ≤ smallCaps.B → R ∈ P5_8_3.nativeBand donorCaps →
      (∀ (i : Fin 3) (r : ℕ), r < l → F ∣ jetDerivative R i r) → F ^ l ∣ R := by
  intro F R l hF hpos hsmall hband hderiv
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, 0 < jetDegree F i := by
    by_contra! hn
    have hw := jetTotalDegree_le_mul F hn
    simp only [Nat.mul_zero] at hw
    exact (Nat.not_lt_of_ge hw) hpos
  have hchar : ringChar K = p := ringChar.eq K p
  have hf : jetDegree F i < ringChar K := by
    rw [hchar]
    exact (jetDegree_le_total F i).trans_lt (hsmall.trans_lt (by decide))
  have hr : jetDegree R i < ringChar K := by
    rw [hchar]
    exact (jetDegree_le_total R i).trans_lt ((mem_nativeBand.mp hband).1.trans_lt (by decide))
  by_contra hnot
  obtain ⟨a, hal, ⟨S, hRS⟩, hnext⟩ := exact_power_6978 hnot
  have hR : R ≠ 0 := by
    rintro rfl
    exact hnot (dvd_zero _)
  have hS : S ≠ 0 := fun h => hR (by rw [hRS, h, mul_zero])
  have hquot : ¬ F ∣ S := by
    rintro ⟨U, rfl⟩
    exact hnext ⟨U, hRS.trans (by rw [pow_succ F a, mul_assoc])⟩
  have hdeg : jetDegree R i = a * jetDegree F i + jetDegree S i := by
    rw [hRS]
    simp only [jetDegree, degreeOf_mul_eq (pow_ne_zero _ hF.ne_zero) hS,
      degreeOf_pow_eq _ _ _ hF.ne_zero]
  have ha : a ≤ jetDegree R i := by
    rw [hdeg]
    calc
      a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * jetDegree F i := Nat.mul_le_mul_left a hi
      _ ≤ _ := Nat.le_add_right _ _
  exact cNr_6978 i hF.prime (separant_not_dvd_6978 hF.ne_zero hi hf)
    a (ha.trans_lt hr) hquot (hRS ▸ hderiv i a hal)

end
end Koala6993.ProfileList
end Divisibility6978

section ChartGeometry6978
set_option autoImplicit true
set_option synthInstance.maxHeartbeats 400000
namespace Koala6993.ProfileList
noncomputable section
open i4 P5_8 P5_8_5 MvPolynomial
open aFz (GS aIz bJy)
open scoped BigOperators

private theorem ab6_6978 (L R : BL 2) :
    ke L R = Ideal.span {L} ⊔ Ideal.span {R} := by
  simp only [ke, ← Ideal.span_union, Set.singleton_union]

private theorem cancel_cut_6978 {L R x : BL 2} (h : IsRelPrime L R)
    (hx : R * x ∈ Ideal.span {L}) : x ∈ Ideal.span {L} :=
  Ideal.mem_span_singleton.mpr (h.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hx))

private theorem bDL_6978 {L R : BL 2} (hrel : IsRelPrime L R) :
    Function.Injective (LinearMap.mulLeft nU (Ideal.Quotient.mk (Ideal.span {L}) R)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk (Ideal.span {L}) R * Ideal.Quotient.mk (Ideal.span {L}) a =
    Ideal.Quotient.mk (Ideal.span {L}) R * Ideal.Quotient.mk (Ideal.span {L}) b at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (cancel_cut_6978 hrel h)

theorem component_count_6978 {L R : BL 2} (hL : L ≠ 0)
    (hrel : IsRelPrime L R) (F : ProperCharts6978 L R) :
    F.count ≤ L.totalDegree * R.totalDegree := by
  classical
  by_cases he : F.count = 0
  · simp [he]
  let I : Ideal (BL 2) := Ideal.span {L}
  have hI : I ≠ ⊤ := by
    have hF := F.minimal ⟨0, Nat.pos_of_ne_zero he⟩
    rw [ab6_6978] at hF
    intro ht
    exact hF.isPrime.ne_top (top_le_iff.mp (ht ▸ le_sup_left.trans hF.le))
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hL hI
  rw [Nat.card_fin] at hd
  change (affineHilbertPolynomial I).natDegree + 1 = 3 at hd
  have hdI : (affineHilbertPolynomial I).natDegree = 2 := by omega
  have hpure (P : Ideal (BL 2)) (hP : P ∈ (ke L R).minimalPrimesFinset) :
      (affineHilbertPolynomial P).natDegree = 1 :=
    dOy hL hrel (Ideal.mem_minimalPrimesFinset.mp hP)
  have hsum := principalCut_sum_factorial_mul_leadingCoeff_minimalPrimes_le (bDL_6978 hrel)
    (le_rfl : R.totalDegree ≤ R.totalDegree) (fun P hP => by
      change _ = (affineHilbertPolynomial I).natDegree - 1
      rw [hpure P (by rwa [ab6_6978]), hdI])
  rw [← ab6_6978, mul_assoc] at hsum
  change _ ≤ (R.totalDegree : ℚ) * affineDegree I at hsum
  rw [affineDegree_span_singleton hL, mul_comm] at hsum
  have hs : (∑ P ∈ (ke L R).minimalPrimesFinset, affineDegree P) ≤
      (L.totalDegree : ℚ) * R.totalDegree := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun P hP => ?_) hsum
    rw [affineDegree, hpure P hP, hdI]
  have hunit (i : Fin F.count) : (1 : ℚ) ≤ affineDegree (F.component i) := by
    obtain ⟨z, hz⟩ := linear_degree_integral _ (dOy hL hrel (F.minimal i))
    have hpos := affineDegree_pos (F.minimal i).isPrime.ne_top
    rw [hz] at hpos ⊢
    exact_mod_cast (Int.add_one_le_of_lt (show 0 < z by exact_mod_cast hpos))
  have hb : (F.count : ℚ) ≤ (L.totalDegree : ℚ) * R.totalDegree := by
    calc
      _ = ∑ _ : Fin F.count, (1 : ℚ) := by simp
      _ ≤ ∑ i, affineDegree (F.component i) := Finset.sum_le_sum fun i _ => hunit i
      _ = ∑ P ∈ Finset.univ.image F.component, affineDegree P :=
        (Finset.sum_image F.distinct.injOn).symm
      _ ≤ ∑ P ∈ (ke L R).minimalPrimesFinset, affineDegree P :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro P hP
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
          exact Ideal.mem_minimalPrimesFinset.mpr (F.minimal i)) (fun P _ _ => affineDegree_nonneg P)
      _ ≤ _ := hs
  exact_mod_cast hb

private def Bt_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T) :
    (BL 2 ⧸ P) →ₐ[nU] nU :=
  Ideal.Quotient.liftₐ P (aeval y) fun q hq => hy.1 q hq

private def amk_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T) :
    VF P T →ₐ[nU] nU :=
  IsLocalization.Away.liftAlgHom (f := Bt_6978 hy)
    (Ideal.Quotient.mk P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)

private theorem aII_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T)
    (q : BL 2) : amk_6978 hy (localize P T q) = eval y q :=
  IsLocalization.Away.lift_eq (g := (Bt_6978 hy).toRingHom)
    (Ideal.Quotient.mk P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)
    (Ideal.Quotient.mk P q)

private theorem bfV_6978 {P : Ideal (BL 2)} {T : Chart 2} {y : Fin 3 → nU} (hy : y ∈ chartOpen P T)
    (q : jo) : amk_6978 hy (qR P T q) = eval (T.output y) q := by
  have hu := congrArg (amk_6978 hy) (cKm P T)
  rw [map_mul, aII_6978, map_one] at hu
  have hi : amk_6978 hy (aOc P T) = (eval y T.denominator)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hy.2).mpr ((mul_comm _ _).trans hu)
  have h : (amk_6978 hy).comp (qR P T) = aeval (T.output y) := by
    apply MvPolynomial.algHom_ext
    intro i
    change amk_6978 hy (qR P T (MvPolynomial.X i)) = aeval (T.output y) (MvPolynomial.X i)
    rw [qR, aeval_X, map_mul, aII_6978, hi, aeval_X, Chart.output, div_eq_mul_inv]
  exact DFunLike.congr_fun h q

private theorem cMz_6978 {P : Ideal (BL 2)} {T : Chart 2} [P.IsPrime]
    (hD : T.denominator ∉ P) {z : VF P T}
    (hz : ∀ y (hy : y ∈ chartOpen P T), amk_6978 hy z = 0) : z = 0 := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj
    (Ideal.Quotient.mk P T.denominator) z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  change z * localize P T T.denominator ^ m = localize P T q at ha
  have hq : q ∈ P := by
    have hmul : T.denominator * q ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := nU) P]
      intro y hy
      change eval y (T.denominator * q) = 0
      by_cases hyD : eval y T.denominator = 0
      · rw [map_mul, hyD, zero_mul]
      · have hy' : y ∈ chartOpen P T := ⟨hy, hyD⟩
        have he := congrArg (amk_6978 hy') ha
        rw [map_mul, map_pow, aII_6978, aII_6978, hz y hy', zero_mul] at he
        rw [map_mul, ← he, mul_zero]
    exact (‹P.IsPrime›.mem_or_mem hmul).resolve_left hD
  have hq0 : localize P T q = 0 := by
    change algebraMap (BL 2 ⧸ P) (VF P T)
      (Ideal.Quotient.mk P q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  rw [hq0] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (S := VF P T)
    (Ideal.Quotient.mk P T.denominator)).pow m).mul_right_cancel
      (ha.trans (zero_mul _).symm)

private def KT_6978 (j : ℕ) : jo :=
  ∑ i : Fin k, C ((i.val.choose j : nU) * center ^ (i.val - j)) * MvPolynomial.X i

private theorem d2w_6978 (y : Fin k → nU) (j : ℕ) :
    eval y (KT_6978 j) = awb y j := by
  simp [KT_6978, awb]

private theorem dH7_6978 {P : Ideal (BL 2)} {T : Chart 2}
    (hT : ∀ y ∈ chartOpen P T, ∀ j : Fin 3, awb (T.output y) j.val = y j) [P.IsPrime]
    (hD : T.denominator ∉ P) :
    (qR P T).comp (aeval fun j : Fin 3 => KT_6978 j.val) = localize P T := by
  apply MvPolynomial.algHom_ext
  intro j
  change qR P T (aeval (fun j : Fin 3 => KT_6978 j.val) (MvPolynomial.X j)) =
    localize P T (MvPolynomial.X j)
  rw [aeval_X, ← sub_eq_zero]
  apply cMz_6978 hD
  intro y hy
  rw [map_sub, bfV_6978 hy, aII_6978 hy, d2w_6978, eval_X, hT y hy j, sub_self]

theorem enK_6978 {L R : BL 2} (F : ProperCharts6978 L R) (i : Fin F.count) :
    (F.ideal i).IsPrime ∧
      (affineHilbertPolynomial (F.ideal i)).natDegree =
        (affineHilbertPolynomial (F.component i)).natDegree := by
  let P := F.component i
  let T := F.bY i
  let : P.IsPrime := (F.minimal i).isPrime
  have hD : T.denominator ∉ P := F.den_reg i
  have hne : Ideal.Quotient.mk P T.denominator ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hD
  let : IsDomain (VF P T) := Localization.Away.isDomain hne
  have hreg := (IsRegular.of_ne_zero hne).1
  change (vanishingIdeal nU (T.output '' chartOpen P T)).IsPrime ∧
    (affineHilbertPolynomial (vanishingIdeal nU (T.output '' chartOpen P T))).natDegree =
      (affineHilbertPolynomial P).natDegree
  rw [bHO hD]
  refine ⟨RingHom.ker_isPrime _, le_antisymm ?_ ?_⟩
  · let E := awayPresentationEquiv P T.denominator
    exact (natDegree_affineHilbertPolynomial_le_of_injective
      (E.symm.toAlgHom.comp (Ideal.kerLiftAlg (qR P T)))
      (E.symm.injective.comp (Ideal.kerLiftAlg_injective (qR P T)))).trans
      (natDegree_affineHilbertPolynomial_awayPresentationIdeal_le P T.denominator)
  · exact natDegree_affineHilbertPolynomial_le_of_away_range P T.denominator hreg
      (qR P T)
      (fun q => ⟨_, DFunLike.congr_fun (dH7_6978 (F.recover i) hD) q⟩) le_rfl

private abbrev kA6978 (m : ℕ) :=
  GS (m * chartCaps.B) (m * chartCaps.J) (m * chartCaps.C)

private theorem band_mul_6978 {m n : ℕ} {p q : BL 2}
    (hp : p ∈ kA6978 m) (hq : q ∈ kA6978 n) : p * q ∈ kA6978 (m + n) := by
  simpa only [kA6978, Nat.add_mul] using bJy hp hq

private theorem one_band_zero_6978 : (1 : BL 2) ∈ kA6978 0 := by
  have hw : weightedTotalDegree Fin.val (1 : BL 2) = 0 := by
    rw [← C_1, weightedTotalDegree_C]
  exact aIz.mpr ⟨totalDegree_one.le, hw.le, (degreeOf_one _).le⟩

private theorem chart_rank_6978 {L R : BL 2} (F : ProperCharts6978 L R)
    (i : Fin F.count) (m : ℕ) :
    affineHilbertFunction (F.ideal i) m ≤
      Module.finrank nU (aEl (F.component i) chartCaps m) := by
  let P := F.component i
  let T := F.bY i
  let : P.IsPrime := (F.minimal i).isPrime
  change affineHilbertFunction (vanishingIdeal nU (T.output '' chartOpen P T)) m ≤ _
  rw [bHO (F.den_reg i)]
  let j := IsScalarTower.toAlgHom nU (BL 2 ⧸ P) (VF P T)
  let δ := localize P T T.denominator
  have hδ : IsUnit δ :=
    IsLocalization.Away.algebraMap_isUnit (S := VF P T)
      (Ideal.Quotient.mk P T.denominator)
  let y (a : Fin k) := localize P T (T.numerator a) * aOc P T
  have hy (a : Fin k) : δ * y a = localize P T (T.numerator a) := by
    change localize P T T.denominator * (localize P T (T.numerator a) * aOc P T) = _
    rw [mul_left_comm _ (localize P T (T.numerator a)), cKm, mul_one]
  let V (n : ℕ) := (aEl P chartCaps n).map j.toLinearMap
  let W (n : ℕ) := (V n).comap (LinearMap.mulLeft nU (δ ^ n))
  have hW (n : ℕ) (z : VF P T) :
      z ∈ W n ↔ ∃ p ∈ kA6978 n, localize P T p = δ ^ n * z := by
    change δ ^ n * z ∈ V n ↔ _
    simp only [V, aEl, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap,
      Submodule.mem_map, AlgHom.toLinearMap_apply, localize, j]
  have hD : T.denominator ∈ kA6978 1 := by
    rw [kA6978, Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact aIz.mpr (F.bands i).1
  have hN (a : Fin k) : T.numerator a ∈ kA6978 1 := by
    rw [kA6978, Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact aIz.mpr ((F.bands i).2 a)
  have hpow (n : ℕ) : T.denominator ^ n ∈ kA6978 n := by
    induction n with
    | zero => simpa only [pow_zero] using one_band_zero_6978
    | succ n ih => rw [pow_succ]; exact band_mul_6978 ih hD
  have hmono : Monotone W := by
    intro n l hnl z hz
    obtain ⟨p, hp, he⟩ := (hW _ _).mp hz
    refine (hW _ _).mpr ⟨T.denominator ^ (l - n) * p, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel hnl] using band_mul_6978 (hpow (l - n)) hp
    · rw [map_mul, map_pow, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnl]
  have hmul (a : Fin k) (n : ℕ) (z : VF P T) (hz : z ∈ W n) :
      y a * z ∈ W (n + 1) := by
    obtain ⟨p, hp, he⟩ := (hW _ _).mp hz
    refine (hW _ _).mpr ⟨p * T.numerator a, band_mul_6978 hp (hN a), ?_⟩
    rw [map_mul, he, ← hy a, pow_succ]
    ac_rfl
  have h0 : (1 : VF P T) ∈ W 0 :=
    (hW _ _).mpr ⟨1, one_band_zero_6978, by simp⟩
  let Q := RingHom.ker (qR P T).toRingHom
  let ι : (jo ⧸ Q) →ₐ[nU] VF P T := Ideal.kerLiftAlg (qR P T)
  have hmem (x : quotientDegreeLE Q m) : δ ^ m * ι x.val ∈ V m := by
    obtain ⟨p, hp, he⟩ := mem_quotientDegreeLE.mp x.property
    change ι x.val ∈ W m
    rw [← he]
    change aeval y p ∈ W m
    simpa only [Nat.one_mul] using aeval_mem_of_forall_mul_mem y hmono h0 hmul hp
  let f : quotientDegreeLE Q m →ₗ[nU] V m :=
    (((LinearMap.mulLeft nU (δ ^ m)).comp ι.toLinearMap).domRestrict
      (quotientDegreeLE Q m)).codRestrict (V m) hmem
  have hf : Function.Injective f := by
    intro x z hxz
    have h : δ ^ m * ι x.val = δ ^ m * ι z.val := congrArg Subtype.val hxz
    exact Subtype.ext (Ideal.kerLiftAlg_injective (qR P T) ((hδ.pow m).mul_left_cancel h))
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (Submodule.finrank_map_le _ _)

private theorem component_ranks_6978 {L R : BL 2} (F : ProperCharts6978 L R) :
    ∃ shift : ℕ, ∀ m : ℕ,
      (∑ i, Module.finrank nU (aEl (F.component i) chartCaps m)) ≤
        Module.finrank nU (aEl (ke L R) chartCaps (m + shift)) := by
  classical
  obtain ⟨s, hs⟩ := Ideal.exists_separators_of_pairwise_not_le
    (fun i => (F.minimal i).isPrime) (fun i j hij =>
      Ideal.not_le_of_mem_minimalPrimes (F.minimal i) (F.minimal j) (fun h => hij (F.distinct h)))
  let cost (i : Fin F.count) :=
    (s i).totalDegree + (s i).weightedTotalDegree Fin.val + (s i).degreeOf (Fin.last 2)
  let shift := ∑ i, cost i
  obtain ⟨hc, hj, hb⟩ := A9_6978
  have hJ : 0 < chartCaps.J := by omega
  have hB : 0 < chartCaps.B := by omega
  have hsBand (i : Fin F.count) : s i ∈ kA6978 shift := by
    have hcost : cost i ≤ shift :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change (s i).totalDegree + (s i).weightedTotalDegree Fin.val +
      (s i).degreeOf (Fin.last 2) ≤ shift at hcost
    exact aIz.mpr
      ⟨(show (s i).totalDegree ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hB),
       (show (s i).weightedTotalDegree Fin.val ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hJ),
       (show (s i).degreeOf (Fin.last 2) ≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hc)⟩
  refine ⟨shift, fun m => ?_⟩
  let U (i : Fin F.count) := aEl (F.component i) chartCaps m
  let V := aEl (ke L R) chartCaps (m + shift)
  let q := LinearMap.pi fun i => (Ideal.Quotient.factorₐ nU (F.minimal i).le).toLinearMap
  let f : ((i : Fin F.count) → U i) →ₗ[nU] ((i : Fin F.count) → BL 2 ⧸ F.component i) :=
    LinearMap.pi fun i =>
      (LinearMap.mulLeft nU (Ideal.Quotient.mk (F.component i) (s i))).comp
        ((U i).subtype.comp (LinearMap.proj i))
  have hf : Function.Injective f := by
    intro x y he
    funext i
    let : (F.component i).IsPrime := (F.minimal i).isPrime
    have hne : Ideal.Quotient.mk (F.component i) (s i) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (fun h => (hs i i).mp h rfl)
    exact Subtype.ext (mul_left_cancel₀ hne (congrFun he i))
  have hmem (x : (i : Fin F.count) → U i) : f x ∈ V.map q := by
    have hr (i : Fin F.count) :
        ∃ p ∈ kA6978 m, Ideal.Quotient.mk (F.component i) p = (x i).val :=
      Submodule.mem_map.mp (x i).property
    choose p hp he using hr
    refine Submodule.mem_map.mpr
      ⟨Ideal.Quotient.mk (ke L R) (∑ j, p j * s j),
       Submodule.mem_map.mpr ⟨_, Submodule.sum_mem _ fun j _ => band_mul_6978 (hp j) (hsBand j), rfl⟩, ?_⟩
    funext i
    change Ideal.Quotient.mk (F.component i) (∑ j, p j * s j) =
      Ideal.Quotient.mk (F.component i) (s i) * (x i).val
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_mul, he, mul_comm]
    · intro j _ hji
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((F.component i).mul_mem_left _ ((hs j i).mpr hji))
    · simp
  have (i : Fin F.count) : Module.Free nU (U i) := Module.Free.of_divisionRing nU _
  change (∑ i, Module.finrank nU (U i)) ≤ Module.finrank nU V
  rw [← Module.finrank_pi_fintype]
  exact (LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hmem)
    (fun _ _ he => hf (congrArg Subtype.val he))).trans (Submodule.finrank_map_le q V)

theorem qIWmIFe_6978 {L R : BL 2} (F : ProperCharts6978 L R) :
    ∃ shift : ℕ, ∀ m : ℕ,
      (∑ i, affineHilbertFunction (F.ideal i) m) ≤
        Module.finrank nU (aEl (ke L R) chartCaps (m + shift)) := by
  obtain ⟨shift, hs⟩ := component_ranks_6978 F
  exact ⟨shift, fun m => (Finset.sum_le_sum fun i _ => chart_rank_6978 F i m).trans (hs m)⟩

end
end Koala6993.ProfileList
end ChartGeometry6978
end Z6978KListDefs

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false
-- Source: ProximityPrize.SubmissionLower.ProfileListCompanion
section Z6978KListCompanion
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000

namespace Koala6993.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps bo8 donorCaps Gq tariffShape)
open scoped Polynomial BigOperators

def DonorSurplus (w:Node→K) :Prop :=
  Vv A bo8 w+donorMargin≤Fintype.card (apU A bo8)
structure Allocation (a :Jn) :Prop where
  total:a.B≤105
  index :a.J≤33
  top:a.C≤16
  top_total:a.C≤a.B
  top_index :2*a.C≤a.J
  index_total:a.J≤a.B+a.C
  capacity :0<a.B→donorMargin≤(gap A+2)*Gq a
structure Companion (Q:Equation) (w:Node→K) where
  common :Equation
  common_ne :common≠0
  allocation :Allocation (caps common)
  jO:Equation
  leftNative :Equation
  azo:Q=jO*leftNative
  removed_support : ∃ l:ℕ,apQ.initial jO∣apQ.initial common^l
  right:BL 2
  right_ne :right≠0
  coprime :IsRelPrime (apQ.initial leftNative) right
  left_band : let s := (smallCaps.wD (caps common)).repair
              apQ.initial leftNative∈aFz.GS s.B s.J s.C
  right_band : let s := (donorCaps.wD (caps common)).repair
               right∈aFz.GS s.B s.J s.C
  roots : ∀ f∈close A w,differentialSpecialization common f≠0 →
    MvPolynomial.eval (apQ.ahT f) (apQ.initial leftNative)=0 ∧
    MvPolynomial.eval (apQ.ahT f) right=0
def Companion.left {Q:Equation} {w:Node→K} (d:Companion Q w) :=
  apQ.initial d.leftNative

end
end Koala6993.ProfileList

open _root_ renaming Fin.sum_univ_succ → zCS, Int.reduceAdd → z10, Int.reduceDiv → zS8, Int.reduceMod → z6y, Int.reduceSub → zci, MvPolynomial.eval → zY9, Nat.add_le_add_left → z3b, Nat.sub_le_sub_right → zIu, Polynomial → zM1, Polynomial.C → z1z, Polynomial.coeff_C → zFI, RingHom.injective → zyB, Submodule.subset_span → zBO
section
set_option autoImplicit true
namespace Koala6993.ProfileList
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative gR
open aR (ao embed extend af jet Z8 wU)
open i4 (K Node node N gap close)
open P5_8 (bo8 Equation)
open P5_8_3 (rows)
open anj (line bdm bfX)
open bzr (cX8)
open qC8CERb (coeffForm specialize Yw shift_jetDerivative coeff_iterate_zero atJet_eq_const)
def lastCut:ℕ:=bo8.m*A - 1
def step:ℕ:=gap A+2
private def Bounded (F:zM1 (Polynomial ao)) (b:ℕ) :Prop :=
  ∀ j,(F.coeff j).natDegree≤b+step*j
private theorem afg {F G:zM1 (Polynomial ao)} {a b:ℕ}
    (hF:Bounded F a) (hG:Bounded G b) :Bounded (F*G) (a+b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega
private theorem aCs (f :(Polynomial ao)) {a :ℕ} (hf :f.natDegree≤a) :
    Bounded (z1z f) a := by
  intro j
  by_cases h:j=0
  · simpa [h] using hf
  · simp [zFI,h]
private theorem bmr {ι:Type*} (s :Finset ι)
    (f :ι→zM1 (Polynomial ao)) (b:ι→ℕ) (hf : ∀ i∈s,Bounded (f i) (b i)) :
    Bounded (∏ i∈s,f i) (∑ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using aCs (1 :(Polynomial ao)) (a :=0) (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact afg (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))
private theorem aMs {f :zM1 (Polynomial ao)} {b:ℕ} (hf :Bounded f b) (n:ℕ) :
    Bounded (f^n) (b*n) := by
  induction n with
  | zero=>simpa using aCs (1 :(Polynomial ao)) (a :=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact afg ih hf
private abbrev weight (i:Fin 3) :ℕ:=N - i.val
private theorem avr (P:af 3) (S U:(Polynomial ao)) (T:ℕ)
    (hP : ∀ e∈P.support,(P.coeff e).natDegree+e.sum (fun i k=>weight i*k)≤T)
    (hS:S.natDegree≤N) (hU:U.natDegree≤A+2) (j:ℕ) :
    ((line P S U).coeff j).natDegree≤T+step*j:= by
  let F (i:Fin 3) :zM1 (Polynomial ao) :=
    z1z (jet S i)+Polynomial.C (jet U i)*Polynomial.X
  have hF (i:Fin 3) :Bounded (F i) (weight i) := by
    intro k
    have hs : (jet S i).natDegree≤weight i :=
      (natDegree_hasseDeriv_le S i.val).trans (zIu hS _)
    have hu: (jet U i).natDegree≤weight i+step:= by
      refine (natDegree_hasseDeriv_le U i.val).trans ((zIu hU _).trans ?_)
      have hi:=i.isLt
      change 179499 - i.val≤(131071 - i.val)+48428
      omega
    change ((z1z (jet S i)+Polynomial.C (jet U i) *
      Polynomial.X).coeff k).natDegree≤weight i+step*k
    rw [Polynomial.coeff_add,zFI,Polynomial.coeff_C_mul_X]
    by_cases h0:k=0
    · simpa [h0] using hs
    · by_cases h1 :k=1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm :=afg (aCs (P.coeff m) le_rfl)
    (bmr m.support (fun i=>F i^m i) (fun i=>weight i*m i)
      (fun i _=>aMs (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)
set_option maxRecDepth 12000 in
theorem paid_root {w:Node→K} {T:ℕ} {R:Equation} {i:Fin 3} {r :ℕ}
    (hR:R∈rows w T) (hcut:T+r*step≤lastCut) {f :(Polynomial K)}
    (hf :f∈close A w) :differentialSpecialization (jetDerivative R i r) f=0:= by
  classical
  let P:=coeffForm (MvPolynomial.map embed R)
  let S:=extend f
  have hS:S.natDegree≤N := by
    apply Polynomial.natDegree_map_le.trans
    by_cases h:f=0
    · simp [h]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 hf.1)
  obtain ⟨s,hsub,hs⟩:=Finset.exists_subset_card_eq hf.2
  let x (k :Node) :ao:=embed (node k)
  let L:=mL x s
  have horder :wU P S (r+1) := by
    apply bfX P S L (S8 x s).ne_zero
    intro V hV j hj
    have hU: (L*V).natDegree≤A+2 :=
      natDegree_mul_le.trans (by
        change (mL x s).natDegree+V.natDegree≤A+2
        rw [ZQ,hs]
        exact z3b hV _)
    have hd: ((line P S (L*V)).coeff j).natDegree<bo8.m*s.card:= by
      have hle :T+step*j≤lastCut:= by
        rw [Nat.mul_comm r step] at hcut
        exact (z3b (Nat.mul_le_mul_left step (Nat.lt_succ_iff.mp hj)) T).trans hcut
      rw [hs]
      exact ((avr P S _ T (Yw hR) hS hU j).trans hle).trans_lt
        (Nat.sub_lt (Nat.mul_pos (by decide :0<bo8.m) (by decide :0<A)) Nat.one_pos)
    have hx :Function.Injective x :=(zyB embed).comp node.injective
    apply cX8 _ s x hx bo8.m _ j hd
    intro k hk c
    have hhit :=(Finset.mem_filter.mp (hsub hk)).2
    have hag: (S+c•(L*V)).eval (x k)=embed (w k) := by
      have hL:L.eval (x k)=0:=arK x s k hk
      rw [eval_add,eval_smul,eval_mul,hL,zero_mul,smul_zero,add_zero]
      change (f.map embed).eval (embed (node k))= _
      rw [eval_map,eval₂_hom,hhit]
    have hr :R ∈ ⨅ k :Node,(localConstraintAt (d:=2) bo8.m (node k) (w k)).ker :=hR.2
    have hc:SatisfiesLocalConstraints bo8.m (node k) (w k) R :=
      ((Submodule.mem_iInf _).mp hr k)
    rw [bdm,specialize]
    exact X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ hag
      (hc.map embed _ _ _ _)
  apply (Polynomial.map_injective embed (zyB embed))
  rw [map_differentialSpecialization,Polynomial.map_zero,← specialize,atJet_eq_const,
    shift_jetDerivative]
  apply coeff_iterate_zero i (Z8 P S) (D:=r+1) _ r 0 (by simp)
  intro e he
  by_contra hne
  exact (not_le_of_gt he) (horder e (MvPolynomial.mem_support_iff.mpr hne))
end
end Koala6993.ProfileList
end
section
set_option autoImplicit true
namespace Koala6993.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial Finset ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark UniqueFactorizationMonoid
open P5_8 (Equation bo8 donorCaps donor_shape Jn caps Gq)
open P5_8_3 (rows nativeBand dM powerCaps layerBound layerCost mem_nativeBand actual_caps initial_caps repair_band c54)
open scoped Polynomial BigOperators
open P5_8_3 (mem_rows derivative_band initial_mul)
open P5_8_3 (cofactor_eq group_cutoffs)
open qmRQvQa (matrix_dimension)
open qmRQvQa (S6 telescope caps_pow)
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
private def necessary (w:Node→K) :Set Equation :=
  {P | ∃ (T:ℕ) (R:Equation) (i:Fin 3) (r :ℕ),
    R∈rows w T∧T+r*step≤lastCut∧P=jetDerivative R i r}
private def necessarySpace (w:Node→K) :Submodule K Equation :=
  Submodule.span K (necessary w)
private def powerAt (T:ℕ) :ℕ:=(lastCut - T)/step+1
private theorem choose_row {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (hnonzero : ∃ P∈necessarySpace w,P≠0) :
    ∃ P∈necessarySpace w,P≠0 ∧
      ∀ F:Equation,Irreducible F→F∣Q→0<jetTotalDegree F→F∣P →
        ∀ R∈necessarySpace w,F∣R:= by
  classical
  let S:=necessarySpace w
  let _:StrongNormalizationMonoid Equation :=UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors :=normalizedFactors Q
  let bad:=factors.toFinset.filter
    (fun F=>0<jetTotalDegree F ∧ ∃ R∈S,¬ F∣R)
  have hprod: (∏ F∈bad,F)∣Q :=
    ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Multiset.toFinset_prod_dvd_prod factors)).trans (prod_normalizedFactors hQ.1).dvd
  have hcard:bad.card≤105:= calc
    bad.card = ∑ _F∈bad,(1 :ℕ) := by simp
    _ ≤ ∑ F∈bad,jetTotalDegree F :=
      Finset.sum_le_sum fun F hF=>(Finset.mem_filter.mp hF).2.1
    _≤jetTotalDegree Q :=
      sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight bad id hQ.1 hprod
    _≤105:=hQ.2.1
  have hfield :105≤Nat.card K:= by
    rw [Nat.card_eq_fintype_card]
    exact (show 105≤Fintype.card Node by rw [IRSProfile.card_index]; decide).trans
      (Fintype.card_le_of_injective node node.injective)
  let blocked (F:Equation) :Submodule K S :=
    ((Ideal.span ({F} : Set Equation)).restrictScalars K).comap S.subtype
  have hmem (F:Equation) (R:S) :R∈blocked F↔F∣(R:Equation) :=
    Ideal.mem_span_singleton
  have hpick : ∃ P:S,(P:Equation)≠0 ∧ ∀ F∈bad,¬ F∣(P:Equation) := by
    rcases bad.eq_empty_or_nonempty with hbad | ⟨F,hF⟩
    · obtain ⟨P,hP,hP0⟩:=hnonzero
      exact ⟨⟨P,hP⟩,hP0,by simp [hbad]⟩
    · have hproper (G:Equation) (hG:G∈bad) :blocked G ≠ ⊤ := by
        obtain ⟨R,hR,hnd⟩:=(Finset.mem_filter.mp hG).2.2
        intro he
        exact hnd ((hmem G ⟨R,hR⟩).mp (he ▸ Submodule.mem_top))
      obtain ⟨P,hP⟩:=Submodule.exists_forall_notMem_of_card_le bad blocked hproper
        (hcard.trans hfield)
      have hav (G:Equation) (hG:G∈bad) : ¬ G∣(P:Equation) :=
        fun hd=>hP G hG ((hmem G P).mpr hd)
      exact ⟨P,fun hz=>hav F hF (hz ▸ dvd_zero F),hav⟩
  obtain ⟨P,hP0,hP⟩:=hpick
  refine ⟨P.val,P.property,hP0,?_⟩
  intro F hF hdQ hdeg hdP R hR
  by_contra hn
  obtain ⟨G,hG,ha⟩:=exists_mem_normalizedFactors_of_dvd hQ.1 hF hdQ
  have hdegG:0<jetTotalDegree G :=
    hdeg.trans_le (weightedTotalDegree_le_of_dvd jetDegreeWeight ha.dvd
      (ne_zero_of_mem_normalizedFactors hG))
  have hbad:G∈bad:=Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr hG,hdegG,R,hR,fun hd=>hn (ha.dvd.trans hd)⟩
  exact hP G hbad (ha.dvd_iff_dvd_left.mp hdP)
private theorem necessary_band (w:Node→K) :necessarySpace w≤nativeBand donorCaps := by
  apply Submodule.span_le.mpr
  rintro P ⟨T,R,i,r,hR,_,rfl⟩
  exact derivative_band ((mem_rows.mp hR).1) i r
private theorem necessary_root {w:Node→K} {P:Equation} (hP:P∈necessarySpace w)
    {f :(Polynomial K)} (hf :f∈close A w) :differentialSpecialization P f=0:= by
  have hle :necessarySpace w≤(differentialSpecializationHom (d:=2) f).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,R,i,r,hR,hp,rfl⟩
    exact paid_root hR hp hf
  exact hle hP
private theorem necessary_nonzero {w:Node→K} (hs :DonorSurplus w) :
    ∃ P∈necessarySpace w,P≠0:= by
  have hp:0<donorMargin:= by decide
  have hr :Vv A bo8 w<Fintype.card (apU A bo8) :=
    (Nat.lt_add_of_pos_right hp).trans_le hs
  obtain ⟨P,hP,hT,hloc⟩:=interpolant donor_shape donor_width w hr
  refine ⟨P,zBO ⟨lastCut,P,0,0,?_,?_,(jetDerivative_zero ..).symm⟩,hP.1⟩
  · exact mem_rows.mpr ⟨mem_nativeBand.mpr hP.2,Nat.le_sub_one_of_lt hT,hloc⟩
  · simp
private theorem bound_cost (a :Jn) (l:ℕ) :layerBound a l≤layerCost a l:= by
  by_cases hf :dM (powerCaps a l) donorCaps
  · simpa only [layerBound,layerCost,ite_eq_left hf] using qfaXGOd.proof (donorCaps.wD (powerCaps a l))
  · simp only [layerBound,layerCost,ite_eq_right hf,le_refl]
private theorem cutoff_cost (a :Jn) (ha :0<a.B) :
    (∑ T∈range (lastCut+1),layerCost a (powerAt T))≤ step*Gq a := by
  rw [cofactor_eq a ha]
  refine group_cutoffs lastCut step (donorCaps.B/a.B) (by decide) (fun i=>layerCost a (i+1)) ?_
  intro i hi
  exact ite_eq_right (fun h=>(Nat.not_succ_le_self i)
    (((Nat.le_div_iff_mul_le ha).mpr h.1).trans hi))
private theorem cutoff_rank (w:Node→K) (G:Equation) (hG:G≠0)
    (hs :DonorSurplus w) (hd : ∀ T≤lastCut,∀ R∈rows w T,G^powerAt T∣R) :
    donorMargin ≤ ∑ T∈range (lastCut+1),layerBound (caps G) (powerAt T) := by
  have h:=matrix_dimension A bo8 donor_shape (by decide) (by decide) w (rows w lastCut)
    (fun _ hc hw hl=>mem_rows.mpr ⟨hc,Nat.le_sub_one_of_lt hw,hl⟩)
  have hdim:=Nat.le_of_add_le_add_left (hs.trans h)
  refine hdim.trans (telescope w lastCut (fun T=>layerBound (caps G) (powerAt T)) ?_)
  intro T hT
  rw [layerBound,← caps_pow G hG]
  exact S6 w T _ (pow_ne_zero _ hG) (hd T hT)
theorem companion_exists (w : Node → K) (Q : Equation) (hQ : ato small Q)
    (hroot : ∀ f ∈ close A w, differentialSpecialization Q f = 0) :
    Nonempty (Companion Q w) := by
  have hs : DonorSurplus w := donor_surplus w
  obtain ⟨P,hP,hPn,havoid⟩:=choose_row hQ (necessary_nonzero hs)
  obtain ⟨d⟩:=qVHZuid.proof Q P hQ.1 hPn
  have hn:d.divisor≠0:= fun hz=>hQ.1 (d.azo.trans (by rw [hz,zero_mul]))
  have hR:d.right≠0:= fun hz=>hPn (d.az7.trans (by rw [hz,mul_zero]))
  have hG:=ne_zero_of_dvd_ne_zero hn d.common_dvd
  have hGQ:d.common∣Q:=d.common_dvd.trans ⟨d.left,d.azo⟩
  have hCaps :dM (caps d.common) smallCaps :=(apQ.eHq hQ hGQ).2
  obtain ⟨hcB,hcJ,hJC⟩:=actual_caps (apQ.initial d.common)
  rw [initial_caps] at hcB hcJ hJC
  have hpower (T:ℕ) (ht:T≤lastCut) (R:Equation) (hR:R∈rows w T) :
      d.common^powerAt T∣R:= by
    apply d.combine
    intro F hF hFQ hFP hpos
    apply c3_6978 F R (powerAt T) hF hpos (apQ.eHq hQ hFQ).2.1 (mem_rows.mp hR).1
    intro i r hr
    have hmul :=(Nat.le_div_iff_mul_le (show 0<step by decide)).mp
      (Nat.le_of_lt_succ (show r<(lastCut - T)/step+1 from hr))
    have hpaid :T+r*step≤lastCut:= by omega
    exact havoid F hF hFQ hpos hFP _ (zBO ⟨T,R,i,r,hR,hpaid,rfl⟩)
  have halloc:Allocation (caps d.common) := by
    refine ⟨hCaps.1,hCaps.2.1,hCaps.2.2,hcB,hcJ,hJC,fun hb => ?_⟩
    exact (cutoff_rank w d.common hG hs hpower).trans
      ((sum_le_sum fun T _=>bound_cost (caps d.common) (powerAt T)).trans (cutoff_cost _ hb))
  have hl:=(congrArg apQ.initial d.azo).trans (initial_mul _ _)
  have hr :=(congrArg apQ.initial d.az7).trans (initial_mul _ _)
  refine ⟨⟨d.common,hG,halloc,d.divisor,d.left,d.azo,d.support,
    apQ.initial d.right,apQ.b6j hR,q0KdFsb.proof _ _ d.coprime,?_,?_,?_⟩⟩
  · apply repair_band
    rw [initial_caps]
    exact c54 hQ.1 d.common_dvd d.azo hQ.2
  · apply repair_band
    rw [initial_caps]
    exact c54 hPn d.common_dvd d.az7 (mem_nativeBand.mp (necessary_band w hP))
  · intro f hf hgf
    have hg:zY9 (apQ.ahT f) (apQ.initial d.common)≠0:= by
      rw [apQ.bHS]
      exact (map_ne_zero_iff _ apQ.bch).mpr hgf
    obtain ⟨l,hd⟩:=d.support
    have hd' := map_dvd (zY9 (apQ.ahT f)) hd
    rw [map_pow] at hd'
    have hdn:=ne_zero_of_dvd_ne_zero (pow_ne_zero l hg) hd'
    have hzL:=congrArg (zY9 (apQ.ahT f)) hl
    have hzR:=congrArg (zY9 (apQ.ahT f)) hr
    rw [apQ.bHS,hroot f hf,map_zero,map_mul] at hzL
    rw [apQ.bHS,necessary_root hP hf,map_zero,map_mul] at hzR
    exact ⟨(mul_eq_zero.mp hzL.symm).resolve_left hdn,(mul_eq_zero.mp hzR.symm).resolve_left hdn⟩
end
end Koala6993.ProfileList
end
end Z6978KListCompanion


section Z6993KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

namespace Koala6993.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48428 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨33, 0, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 404736245926) (cofactor_zero 33) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨31, 1, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 412159432326) (cofactor_index 31 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨30, 2, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 405105706632) (cofactor_index 30 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨28, 3, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 407872021567) (cofactor_index 28 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨26, 4, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 406852589520) (cofactor_index 26 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨23, 5, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 411112090231) (cofactor_index 23 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨19, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 412769020314) (cofactor_index 19 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨13, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 411075225610) (cofactor_index 13 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 33
  | 1 => 31
  | 2 => 30
  | 3 => 28
  | 4 => 26
  | 5 => 23
  | 6 => 19
  | _ => 13

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 7 ∧ b < cutoff j := by
  have hj : j ≤ 7 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 8 ≤ j by omega) cutoff_8
  have hc : (gap A + 2) * Gq ⟨cutoff j, j, 0⟩ < donorMargin := by
    interval_cases j
    all_goals simp only [cutoff]
    · exact cutoff_0
    · exact cutoff_1
    · exact cutoff_2
    · exact cutoff_3
    · exact cutoff_4
    · exact cutoff_5
    · exact cutoff_6
    · exact cutoff_7
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)
noncomputable def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨27262249, 8257318, 4063125⟩ := by
  have ha : a₀ small = 27262249 := rfl
  have hd : D small = 8257318 := rfl
  have he : e small = 4063125 := by
    have hx : t * (small.C - 1) + k - 2 = 4063125 := rfl
    have hy : D small / 2 = 4128659 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 60707981140626813 := by decide +kernel

private def fee (r n : ℕ) := 82647 * r + 48426 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 8257318, 4063125⟩) (componentCap a) + 60707981140626813

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82647 := rfl
  have hgap : gap A = 48426 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ < 6457040932911975714

private theorem band_of_forall {b stop j c : ℕ}
    (h : ∀ k : Fin (stop - b), total ⟨b + k.val, j, c⟩ < 6457040932911975714) :
    Band b stop j c := by
  intro i hl hu
  have hk := h ⟨i - b, by omega⟩
  rwa [show b + (i - b) = i by omega] at hk

private theorem cost_0_0 : Band 0 33 0 0 := band_of_forall (by decide +kernel)
private theorem cost_1_0 : Band 1 31 1 0 := band_of_forall (by decide +kernel)
private theorem cost_2_0 : Band 2 30 2 0 := band_of_forall (by decide +kernel)
private theorem cost_2_1 : Band 1 30 2 1 := band_of_forall (by decide +kernel)
private theorem cost_3_0 : Band 3 28 3 0 := band_of_forall (by decide +kernel)
private theorem cost_3_1 : Band 2 28 3 1 := band_of_forall (by decide +kernel)
private theorem cost_4_0 : Band 4 26 4 0 := band_of_forall (by decide +kernel)
private theorem cost_4_1 : Band 3 26 4 1 := band_of_forall (by decide +kernel)
private theorem cost_4_2 : Band 2 26 4 2 := band_of_forall (by decide +kernel)
private theorem cost_5_0 : Band 5 23 5 0 := band_of_forall (by decide +kernel)
private theorem cost_5_1 : Band 4 23 5 1 := band_of_forall (by decide +kernel)
private theorem cost_5_2 : Band 3 23 5 2 := band_of_forall (by decide +kernel)
private theorem cost_6_0 : Band 6 19 6 0 := band_of_forall (by decide +kernel)
private theorem cost_6_1 : Band 5 19 6 1 := band_of_forall (by decide +kernel)
private theorem cost_6_2 : Band 4 19 6 2 := band_of_forall (by decide +kernel)
private theorem cost_6_3 : Band 3 19 6 3 := band_of_forall (by decide +kernel)
private theorem cost_7_0 : Band 7 13 7 0 := band_of_forall (by decide +kernel)
private theorem cost_7_1 : Band 6 13 7 1 := band_of_forall (by decide +kernel)
private theorem cost_7_2 : Band 5 13 7 2 := band_of_forall (by decide +kernel)
private theorem cost_7_3 : Band 4 13 7 3 := band_of_forall (by decide +kernel)

private theorem total_lt {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ < 6457040932911975714 := by
  have hc' : c ≤ j / 2 := by omega
  interval_cases j
  all_goals interval_cases c
  · exact cost_0_0 b (by omega) hb
  · exact cost_1_0 b (by omega) hb
  · exact cost_2_0 b (by omega) hb
  · exact cost_2_1 b (by omega) hb
  · exact cost_3_0 b (by omega) hb
  · exact cost_3_1 b (by omega) hb
  · exact cost_4_0 b (by omega) hb
  · exact cost_4_1 b (by omega) hb
  · exact cost_4_2 b (by omega) hb
  · exact cost_5_0 b (by omega) hb
  · exact cost_5_1 b (by omega) hb
  · exact cost_5_2 b (by omega) hb
  · exact cost_6_0 b (by omega) hb
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb
  · exact cost_7_0 b (by omega) hb
  · exact cost_7_1 b (by omega) hb
  · exact cost_7_2 b (by omega) hb
  · exact cost_7_3 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact total_lt hj hb hc ht hi

end Koala6993.ProfileList
end Z6993KListTariff

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false
-- Source: ProximityPrize.SubmissionLower.ProfileListAssembly
section Z6993KListCore
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000



open _root_ renaming Fin.last → zym, Finset → zJe, Finset.sum_add_distrib → zfW, Finset.sum_mul → zkq, Fintype.card → zhP, Fintype.equivFinOfCardEq → zFl, MvPolynomial.eval → zY9, Nat.add_le_add → z9f, Nat.add_le_add_left → z3b, Nat.cast_nonneg → zqJ, Nat.le_add_right → z8K, Nat.mul_add → zws, Nat.mul_le_mul_left → zBI
section
set_option autoImplicit true
namespace Koala6993.ProfileList
noncomputable section
open i4 MvPolynomial Finset Filter
open P5_8 (Jn Equation caps donorCaps)
open P5_8_5
open scoped BigOperators Polynomial
open P5_8_5 (cp0)
open P5_8_5 (within mix_mono mix_symm jetCaps_ok repair_ok floor_mix)
open qTS2oyd (addCaps jetCaps_mul)
open i4 (aTZ)
private theorem image_slope {L R:BL 2} (hL:L≠0) (hR:R≠0)
    (hrel :IsRelPrime L R) (F:ProperCharts6978 L R)
    (hd : ∀ i,(affineHilbertPolynomial (F.ideal i)).natDegree=1) :
    (∑ i,affineDegree (F.ideal i))≤ mix (jetCaps L) (jetCaps R) chartCaps := by
  obtain ⟨shift,hshift⟩:=qIWmIFe_6978 F
  obtain ⟨hu₁,hu₂,hu₃⟩:=A9_6978
  have hu:=(tendsto_add_atTop_nat shift).eventually
    (qTS2oyd.proof L R hL hR hrel chartCaps hu₁ hu₂ hu₃)
  have he : ∀ᶠ m:ℕ in atTop,∀ i:Fin F.count,
      (affineHilbertPolynomial (F.ideal i)).eval (m:ℚ) =
        (affineHilbertFunction (F.ideal i) m:ℚ) :=
    eventually_all.mpr fun i=>eventually_eval_affineHilbertPolynomial (F.ideal i)
  let s := ∑ i,affineDegree (F.ideal i)
  let t := ∑ i,(affineHilbertPolynomial (F.ideal i)).coeff 0
  let M:=mix (jetCaps L) (jetCaps R) chartCaps
  let B:=boxDifference chartCaps (jetCaps L) (jetCaps R) 0
  have hle : ∀ᶠ m:ℕ in atTop,s*(m:ℚ)+t≤M*(m:ℚ)+(M*shift+B) := by
    filter_upwards [he,hu] with m hm hq
    have hs :s*(m:ℚ)+t=(∑ i,affineHilbertFunction (F.ideal i) m:ℕ) := by
      rw [Nat.cast_sum,zkq,← zfW]
      exact Finset.sum_congr rfl fun i _=>(linear_eval _ (hd i) _).symm.trans (hm i)
    rw [hs]
    refine ((Nat.cast_le (α:=ℚ)).mpr (hshift m)).trans ?_
    rw [boxDifference_linear,Nat.cast_add,mul_add,add_assoc] at hq
    exact hq
  exact cp0 hle
private def sumCaps {ι:Type*} (s :zJe ι) (a :ι→Jn) :Jn :=
  ⟨∑ i∈s,(a i).B,∑ i∈s,(a i).J,∑ i∈s,(a i).C⟩
private theorem eOT {ι:Type*} (s :zJe ι) (p:ι→BL 2)
    (h: (∏ i∈s,p i)≠0) :jetCaps (∏ i∈s,p i)=sumCaps s (jetCaps ∘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [jetCaps,sumCaps]
    rw [← MvPolynomial.C_1,weightedTotalDegree_C]
  | insert i s hi ih =>
    rw [prod_insert hi] at h ⊢
    rw [jetCaps_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),ih (right_ne_zero_of_mul h)]
    simp [sumCaps,addCaps,hi]
private theorem sum_mix {ι:Type*} (s :zJe ι) (a :ι→Jn) (b u:Jn) :
    (∑ i∈s,mix (a i) b u)=mix (sumCaps s a) b u:= by
  simp only [mix,sumCaps,Nat.cast_sum,zkq,zfW]
private theorem caps_mono {L R:BL 2} (h:L∣R) (hR:R≠0) :
    within (jetCaps L) (jetCaps R) := by
  obtain ⟨V,rfl⟩:=h
  rw [jetCaps_mul (left_ne_zero_of_mul hR) (right_ne_zero_of_mul hR)]
  exact ⟨z8K ..,z8K ..,z8K ..⟩
private theorem left_ne {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w) :
    d.left≠0:= by
  apply apQ.b6j
  rw [d.azo] at hQ
  exact right_ne_zero_of_mul hQ
theorem ePy {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w)
    {F:FactorCharts6978 d.left d.right} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w)
    (hcover : ∀ f∈T,∃ i j,Gp f∈(F.charts i).image j) :
    gap A*T.card≤ offCommonFee (caps d.common) := by
  classical
  let p (i:Fin F.count) :=apQ.initial (F.factor i)
  have hL:=left_ne hQ d
  have hdvd (i:Fin F.count) :p i∣d.left :=
    (dvd_prod_of_mem p (mem_univ i)).trans F.bKQ
  have hn (i:Fin F.count) :p i≠0:=ne_zero_of_dvd_ne_zero hL (hdvd i)
  have hrel (i:Fin F.count) :IsRelPrime (p i) d.right:=d.coprime.of_dvd_left (hdvd i)
  let I:=Σ i:Fin F.count,Fin (F.charts i).count
  let C (i:I) :=(F.charts i.1).ideal i.2
  have dim (i:I) : (affineHilbertPolynomial (C i)).natDegree=1 :=
    (enK_6978 (F.charts i.1) i.2).2.trans
      (dOy (hn i.1) (hrel i.1) ((F.charts i.1).minimal i.2))
  let a :=(smallCaps.wD (caps d.common)).repair
  let b:=(donorCaps.wD (caps d.common)).repair
  have hs :jetCaps (∏ i,p i)=sumCaps univ (jetCaps ∘ p) :=
    eOT _ _ (ne_zero_of_dvd_ne_zero hL F.bKQ)
  have ha :within (sumCaps univ (jetCaps ∘ p)) a := by
    rw [← hs]
    exact ⟨(caps_mono F.bKQ hL).1.trans (aFz.aIz.mp d.left_band).1,
      (caps_mono F.bKQ hL).2.1.trans (aFz.aIz.mp d.left_band).2.1,
      (caps_mono F.bKQ hL).2.2.trans (aFz.aIz.mp d.left_band).2.2⟩
  have hb:within (jetCaps d.right) b:=aFz.aIz.mp d.right_band
  have hcount:zhP I≤ componentCap (caps d.common) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ i,(p i).totalDegree*d.right.totalDegree :=
        sum_le_sum fun i _=>component_count_6978 (hn i) (hrel i) (F.charts i)
      _=(sumCaps univ (jetCaps ∘ p)).B*(jetCaps d.right).B :=
        (zkq ..).symm
      _≤_:=Nat.mul_le_mul (ha.1.trans (by rfl)) (hb.1.trans (by rfl))
  have hdeg: (∑ i,affineDegree (C i))≤(properDegree (caps d.common) :ℚ) := by
    have hsum: (∑ i,affineDegree (C i))≤ mix a b chartCaps := by
      obtain ⟨_,hc,hj⟩:=A9_6978
      have h₁:=mix_mono ha (jetCaps_ok d.right) hc.le hj.le
      have h₂:mix (jetCaps d.right) a chartCaps≤ mix b a chartCaps :=
        mix_mono hb (repair_ok (smallCaps.wD (caps d.common))) hc.le hj.le
      rw [mix_symm (jetCaps d.right) a,mix_symm b a] at h₂
      calc
        _ = ∑ i,∑ j,affineDegree (C ⟨i,j⟩) :=Fintype.sum_sigma _
        _ ≤ ∑ i,mix (jetCaps (p i)) (jetCaps d.right) chartCaps :=
          sum_le_sum fun i _=>image_slope (hn i) d.right_ne (hrel i) (F.charts i) (fun j=>dim ⟨i,j⟩)
        _=mix (sumCaps univ (jetCaps ∘ p)) (jetCaps d.right) chartCaps :=
          sum_mix _ (jetCaps ∘ p) _ _
        _≤_:=h₁.trans h₂
    choose z hz using fun i:I=>linear_degree_integral (C i) (dim i)
    have hint : (∑ i,affineDegree (C i))=((∑ i,z i:ℤ) :ℚ) := by simp [hz,Int.cast_sum]
    have hfloor :=(Int.floor_mono hsum).trans_eq (floor_mix a b chartCaps (repair_ok _) (repair_ok _) bct_6978)
    rw [hint,Int.floor_intCast] at hfloor
    rw [hint]
    exact_mod_cast hfloor
  let part (i:I) :=T.filter fun f=>Gp f∈(F.charts i.1).image i.2
  have hc:T.card ≤ ∑ i,(part i).card:= by
    apply (card_le_card (t:=univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i,j,hij⟩:=hcover f hf
    exact mem_biUnion.mpr ⟨⟨i,j⟩,mem_univ _,mem_filter.mpr ⟨hf,hij⟩⟩
  have hp (i:I) : (gap A:ℚ)*(part i).card≤(errors A:ℚ)*affineDegree (C i)+gap A :=
    (aTZ (T:=part i) (fun _ hf=>ht (mem_filter.mp hf).1) agreement_ok
      (enK_6978 (F.charts i.1) i.2).1 (dim i)
      (fun _ hf=>zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2)).1
  have hq: (T.card:ℚ) ≤ ∑ i,((part i).card:ℚ) := by exact_mod_cast hc
  have hbill: (gap A:ℚ)*T.card≤(errors A:ℚ)*properDegree (caps d.common) +
      gap A*componentCap (caps d.common) := calc
    _≤(gap A:ℚ) * ∑ i,((part i).card:ℚ) :=mul_le_mul_of_nonneg_left hq (zqJ _)
    _ = ∑ i,(gap A:ℚ)*(part i).card:=mul_sum ..
    _≤_:=sum_le_sum fun i _=>hp i
    _=(errors A:ℚ)*(∑ i,affineDegree (C i))+gap A*zhP I:= by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_comm (zhP I:ℚ)]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hdeg (zqJ _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (zqJ _))
  unfold offCommonFee
  exact_mod_cast hbill
end
end Koala6993.ProfileList
end
section
set_option autoImplicit true
set_option maxRecDepth 4000
namespace Koala6993.ProfileList
noncomputable section
open i4 apQ MvPolynomial PolynomialDifferential UniqueFactorizationMonoid
open P5_8 (chartOpen ke)
open scoped Polynomial BigOperators
open cxa (cVd cfE)
local instance :StrongNormalizationMonoid Equation :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
private theorem charts (G:Equation) (R:BL 2) (hG:ato small G) :
    ∃ F:ProperCharts6978 (initial G) R,∀ f :(Polynomial K),f.degree<k →
      differentialSpecialization G f=0 →
      differentialSpecialization (separant G (zym 2)) f≠0 →
      zY9 (ahT f) R=0 → ∃ j,Gp f∈F.image j:= by
  classical
  let S:=(ke (initial G) R).minimalPrimesFinset.filter fun J=>T4 G∉J
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  have he (i:Fin S.card) :=Finset.mem_filter.mp (e i).property
  have hm (i:Fin S.card) : (e i).val∈(ke (initial G) R).minimalPrimes :=
    Ideal.mem_minimalPrimesFinset.mp (he i).1
  let F:ProperCharts6978 (initial G) R := {
    count:=S.card
    component:= fun i=>(e i).val
    distinct :=Subtype.val_injective.comp e.injective
    minimal:=hm
    bY:= fun _=>bY G (initial G)
    den_reg:= fun i h=>(he i).2 ((hm i).isPrime.mem_of_pow_mem t h)
    bands := fun _=> by
      simp only [bY]
      exact ⟨b0p hG,fun j =>
        eFC (G:=G) small_shape hG (cxb.proof small small_shape G hG) j⟩
    recover := fun _ x hx j=>a2o G (initial G) x (fun hz=>hx.2 (by
      change zY9 x (T4 G^t)=0
      rw [map_pow,hz,zero_pow (by decide :t≠0)])) j }
  refine ⟨F,?_⟩
  intro f hf hroot hsep hR
  let ev :=zY9 (ahT f)
  have hL:ev (initial G)=0:= by rw [bHS,hroot,map_zero]
  have hS:ev (T4 G)≠0:= by
    rw [eom]
    exact (map_ne_zero_iff RG bch).mpr hsep
  have hcut:ke (initial G) R≤RingHom.ker ev := by
    simp only [ke,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hL,hR⟩
  let: (RingHom.ker ev).IsPrime :=RingHom.ker_isPrime ev
  obtain ⟨J,hJ,hpoint⟩:=Ideal.exists_minimalPrimes_le hcut
  let v : ↥S:=⟨J,Finset.mem_filter.mpr
    ⟨Ideal.mem_minimalPrimesFinset.mpr hJ,fun h=>hS (hpoint h)⟩⟩
  let i:=e.symm v
  refine ⟨i,ahT f,?_,dIj G (initial G) f hf hroot hS⟩
  change ahT f∈chartOpen (e i).val (bY G (initial G))
  rw [e.apply_symm_apply v]
  exact ⟨fun _ h=>hpoint h,by
    change ev (T4 G^t)≠0
    rw [map_pow]
    exact pow_ne_zero _ hS⟩
theorem factor_charts {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (d:Companion Q w) :
    ∃ F:FactorCharts6978 d.left d.right,
      ∀ f∈close A w,ae8 Q f→differentialSpecialization d.common f≠0 →
        ∃ i j,Gp f∈(F.charts i).image j:= by
  classical
  have hLn:d.leftNative≠0:= fun h =>
    hQ.1 (d.azo.trans (by rw [h,mul_zero]))
  have hLQ:d.leftNative∣Q:=⟨d.jO,d.azo.trans (mul_comm _ _)⟩
  let S:=(normalizedFactors d.leftNative).toFinset
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  let G (i:Fin S.card) :=(e i).val
  have hG (i:Fin S.card) :ato small (G i) :=
    eHq hQ ((dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (e i).property)).trans hLQ)
  choose C hC using fun i=>charts (G i) d.right (hG i)
  have hprod: (∏ i,initial (G i))∣d.left:= by
    have hs : (∏ g∈S,g)∣d.leftNative :=
      (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hLn).dvd
    have hm:=map_dvd cVd hs
    rw [map_prod] at hm
    change (∏ g∈S,initial g)∣d.left at hm
    have he : (∏ i,initial (G i)) = ∏ g∈S,initial g :=
      (e.prod_comp (fun g : ↥S=>initial g.val)).trans (Finset.prod_coe_sort S initial)
    rwa [he]
  refine ⟨⟨S.card,G,hprod,C⟩,?_⟩
  intro f hf hr ho
  obtain ⟨g,hgi,hgd,hgr,hgs⟩:=hr
  have hgL:g∣d.leftNative := by
    rw [d.azo] at hgd
    rcases hgi.prime.dvd_mul.mp hgd with h | h
    · obtain ⟨l,hl⟩:=d.removed_support
      have hz :=map_dvd (zY9 (ahT f)) ((map_dvd cVd h).trans hl)
      change zY9 (ahT f) (initial g) ∣
        zY9 (ahT f) (initial d.common^l) at hz
      rw [bHS,hgr,map_zero,zero_dvd_iff,map_pow,bHS] at hz
      exact (pow_ne_zero l ((map_ne_zero_iff RG bch).mpr ho) hz).elim
    · exact h
  obtain ⟨g',hmem,hassoc⟩:=exists_mem_normalizedFactors_of_dvd hLn hgi hgL
  obtain ⟨hroot,hsep⟩:=cfE hassoc hgr hgs
  let v : ↥S:=⟨g',Multiset.mem_toFinset.mpr hmem⟩
  let i:=e.symm v
  have hi:G i=g' := congrArg Subtype.val (e.apply_symm_apply v)
  obtain ⟨j,hj⟩:=hC i f hf.1 (by rwa [hi]) (by rwa [hi]) (d.roots f hf ho).2
  exact ⟨i,j,hj⟩
end
end Koala6993.ProfileList
end
section
set_option autoImplicit true
namespace Koala6993.ProfileList
noncomputable section
open i4 Finset PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps tariffShape)
open scoped Polynomial BigOperators
private theorem add_tail (h:ℕ) :h+h*(h-1)=h^2 := by
  cases h with
  | zero=>rfl
  | succ h=>rw [Nat.succ_sub_one]; ring
private theorem first_order {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:DifferentialPolynomial K 1}
    (hq:bRZ s Q) (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤lowFee s := by
  classical
  let U:=T.filter (ae8 Q)
  let V:=T.filter fun f => ¬ ae8 Q f
  obtain ⟨F,hF,hcov⟩:=byX.proof s hs Q hq
  have hcap:=cOg (T:=U) (fun _ hf=>ht (mem_filter.mp hf).1) ha (Or.inl rfl)
    F (cxe.proof s hs F hF) (fun f hf =>
      hcov f (ht (mem_filter.mp hf).1).1 (mem_filter.mp hf).2)
  have hU:gap A*U.card≤errors A*R₁ s+gap A*F.count:= by
    have hcast:gap A*U.card≤errors A*(1*R₁ s)+gap A*F.count:= by
      exact_mod_cast hcap
    simpa only [one_mul] using hcast
  obtain ⟨G,hG,hd,htail⟩:=cxf.proof s hs Q hq
  have hV:V.card≤H s*(H s-1) := by
    apply (Polynomial.card_le_degree_of_subset_roots (p:=G) ?_).trans hd
    intro f hf
    obtain ⟨hfT,hsing⟩:=mem_filter.mp (show f∈V from hf)
    exact (Polynomial.mem_roots hG).mpr (htail f (ht hfT).1 (hroot f hfT) hsing)
  have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
  calc
    gap A*T.card=gap A*U.card+gap A*V.card:= by rw [← zws,hsizes]
    _≤(errors A*R₁ s+gap A*H s)+gap A*(H s*(H s-1)) :=
      z9f (hU.trans (z3b (zBI _ hF.count) _))
        (zBI _ hV)
    _=lowFee s := by rw [lowFee,add_assoc,← zws,add_tail]
theorem nonregular_count {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q)
    (hroot : ∀ f∈T,differentialSpecialization Q f=0 ∧ ¬ ae8 Q f) :
    gap A*T.card≤lowFee s := by
  obtain ⟨Q₁,hQ₁,hᵣ⟩:=a9N.proof s hs Q hq
  exact first_order hs ht ha hQ₁ (fun f hf=>hᵣ f (ht hf).1 (hroot f hf).1 (hroot f hf).2)
private theorem ceY {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q) (hreg : ∀ f∈T,ae8 Q f) :
    gap A*T.card≤ regularFee s := by
  obtain ⟨F,hF,hcov⟩:=apQ.of_children cxa.proof cxb.proof s hs Q hq
  have hcap:=cOg ht ha (Or.inr rfl) F
    (aFz.of_children cxc.proof cxd.proof s hs F hF)
    (fun f hf=>hcov f (ht hf).1 (hreg f hf))
  have hcast:gap A*T.card≤errors A*(2*R₂ s)+gap A*F.count:= by
    exact_mod_cast hcap
  exact hcast.trans (z3b (zBI _ hF.count) _)
private theorem tariff_shape {a :Jn} (ha :Allocation a) :Rz (tariffShape a) := by
  obtain ⟨hB,hJ,_,_,hc,_,_⟩:=ha
  have hbound:max 2 (max a.B a.J)≤105:= by omega
  have hchar :max N (105*(105-1))<p:= by decide
  refine ⟨Nat.zero_lt_one,?_,?_,?_,?_,?_,?_⟩
  · change 0< max 1 a.C
    omega
  · change 2*max 1 a.C≤ max 2 a.J
    omega
  · change max 2 a.J≤ max 2 (max a.B a.J)
    omega
  · exact (max_le_max le_rfl (Nat.mul_le_mul hbound (Nat.sub_le_sub_right hbound 1))).trans_lt hchar
  · intro j hj
    simp [tariffShape] at hj
  · intro j hj _
    simp [tariffShape] at hj
private theorem no_regular_of_zero_top {Q:Equation} (hQ:Q≠0) (hz : (caps Q).C=0)
    (f :(Polynomial K)) : ¬ ae8 Q f := by
  rintro ⟨G,_,hd,_,hs⟩
  have htop:=weightedTotalDegree_le_of_dvd (Pi.single (some (zym 2)) 1) hd hQ
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at htop
  change Q.degreeOf (some (zym 2))=0 at hz
  rw [hz] at htop
  change differentialSpecialization (pderiv (some (zym 2)) G) f≠0 at hs
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero htop)] at hs
  exact hs (map_zero (differentialSpecializationHom f))
theorem common_count {w:Node→K} {T:zJe (Polynomial K)} (ht: (T:Set (Polynomial K))⊆close A w)
    (ha :aRk A) {Q:Equation} (hq:Q≠0) (halloc:Allocation (caps Q))
    (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤ commonFee (caps Q) := by
  classical
  let a :=caps Q
  let s :=tariffShape a
  have hshape :Rz s :=tariff_shape halloc
  have horder :ato s Q:= by
    refine ⟨hq,?_,?_,?_⟩
    · change a.B≤ max 2 (max a.B a.J)
      omega
    · exact le_max_right 2 a.J
    · exact le_max_right 1 a.C
  by_cases hz :a.C=0
  · rw [commonFee,ite_eq_left hz,add_zero]
    exact nonregular_count hshape ht ha horder
      (fun f hf=>⟨hroot f hf,no_regular_of_zero_top hq hz f⟩)
  · let U:=T.filter (ae8 Q)
    let V:=T.filter fun f => ¬ ae8 Q f
    have hU:=ceY (T:=U) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun _ hf=>(mem_filter.mp hf).2)
    have hV:=nonregular_count (T:=V) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun f hf=>⟨hroot f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
    have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
    rw [← hsizes,zws,commonFee,ite_eq_right hz,add_comm (lowFee s)]
    exact z9f hU hV
end
end Koala6993.ProfileList
end
section
set_option autoImplicit true
namespace Koala6993.ProfileList
noncomputable section
open i4 PolynomialDifferential Finset
open P5_8 (Equation)
open scoped Polynomial
theorem scalar_list_of_interpolation
    (small_equation : ∀ w : i4.Node → i4.K, ∃ Q : Equation, i4.ato small Q ∧
      ∀ f ∈ i4.close A w, PolynomialDifferential.differentialSpecialization Q f = 0) :
    i4.axW A Profile.listCap := by
  classical
  intro w
  have hfin: (close A w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k≤A from agreement_ok.gt_degree)
  obtain ⟨Q,hQ,hroot⟩:=small_equation w
  obtain ⟨d⟩ := companion_exists w Q hQ hroot
  obtain ⟨F,hF⟩:=factor_charts hQ d
  let T:=hfin.toFinset
  let commonMarks :=T.filter fun f=>differentialSpecialization d.common f=0
  let offCommon :=T.filter fun f=>differentialSpecialization d.common f≠0
  let U:=offCommon.filter (ae8 Q)
  let V:=offCommon.filter fun f => ¬ ae8 Q f
  have ht (f :(Polynomial K)) (hf :f∈T) :f∈close A w:=hfin.mem_toFinset.mp hf
  have hs (f :(Polynomial K)) (hf :f∈offCommon) :f∈close A w:=ht f (mem_filter.mp hf).1
  have hz :=common_count (T:=commonMarks) (fun f hf=>ht f (mem_filter.mp hf).1) agreement_ok
    d.common_ne d.allocation (fun _ hf=>(mem_filter.mp hf).2)
  have hu:=ePy hQ.1 d (F:=F) (T:=U) (fun f hf=>hs f (mem_filter.mp hf).1)
    (fun f hf=>hF f (hs f (mem_filter.mp hf).1) (mem_filter.mp hf).2
      (mem_filter.mp (mem_filter.mp hf).1).2)
  have hv :=nonregular_count (T:=V) small_shape (fun f hf=>hs f (mem_filter.mp hf).1)
    agreement_ok hQ (fun f hf=>⟨hroot f (hs f (mem_filter.mp hf).1),(mem_filter.mp hf).2⟩)
  have hzs :commonMarks.card+offCommon.card=T.card:=card_filter_add_card_filter_not ..
  have huv :U.card+V.card=offCommon.card:=card_filter_add_card_filter_not ..
  have hcard:gap A*T.card<gap A*(Profile.listCap+1):= by
    rw [← hzs,← huv,← add_assoc,zws,zws]
    exact (z9f (z9f hz hu) hv).trans_lt (list_tariff _ d.allocation.capacity d.allocation.top_index
      d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin,by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A) (Nat.succ_le_of_lt h))) hcard⟩
end
end Koala6993.ProfileList
end

end Z6993KListCore

#print axioms Koala6993.ProfileList.scalar_list_of_interpolation


namespace Koala6993.ProfileList

theorem scalar_list : i4.axW 179497 133338308613388 :=
  scalar_list_of_interpolation (fun w => Koala6993.ScalarPlane.small77_equation_179497 w)

#print axioms scalar_list
end Koala6993.ProfileList
