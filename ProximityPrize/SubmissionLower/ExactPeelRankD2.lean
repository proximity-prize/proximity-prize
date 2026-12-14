import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.PeelRankLB

/-!
# Exact Characteristic-Free Kronecker-Pascal & Order-2 Contact Rank (`ExactPeelRankD2.lean`)

Proves `ExactPeelRank` in full generality over EVERY field `K` of
EVERY characteristic (including `ZMod 2` and `KoalaBear`), strictly kernel-checked with zero hex
receipts and standard axioms only:

1. **General Unitriangular Kernel Rank Upper Bound (`matrix_rank_le_card_sub_of_unitriangular_ker`)
   & Global Euler-Block Rank Upper Bound (`originContact_finrank_le_sum_blockMat_rank`):**
   Reusable across both `D = 2` (this module) and `D = 3` (`ExactPeelRankD3.lean`).
2. **Exact 5-Factor `d = 2` Kronecker-Pascal Slice Theorem (`peelSlice_d2_rank_eq`):**
   Using the five explicit integer polynomials `y_0 - 1`, `y_0 - y_1`, `y_0 - 2*y_1 + y_1^2`,
   `y_1 - 1`, `y_1` (all with leading coefficient `+1` under lex `(2*v_0 + v_1, v_0)`), the
   closed-form minimum formula `valClosedD2`, and an explicit `B -> B + 1` bijection on `Nat`,
   proves exact equality
   `(kroneckerPascalMat K (peelH 2 s A) (peelT 2 s (A + gap) L)).rank = (peelH 2 s A).card - peelDefect 2 s A gap L`.
3. **Exact Order-`D = 2` Region-III & Global Contact Rank Equality (`regionIII_D2_rank_eq`,
   `blockMat_D2_rank_eq`, `localContact_D2_finrank_eq_peelLB`):**
   Using the six explicit primal `Z`-polynomial factors `L_0, L_1, L_2, Y_1, Y_2, Q_2` (all with
   leading coefficient `+1` under lex `(e_0, -e_1, e_2)`) and the exact `J -> J + 1` four-interval
   counting theorem, proves exact equality
   `Module.finrank K (LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J K))) = peelLB 2 m B J`
   over every field `K` of every characteristic.
4. **Pure-Kernel `M_sub2` Compression Certificates (`cert_h18_D2_msub2_7000`,
   `cert_h18_D2_msub2_7010`):**
   Certifies both `70.00`b `(95, 130, 37)` (`17.14%` smooth `r = 2` budget, `18.54%` total) and
   `70.10`b `(115, 157, 44)` (`20.96%` smooth `r = 2` budget, `22.35%` total), including exact
   `ExactPeelRank` Siegel surplus vs `B0` deficit.
-/

namespace ProximityPrize.SubmissionLower.ExactPeelRankD2

open Polynomial MvPolynomial Matrix Finset
open ProximityPrize.SubmissionLower.SymbolicEulerRank
open ProximityPrize.SubmissionLower.PascalRankLB
open ProximityPrize.SubmissionLower.PeelCore
open ProximityPrize.SubmissionLower.PeelRankLB
open scoped BigOperators

noncomputable section

/-- Non-deprecated coefficient-of-sum helper for `MvPolynomial`. -/
private theorem mv_coeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  Finsupp.add_apply _ _ _

/-! ### 1. General Unitriangular Kernel Rank Upper Bound & Global Block Upper Bound -/

/-- **Unitriangular Kernel Rank Upper Bound (`matrix_rank_le_card_sub_of_unitriangular_ker`):**
If `S ⊆ C` indexes kernel vectors `v : S → (C → K)` of `M : Matrix R C K` that are strictly
triangular with respect to `key : C → α` (`v c c ≠ 0` and every other nonzero coordinate `c'`
satisfies `key c' < key c`), then `v` is linearly independent in `ker(M.mulVecLin)` and
`M.rank + S.card ≤ Fintype.card C` over EVERY field `K`. -/
theorem matrix_rank_le_card_sub_of_unitriangular_ker
    {R C α K : Type*} [Fintype R] [Fintype C] [DecidableEq C] [LinearOrder α] [Field K]
    (M : Matrix R C K) (S : Finset C) (key : C → α)
    (v : S → (C → K))
    (hker : ∀ c : S, M.mulVec (v c) = 0)
    (hdiag : ∀ c : S, v c c.1 ≠ 0)
    (hsupp : ∀ (c : S) (c' : C), v c c' ≠ 0 → c' = c.1 ∨ key c' < key c.1) :
    M.rank + S.card ≤ Fintype.card C := by
  classical
  let w : S → LinearMap.ker M.mulVecLin := fun c => ⟨v c, by
    rw [LinearMap.mem_ker]; exact hker c⟩
  have hli : LinearIndependent K w := by
    refine ((Fintype.linearIndependent_iff (R := K)).mpr ?_).of_comp
      (LinearMap.ker M.mulVecLin).subtype
    intro coeff hsum
    by_contra hne
    push Not at hne
    obtain ⟨c0, hc0⟩ := hne
    let Tnz : Finset S := Finset.univ.filter fun c : S => coeff c ≠ 0
    have hTne : Tnz.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0⟩⟩
    obtain ⟨cm, hcmT, hcmMax⟩ := Finset.exists_max_image Tnz (fun c : S => key c.1) hTne
    have hcm_nz : coeff cm ≠ 0 := (Finset.mem_filter.mp hcmT).2
    have hev := congrFun hsum cm.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply, Submodule.coe_subtype] at hev
    dsimp only [w] at hev
    have hzero_other : ∀ c : S, c ≠ cm → coeff c * v c cm.1 = 0 := by
      intro c hcne
      by_cases hcc : coeff c = 0
      · rw [hcc, zero_mul]
      · have hcT : c ∈ Tnz := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcc⟩
        have hkle : key c.1 ≤ key cm.1 := hcmMax c hcT
        have hv0 : v c cm.1 = 0 := by
          by_contra hvnz
          rcases hsupp c cm.1 hvnz with heq | hlt
          · exact hcne (Subtype.ext heq.symm)
          · exact not_lt_of_ge hkle hlt
        rw [hv0, mul_zero]
    rw [Finset.sum_eq_single cm (fun c _ hc => hzero_other c hc)
      (fun h => (h (Finset.mem_univ cm)).elim)] at hev
    exact mul_ne_zero hcm_nz (hdiag cm) hev
  have hcard_le : Fintype.card S ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
    hli.fintype_card_le_finrank
  have hrk_nul := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrk_nul
  have hS : Fintype.card S = S.card := Fintype.card_coe S
  change Module.finrank K (LinearMap.range M.mulVecLin) + S.card ≤ Fintype.card C
  omega

/-- Helper: `finrank` of a finite supremum of finite-dimensional submodules is at most the sum
of their `finrank`s. -/
private theorem finrank_biSup_le_sum {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Finset ι) (F : ι → Submodule K V) (hfin : ∀ i ∈ S, Module.Finite K (F i)) :
    Module.Finite K (⨆ i ∈ S, F i : Submodule K V) ∧
      Module.finrank K (⨆ i ∈ S, F i : Submodule K V) ≤
        ∑ i ∈ S, Module.finrank K (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), F i : Submodule K V) = ⊥ := by simp
    rw [hbot, Finset.sum_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a S ha ih =>
    have hfinA : Module.Finite K (F a) := hfin a (Finset.mem_insert_self a S)
    obtain ⟨hfinS, hleS⟩ := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    have hsup : (⨆ i ∈ insert a S, F i : Submodule K V) = F a ⊔ (⨆ i ∈ S, F i) := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hsup, Finset.sum_insert ha]
    have hfinSup : Module.Finite K (F a ⊔ (⨆ i ∈ S, F i) : Submodule K V) :=
      Module.Finite.iff_fg.mpr (Submodule.FG.sup (Module.Finite.iff_fg.mp hfinA)
        (Module.Finite.iff_fg.mp hfinS))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ S, F i)
    exact ⟨hfinSup, by omega⟩

/-- **Global Euler-Block Rank Upper Bound (`originContact_finrank_le_sum_blockMat_rank`):**
For EVERY jet order `D = d + 1 ≥ 1`, EVERY `m, B, J`, and EVERY field `K`, the global contact
rank on `BoxSpace (d + 1) B J K` is at most the sum of its `(s, k)` Euler-block ranks. -/
theorem originContact_finrank_le_sum_blockMat_rank (d m B J : ℕ) (K : Type*) [Field K] :
    Module.finrank K
        (LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
  classical
  let R := LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))
  let Blocks : Finset (ℕ × ℕ) :=
    (Finset.range (B + 1)).biUnion fun s =>
      (Finset.range (m + J - s)).image fun k => (s, k)
  let bLin (b : ℕ × ℕ) : (blockDomExp (d + 1) J b.1 b.2 → K) →ₗ[K] JetPoly (d + 1) K :=
    { toFun := fun v =>
        ∑ e : blockDomExp (d + 1) J b.1 b.2,
          v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + b.2 - J))
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let F (b : ℕ × ℕ) : Submodule K (JetPoly (d + 1) K) := LinearMap.range (bLin b)
  -- For each block `b = (s, k)`, `finrank (F b) ≤ (blockMat d m J s k K).rank`.
  have hFb_le : ∀ b : ℕ × ℕ,
      Module.Finite K (F b) ∧ Module.finrank K (F b) ≤ (blockMat d m J b.1 b.2 K).rank := by
    intro b
    let s := b.1
    let k := b.2
    have hfinF : Module.Finite K (F b) := LinearMap.finiteDimensional_range (bLin b)
    -- Define the target-coordinate evaluation map `evalT : JetPoly → (blockTargExp → K)`.
    let evalT : JetPoly (d + 1) K →ₗ[K] (blockTargExp (d + 1) m J s k → K) :=
      { toFun := fun Q e' => jetCoeff Q e'.1 (jetIdx e'.1 + k - J)
        map_add' := fun Q1 Q2 => by
          funext e'; simp only [Pi.add_apply, jetCoeff, mv_coeff_add, Polynomial.coeff_add]
        map_smul' := fun c Q => by
          funext e'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, jetCoeff_smul] }
    have hcomp : evalT.comp (bLin b) = (blockMat d m J s k K).mulVecLin := by
      apply LinearMap.ext; intro v; funext e'
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        bLin, evalT, LinearMap.coe_mk, AddHom.coe_mk]
      unfold jetCoeff
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun e _ => ?_
      change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
        e'.1 (jetIdx e'.1 + k - J) = blockMat d m J s k K e' e * v e
      rw [jetCoeff_smul, mul_comm]; rfl
    have hinj : Function.Injective (evalT.domRestrict (F b)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨Q, ⟨v, rfl⟩⟩ hQ
      apply Subtype.ext
      change bLin b v = 0
      ext e' u'
      change jetCoeff (bLin b v) e' u' = 0
      have hev : ∀ x : blockTargExp (d + 1) m J s k,
          jetCoeff (bLin b v) x.1 (jetIdx x.1 + k - J) = 0 := fun x => congrFun hQ x
      by_cases hmem : e' ∈ blockTargExp (d + 1) m J s k ∧ u' = jetIdx e' + k - J
      · rw [hmem.2]; exact hev ⟨e', hmem.1⟩
      · unfold bLin
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        unfold jetCoeff
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun e _ => ?_
        change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J))) e' u' = 0
        rw [jetCoeff_smul]
        suffices hz : jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J))) e' u' = 0 by
          rw [hz, mul_zero]
        by_contra hnz
        rw [originContact_apply, jetCoeff_truncContact] at hnz
        split_ifs at hnz with hlt
        · obtain ⟨hg', heul, _⟩ := backShift_tail_le e.1 (jetIdx e.1 + k - J) e' u' hnz
          obtain ⟨hgs, hlo, _⟩ := mem_blockDomExp.mp e.2
          have hu'_eq : u' = jetIdx e' + k - J := by omega
          have he'_mem : e' ∈ blockTargExp (d + 1) m J s k :=
            mem_blockTargExp.mpr ⟨hg'.trans hgs, by omega, by omega⟩
          exact hmem ⟨he'_mem, hu'_eq⟩
        · exact hnz rfl
    have hrange_le :
        LinearMap.range (evalT.domRestrict (F b)) ≤
          LinearMap.range (blockMat d m J s k K).mulVecLin := by
      rintro _ ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩
      exact ⟨v, congrFun (congrArg DFunLike.coe hcomp.symm) v⟩
    have h1 : Module.finrank K (F b) =
        Module.finrank K (LinearMap.range (evalT.domRestrict (F b))) :=
      (LinearEquiv.ofInjective _ hinj).finrank_eq
    have h2 : Module.finrank K (LinearMap.range (evalT.domRestrict (F b))) ≤
        (blockMat d m J s k K).rank :=
      Submodule.finrank_mono hrange_le
    exact ⟨hfinF, h1 ▸ h2⟩
  -- Containment `R ≤ ⨆ b ∈ Blocks, F b`.
  have hR_le : R ≤ ⨆ b ∈ Blocks, F b := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change originContact (d + 1) m K P ∈ ⨆ b ∈ Blocks, F b
    have hdecomp : P = ∑ e ∈ P.support, ∑ u ∈ (P.coeff e).support,
        (jetCoeff P e u) • jetMon K e u := by
      conv_lhs => rw [P.as_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      conv_lhs => rw [(P.coeff e).as_sum_support]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold jetMon jetCoeff
      ext e0
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hde
      · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
      · simp
    rw [hdecomp, map_sum]
    apply Submodule.sum_mem; intro e he
    rw [map_sum]
    apply Submodule.sum_mem; intro u _
    rw [map_smul]; apply Submodule.smul_mem
    obtain ⟨hB, hJ⟩ := hP e he
    let s := grade e
    let k := u + J - jetIdx e
    by_cases hk : k < m + J - s
    · have hb_mem : (s, k) ∈ Blocks := by
        dsimp only [Blocks]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hB),
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
      refine Submodule.mem_iSup_of_mem (s, k) (Submodule.mem_iSup_of_mem hb_mem ?_)
      have he_dom : e ∈ blockDomExp (d + 1) J s k :=
        mem_blockDomExp.mpr ⟨rfl, by dsimp only [k]; omega, hJ⟩
      let eD : blockDomExp (d + 1) J s k := ⟨e, he_dom⟩
      refine ⟨fun x => if x = eD then 1 else 0, ?_⟩
      dsimp only [bLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single eD]
      · rw [ite_eq_left rfl, one_smul]
        have hu_eq : jetIdx e + k - J = u := by dsimp only [k]; omega
        rw [show eD.1 = e from rfl, hu_eq]
      · intro x _ hx; rw [ite_eq_right hx, zero_smul]
      · intro h; exact absurd (Finset.mem_univ eD) h
    · have hzero : originContact (d + 1) m K (jetMon K e u) = 0 := by
        ext e' u'
        change jetCoeff (originContact (d + 1) m K (jetMon K e u)) e' u' = 0
        rw [originContact_apply, jetCoeff_truncContact]
        split_ifs with hlt
        · by_contra hnz
          obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
          have h1 := grade_eq_add_jdiff e'
          have h2 := jdiff_le_jetIdx e'
          have h3 : e' 0 ≤ (d + 1 + 1) * e' 0 := Nat.le_mul_of_pos_left _ (by omega)
          dsimp only [s, k] at hk; omega
        · rfl
      rw [hzero]; exact Submodule.zero_mem _
  obtain ⟨hfinSup, hleSup⟩ := finrank_biSup_le_sum Blocks F (fun b _ => (hFb_le b).1)
  have h1 : Module.finrank K R ≤ Module.finrank K (⨆ b ∈ Blocks, F b : Submodule K (JetPoly (d + 1) K)) :=
    Submodule.finrank_mono hR_le
  have h2 : ∑ b ∈ Blocks, Module.finrank K (F b) ≤
      ∑ b ∈ Blocks, (blockMat d m J b.1 b.2 K).rank :=
    Finset.sum_le_sum fun b _ => (hFb_le b).2
  have hsum_eq :
      ∑ b ∈ Blocks, (blockMat d m J b.1 b.2 K).rank =
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
    dsimp only [Blocks]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_image]
      intro k1 _ k2 _ h; exact (Prod.mk.inj h).2
    · intro s1 _ s2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨k2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  exact (h1.trans hleSup).trans (h2.trans_eq hsum_eq)

/-- Local contact rank at any `(x, r) : K × K` is at most the sum of the Euler-block ranks. -/
theorem localContact_finrank_le_sum_blockMat_rank (d m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K
        (LinearMap.range ((localContact (d + 1) m x r).domRestrict (BoxSpace (d + 1) B J K))) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
  rw [localContact_range_eq_originContact]
  exact originContact_finrank_le_sum_blockMat_rank d m B J K

/-! ### 2. Exact 5-Factor `d = 2` Kronecker-Pascal Slice Theorem -/

/-- Bivariate shift-by-1 algebra endomorphism `y_0 ↦ y_0 + 1`, `y_1 ↦ y_1 + 1` over any ring `K`. -/
def shift1Poly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i : Fin 2 => MvPolynomial.X i + 1

private theorem shift1Poly_monomial {K : Type*} [CommRing K] (v u : Fin 2 →₀ ℕ) :
    (shift1Poly K (MvPolynomial.monomial v (1 : K))).coeff u =
      ((v 0).choose (u 0) : K) * ((v 1).choose (u 1) : K) := by
  have hm : shift1Poly K (MvPolynomial.monomial v (1 : K)) =
      (MvPolynomial.X (0 : Fin 2) + 1) ^ (v 0) * (MvPolynomial.X (1 : Fin 2) + 1) ^ (v 1) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [shift1Poly]
  rw [hm, add_pow, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (a b : ℕ) :
      ((MvPolynomial.X (0 : Fin 2) ^ a * ((v 0).choose a : MvPolynomial (Fin 2) K)) *
        (MvPolynomial.X (1 : Fin 2) ^ b * ((v 1).choose b : MvPolynomial (Fin 2) K))).coeff u =
      if a = u 0 ∧ b = u 1 then ((v 0).choose (u 0) : K) * ((v 1).choose (u 1) : K) else 0 := by
    have hpoly :
        (MvPolynomial.X (0 : Fin 2) ^ a * ((v 0).choose a : MvPolynomial (Fin 2) K) *
          (MvPolynomial.X (1 : Fin 2) ^ b * ((v 1).choose b : MvPolynomial (Fin 2) K))) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b])
          (((v 0).choose a : K) * ((v 1).choose b : K)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      have h0 : (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 0 = a := rfl
      have h1 : (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 1 = b := rfl
      rw [h0, h1, map_mul, map_natCast, map_natCast]
      ring
    rw [hpoly, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm ![a, b] = u ↔ a = u 0 ∧ b = u 1 := by
      constructor
      · intro h
        exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 0,
               by simpa using congrFun (congrArg DFunLike.coe h) 1⟩
      · rintro ⟨ha, hb⟩
        ext i; fin_cases i
        · exact ha
        · exact hb
    by_cases h : a = u 0 ∧ b = u 1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h.1, h.2]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  simp_rw [hterm]
  by_cases ha : u 0 < v 0 + 1
  · rw [Finset.sum_eq_single (u 0)]
    · by_cases hb : u 1 < v 1 + 1
      · rw [Finset.sum_eq_single (u 1)]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
        · intro b _ hbu; rw [ite_eq_right (fun h => hbu h.2)]
        · intro h; exact absurd (Finset.mem_range.mpr hb) h
      · rw [Finset.sum_eq_zero]
        · have h0 : (v 1).choose (u 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0]
        · intro b hb'; have hne : b ≠ u 1 := by have := Finset.mem_range.mp hb'; omega
          rw [ite_eq_right (fun h => hne h.2)]
    · intro a _ hau
      exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (fun h => hau h.1)]
    · intro h; exact absurd (Finset.mem_range.mpr ha) h
  · rw [Finset.sum_eq_zero]
    · have h0 : (v 0).choose (u 0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    · intro a ha'
      exact Finset.sum_eq_zero fun b _ => by
        have hne : a ≠ u 0 := by have := Finset.mem_range.mp ha'; omega
        rw [ite_eq_right (fun h => hne h.1)]

/-- Clean `sum_subset` form of `kroneckerPascal_mulVec_eq_shift1_coeff` (handling zero coeffs). -/
private theorem kroneckerPascal_mulVec_eq_shift1_coeff' {K : Type*} [Field K]
    (H T : Finset (Fin 2 → ℕ)) (P : MvPolynomial (Fin 2) K)
    (hsupp : ∀ w : Fin 2 →₀ ℕ, P.coeff w ≠ 0 → (w : Fin 2 → ℕ) ∈ T) (u : H) :
    (kroneckerPascalMat K H T).mulVec (fun v => P.coeff (Finsupp.equivFunOnFinite.symm v.1)) u =
      (shift1Poly K P).coeff (Finsupp.equivFunOnFinite.symm u.1) := by
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hrhs_term (w : Fin 2 →₀ ℕ) :
      (shift1Poly K (MvPolynomial.monomial w (P.coeff w))).coeff
          (Finsupp.equivFunOnFinite.symm u.1) =
        (((w 0).choose (u.1 0) : K) * ((w 1).choose (u.1 1) : K)) * P.coeff w := by
    have hsm : MvPolynomial.monomial w (P.coeff w) = P.coeff w • MvPolynomial.monomial w (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, shift1Poly_monomial]
    change P.coeff w * (((w 0).choose (u.1 0) : K) * ((w 1).choose (u.1 1) : K)) = _
    ring
  simp_rw [hrhs_term]
  have hsub : P.support ⊆ T.image (Finsupp.equivFunOnFinite.symm) := by
    intro w hw
    exact Finset.mem_image.mpr ⟨(w : Fin 2 → ℕ), hsupp w (MvPolynomial.mem_support_iff.mp hw),
      Finsupp.ext fun _ => rfl⟩
  rw [Finset.sum_subset hsub (fun w _ hw => by
    rw [MvPolynomial.notMem_support_iff.mp hw, mul_zero])]
  rw [Finset.sum_image (fun v1 _ v2 _ h => by
    funext i; exact congrFun (congrArg DFunLike.coe h) i)]
  have hkp (v : T) : kroneckerPascalMat K H T u v =
      ((v.1 0).choose (u.1 0) : K) * ((v.1 1).choose (u.1 1) : K) := by
    simp only [kroneckerPascalMat, Fin.prod_univ_two]
  simp_rw [hkp]
  rw [Finset.sum_coe_sort T (fun v =>
    (((v 0).choose (u.1 0) : K) * ((v 1).choose (u.1 1) : K)) *
      P.coeff (Finsupp.equivFunOnFinite.symm v))]
  refine Finset.sum_congr rfl fun v _ => rfl

/-- Five explicit characteristic-free integer factors for `d = 2` `peelSlice`. -/
def facP (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 0 - 1
def facQ (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 0 - MvPolynomial.X 1
def facA (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 - 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
def facB (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 1 - 1
def facC (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 1

/-- Additive lex monomial order `(2*w_0 + w_1, w_0)` on `Fin 2 →₀ ℕ` (via `Prod.Lex`). -/
def peelKey2 (w : Fin 2 →₀ ℕ) : ℕ ×ₗ ℕ :=
  toLex (2 * w 0 + w 1, w 0)

private theorem peelKey2_lt_iff (w1 w2 : Fin 2 →₀ ℕ) :
    peelKey2 w1 < peelKey2 w2 ↔
      2 * w1 0 + w1 1 < 2 * w2 0 + w2 1 ∨
        (2 * w1 0 + w1 1 = 2 * w2 0 + w2 1 ∧ w1 0 < w2 0) := by
  simp [peelKey2, Prod.Lex.lt_iff]

private theorem peelKey2_injective : Function.Injective peelKey2 := by
  intro w1 w2 h
  have h1 : 2 * w1 0 + w1 1 = 2 * w2 0 + w2 1 := congrArg (fun x => (ofLex x).1) h
  have h2 : w1 0 = w2 0 := congrArg (fun x => (ofLex x).2) h
  ext i; fin_cases i
  · exact h2
  · change w1 1 = w2 1; omega

private theorem peelKey2_add_lt_add_left (a b c : Fin 2 →₀ ℕ) (h : peelKey2 a < peelKey2 b) :
    peelKey2 (c + a) < peelKey2 (c + b) := by
  rw [peelKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]
  omega

private theorem peelKey2_add_lt_add_right (a b c : Fin 2 →₀ ℕ) (h : peelKey2 a < peelKey2 b) :
    peelKey2 (a + c) < peelKey2 (b + c) := by
  rw [peelKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]
  omega

/-- Monic leading-monomial property under `peelKey2`. -/
private def IsMonicLead2 {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K)
    (e : Fin 2 →₀ ℕ) : Prop :=
  P.coeff e = 1 ∧ ∀ w : Fin 2 →₀ ℕ, P.coeff w ≠ 0 → w = e ∨ peelKey2 w < peelKey2 e

private theorem isMonicLead2_one (K : Type*) [CommRing K] :
    IsMonicLead2 (1 : MvPolynomial (Fin 2) K) 0 := by
  refine ⟨by simp, fun w hw => ?_⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · exact Or.inl h.symm
  · exact absurd rfl hw

private theorem isMonicLead2_mul {K : Type*} [CommRing K]
    {P Q : MvPolynomial (Fin 2) K} {e1 e2 : Fin 2 →₀ ℕ}
    (hP : IsMonicLead2 P e1) (hQ : IsMonicLead2 Q e2) :
    IsMonicLead2 (P * Q) (e1 + e2) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e1, e2)]
    · rw [hP.1, hQ.1, mul_one]
    · intro x hx hne
      have hsum : x.1 + x.2 = e1 + e2 := Finset.mem_antidiagonal.mp hx
      by_cases h1 : P.coeff x.1 = 0
      · rw [h1, zero_mul]
      · by_cases h2 : Q.coeff x.2 = 0
        · rw [h2, mul_zero]
        · exfalso
          rcases hP.2 x.1 h1 with hx1 | hx1
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · exact hne (Prod.ext hx1 hx2)
            · have hlt := peelKey2_add_lt_add_left x.2 e2 e1 hx2
              have h1' : e1 + x.2 = e1 + e2 := by rw [← hsum, hx1]
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · have hlt := peelKey2_add_lt_add_right x.1 e1 e2 hx1
              have h1' : x.1 + e2 = e1 + e2 := by rw [← hsum, hx2]
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
            · have hlt1 := peelKey2_add_lt_add_right x.1 e1 x.2 hx1
              have hlt2 := peelKey2_add_lt_add_left x.2 e2 e1 hx2
              have hlt := hlt1.trans hlt2
              rw [hsum] at hlt
              exact lt_irrefl _ hlt
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (e1, e2).1 + (e1, e2).2 = e1 + e2)) h
  · intro w hw
    rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    rcases hP.2 x.1 (left_ne_zero_of_mul hxne) with hx1 | hx1
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inl (by rw [← hsum, hx1, hx2])
      · exact Or.inr (by rw [← hsum, hx1]; exact peelKey2_add_lt_add_left x.2 e2 e1 hx2)
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inr (by rw [← hsum, hx2]; exact peelKey2_add_lt_add_right x.1 e1 e2 hx1)
      · exact Or.inr (by
          rw [← hsum]
          exact (peelKey2_add_lt_add_right x.1 e1 x.2 hx1).trans
            (peelKey2_add_lt_add_left x.2 e2 e1 hx2))

private theorem isMonicLead2_pow {K : Type*} [CommRing K]
    {P : MvPolynomial (Fin 2) K} {e : Fin 2 →₀ ℕ} (hP : IsMonicLead2 P e) (n : ℕ) :
    IsMonicLead2 (P ^ n) (n • e) := by
  induction n with
  | zero => simpa using isMonicLead2_one K
  | succ n ih =>
    rw [pow_succ, add_smul, one_smul]
    exact isMonicLead2_mul ih hP

/-- Multiplicative support-bound invariant for `d = 2` `peelSlice` polynomials:
every monomial `w` in `P` satisfies `w_0 + w_1 ≤ Wmax`, `2*w_0 + w_1 ≤ Umax`, `w_0 + 2*w_1 ≥ Vmin`,
and every monomial `u` in `shift1Poly K P` satisfies `2*u_0 + u_1 ≥ Ushift`. -/
private def PeelInv2 {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K)
    (Wmax Umax Vmin Ushift : ℕ) : Prop :=
  (∀ w : Fin 2 →₀ ℕ, P.coeff w ≠ 0 →
    w 0 + w 1 ≤ Wmax ∧ 2 * w 0 + w 1 ≤ Umax ∧ Vmin ≤ w 0 + 2 * w 1) ∧
  (∀ u : Fin 2 →₀ ℕ, (shift1Poly K P).coeff u ≠ 0 → Ushift ≤ 2 * u 0 + u 1)

private theorem peelInv2_one (K : Type*) [CommRing K] :
    PeelInv2 (1 : MvPolynomial (Fin 2) K) 0 0 0 0 := by
  refine ⟨fun w hw => ?_, fun u _ => Nat.zero_le _⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · subst h; simp
  · exact absurd rfl hw

private theorem peelInv2_mul {K : Type*} [CommRing K] {P Q : MvPolynomial (Fin 2) K}
    {W1 U1 V1 S1 W2 U2 V2 S2 : ℕ}
    (hP : PeelInv2 P W1 U1 V1 S1) (hQ : PeelInv2 Q W2 U2 V2 S2) :
    PeelInv2 (P * Q) (W1 + W2) (U1 + U2) (V1 + V2) (S1 + S2) := by
  refine ⟨fun w hw => ?_, fun u hu => ?_⟩
  · rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ : ∃ x ∈ Finset.antidiagonal w, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.1 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.1 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum]; simp only [Finsupp.add_apply]; omega
  · rw [map_mul, MvPolynomial.coeff_mul] at hu
    obtain ⟨x, hxmem, hxne⟩ :
        ∃ x ∈ Finset.antidiagonal u,
          (shift1Poly K P).coeff x.1 * (shift1Poly K Q).coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hu (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.2 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.2 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum]; simp only [Finsupp.add_apply]; omega

private theorem peelInv2_pow {K : Type*} [CommRing K] {P : MvPolynomial (Fin 2) K}
    {W U V S : ℕ} (hP : PeelInv2 P W U V S) (n : ℕ) :
    PeelInv2 (P ^ n) (n * W) (n * U) (n * V) (n * S) := by
  induction n with
  | zero => simpa using peelInv2_one K
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact peelInv2_mul ih hP

private def e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private def e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1

private theorem coeff_X0_eq {K : Type*} [CommRing K] (w : Fin 2 →₀ ℕ) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K).coeff w =
      if e10 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; rfl

private theorem coeff_X1_eq {K : Type*} [CommRing K] (w : Fin 2 →₀ ℕ) :
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K).coeff w =
      if e01 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; rfl

private theorem coeff_X1_sq_eq {K : Type*} [CommRing K] (w : Fin 2 →₀ ℕ) :
    (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K).coeff w =
      if Finsupp.single 1 2 = w then 1 else 0 := by
  have h : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [h, MvPolynomial.coeff_monomial]

private theorem facP_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facP K) e10 ∧ PeelInv2 (facP K) 1 2 0 2 := by
  have hsh : shift1Poly K (facP K) = MvPolynomial.X 0 := by simp [facP, shift1Poly]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facP
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, MvPolynomial.coeff_one, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10] at this),
      sub_zero]
  · intro w hw
    unfold facP at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e10 = w
    · exact Or.inl h1.symm
    · rw [ite_eq_right h1] at hw
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · right; subst h0; rw [peelKey2_lt_iff]; simp [e10]
      · rw [ite_eq_right h0, sub_self] at hw; exact absurd rfl hw
  · intro w hw
    unfold facP at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e10 = w
    · subst h1; simp [e10]
    · by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · subst h0; simp
      · simp [h1, h0] at hw
  · intro u hu
    rw [hsh, coeff_X0_eq] at hu
    split_ifs at hu with h1
    · subst h1; simp [e10]
    · exact absurd rfl hu

private theorem facQ_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facQ K) e10 ∧ PeelInv2 (facQ K) 1 2 1 1 := by
  have hsh : shift1Poly K (facQ K) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    simp [facQ, shift1Poly]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facQ
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10, e01] at this),
      sub_zero]
  · intro w hw
    unfold facQ at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq] at hw
    by_cases h1 : e10 = w
    · exact Or.inl h1.symm
    · rw [ite_eq_right h1] at hw
      by_cases h2 : e01 = w
      · right; subst h2; rw [peelKey2_lt_iff]; simp [e10, e01]
      · rw [ite_eq_right h2, sub_self] at hw; exact absurd rfl hw
  · intro w hw
    unfold facQ at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq] at hw
    by_cases h1 : e10 = w
    · subst h1; simp [e10]
    · by_cases h2 : e01 = w
      · subst h2; simp [e01]
      · simp [h1, h2] at hw
  · intro u hu
    rw [hsh, MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq] at hu
    by_cases h1 : e10 = u
    · subst h1; simp [e10]
    · by_cases h2 : e01 = u
      · subst h2; simp [e01]
      · simp [h1, h2] at hu

private theorem facA_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facA K) e10 ∧ PeelInv2 (facA K) 2 2 1 2 := by
  have hsh : shift1Poly K (facA K) = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 := by
    simp only [facA, shift1Poly, map_add, map_sub, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]
    ring
  have h2X1 (w : Fin 2 →₀ ℕ) :
      ((2 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1).coeff w = if e01 = w then 2 else 0 := by
    have h2 : (2 : MvPolynomial (Fin 2) K) = MvPolynomial.C (2 : K) :=
      (map_ofNat (MvPolynomial.C (R := K)) 2).symm
    rw [h2, MvPolynomial.coeff_C_mul, coeff_X1_eq]
    split_ifs <;> simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facA
    rw [mv_coeff_add, MvPolynomial.coeff_sub, coeff_X0_eq, h2X1, coeff_X1_sq_eq,
      ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10, e01] at this),
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10] at this)]
    ring
  · intro w hw
    unfold facA at hw
    rw [mv_coeff_add, MvPolynomial.coeff_sub, coeff_X0_eq, h2X1, coeff_X1_sq_eq] at hw
    by_cases h1 : e10 = w
    · exact Or.inl h1.symm
    · by_cases h2 : e01 = w
      · right; subst h2; rw [peelKey2_lt_iff]; simp [e10, e01]
      · by_cases h3 : Finsupp.single 1 2 = w
        · right; subst h3; rw [peelKey2_lt_iff]; simp [e10]
        · simp [h1, h2, h3] at hw
  · intro w hw
    unfold facA at hw
    rw [mv_coeff_add, MvPolynomial.coeff_sub, coeff_X0_eq, h2X1, coeff_X1_sq_eq] at hw
    by_cases h1 : e10 = w
    · subst h1; simp [e10]
    · by_cases h2 : e01 = w
      · subst h2; simp [e01]
      · by_cases h3 : Finsupp.single 1 2 = w
        · subst h3; simp
        · simp [h1, h2, h3] at hw
  · intro u hu
    rw [hsh, mv_coeff_add, coeff_X0_eq, coeff_X1_sq_eq] at hu
    by_cases h1 : e10 = u
    · subst h1; simp [e10]
    · by_cases h3 : Finsupp.single 1 2 = u
      · subst h3; simp
      · simp [h1, h3] at hu

private theorem facB_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facB K) e01 ∧ PeelInv2 (facB K) 1 1 0 1 := by
  have hsh : shift1Poly K (facB K) = MvPolynomial.X 1 := by simp [facB, shift1Poly]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facB
    rw [MvPolynomial.coeff_sub, coeff_X1_eq, MvPolynomial.coeff_one, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 1; simp [e01] at this),
      sub_zero]
  · intro w hw
    unfold facB at hw
    rw [MvPolynomial.coeff_sub, coeff_X1_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e01 = w
    · exact Or.inl h1.symm
    · rw [ite_eq_right h1] at hw
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · right; subst h0; rw [peelKey2_lt_iff]; simp [e01]
      · rw [ite_eq_right h0, sub_self] at hw; exact absurd rfl hw
  · intro w hw
    unfold facB at hw
    rw [MvPolynomial.coeff_sub, coeff_X1_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e01 = w
    · subst h1; simp [e01]
    · by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · subst h0; simp
      · simp [h1, h0] at hw
  · intro u hu
    rw [hsh, coeff_X1_eq] at hu
    split_ifs at hu with h1
    · subst h1; simp [e01]
    · exact absurd rfl hu

private theorem facC_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facC K) e01 ∧ PeelInv2 (facC K) 1 1 2 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ _ => Nat.zero_le _⟩
  · unfold facC; rw [coeff_X1_eq, ite_eq_left rfl]
  · intro w hw; unfold facC at hw; rw [coeff_X1_eq] at hw
    split_ifs at hw with h1
    · exact Or.inl h1.symm
    · exact absurd rfl hw
  · intro w hw; unfold facC at hw; rw [coeff_X1_eq] at hw
    split_ifs at hw with h1
    · subst h1; simp [e01]
    · exact absurd rfl hw

/-- Exact closed-form `shift1` minimum `U`-order achieved by the 5-factor polynomial
at `(v_0, v_1) ∈ peelT 2 s B L`. -/
def valClosedD2 (s L v0 v1 : ℕ) : ℕ :=
  min (2 * v0 + v1)
    (min (v0 + v1 + s - L)
      (min ((3 * v0 + v1 + s - L) / 2)
        (2 * v0 + (v0 + 2 * v1 - L) / 2)))

/-- Subset of `peelT 2 s B L` whose 5-factor polynomial vanishes on `peelH 2 s A`. -/
def peelLeadSet2 (s A B L : ℕ) : Finset (Fin 2 → ℕ) :=
  (peelT 2 s B L).filter fun v => A + 1 ≤ valClosedD2 s L (v 0) (v 1)

private theorem greedy_val_eq_valClosedD2 (s L v0 v1 : ℕ)
    (hW : v0 + v1 ≤ s) (hV : L ≤ v0 + 2 * v1) :
    let sV := v0 + 2 * v1 - L
    let sW := s - (v0 + v1)
    let a := min v0 sW
    let p := min (v0 - a) sV
    let b := min v1 ((sV - p) / 2)
    v0 + a + p + b = valClosedD2 s L v0 v1 := by
  dsimp only [valClosedD2]
  by_cases ha : v0 ≤ s - (v0 + v1)
  · have ha' : min v0 (s - (v0 + v1)) = v0 := min_eq_left ha
    rw [ha', Nat.sub_self, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.add_zero]
    omega
  · have ha' : min v0 (s - (v0 + v1)) = s - (v0 + v1) := min_eq_right (by omega)
    rw [ha']
    by_cases hp : v0 - (s - (v0 + v1)) ≤ v0 + 2 * v1 - L
    · have hp' : min (v0 - (s - (v0 + v1))) (v0 + 2 * v1 - L) = v0 - (s - (v0 + v1)) :=
        min_eq_left hp
      rw [hp']
      omega
    · have hp' : min (v0 - (s - (v0 + v1))) (v0 + 2 * v1 - L) = v0 + 2 * v1 - L :=
        min_eq_right (by omega)
      rw [hp', Nat.sub_self, Nat.zero_div, Nat.min_eq_right (Nat.zero_le _), Nat.add_zero]
      omega

/-- **Unitriangular Rank Upper Bound for `d = 2` `peelSlice` (`peelSlice_d2_rank_add_lead_le`):**
For EVERY `s, A, B, L` and EVERY field `K` (including `ZMod 2` and `KoalaBear`),
`rank_K((P^{⊗ 2})_{peelH, peelT}) + |peelLeadSet2| ≤ |peelT|`. -/
theorem peelSlice_d2_rank_add_lead_le (K : Type*) [Field K] (s A B L : ℕ) :
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s B L)).rank + (peelLeadSet2 s A B L).card ≤
      (peelT 2 s B L).card := by
  classical
  let S : Finset (peelT 2 s B L) :=
    Finset.univ.filter fun v : peelT 2 s B L => A + 1 ≤ valClosedD2 s L (v.1 0) (v.1 1)
  have hScard : S.card = (peelLeadSet2 s A B L).card := by
    unfold peelLeadSet2
    refine Finset.card_bij (fun (v : peelT 2 s B L) _ => v.1)
      (fun v hv => Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ?_)
    have hv' := Finset.mem_filter.mp hv
    exact ⟨⟨v, hv'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2⟩, rfl⟩
  let polyOf (v : peelT 2 s B L) : MvPolynomial (Fin 2) K :=
    let v0 := v.1 0
    let v1 := v.1 1
    let sV := v0 + 2 * v1 - L
    let sW := s - (v0 + v1)
    let a := min v0 sW
    let p := min (v0 - a) sV
    let q := v0 - a - p
    let b := min v1 ((sV - p) / 2)
    let c := v1 - b
    facP K ^ p * facQ K ^ q * facA K ^ a * facB K ^ b * facC K ^ c
  have hpoly_spec (v : peelT 2 s B L) :
      IsMonicLead2 (polyOf v) (Finsupp.equivFunOnFinite.symm v.1) ∧
      (∀ w : Fin 2 →₀ ℕ, (polyOf v).coeff w ≠ 0 → (w : Fin 2 → ℕ) ∈ peelT 2 s B L) ∧
      (∀ u : Fin 2 →₀ ℕ, (shift1Poly K (polyOf v)).coeff u ≠ 0 →
        valClosedD2 s L (v.1 0) (v.1 1) ≤ 2 * u 0 + u 1) := by
    have hvT := mem_peelT.mp v.2
    have hW : v.1 0 + v.1 1 ≤ s := by simpa [vecW, Fin.sum_univ_two] using hvT.1
    have hU : 2 * v.1 0 + v.1 1 ≤ B := by simpa [vecU, Fin.sum_univ_two] using hvT.2.1
    have hV : L ≤ v.1 0 + 2 * v.1 1 := by simpa [vecV, Fin.sum_univ_two] using hvT.2.2
    let v0 := v.1 0
    let v1 := v.1 1
    let sV := v0 + 2 * v1 - L
    let sW := s - (v0 + v1)
    let a := min v0 sW
    let p := min (v0 - a) sV
    let q := v0 - a - p
    let b := min v1 ((sV - p) / 2)
    let c := v1 - b
    have hlead_raw : IsMonicLead2 (polyOf v) (p • e10 + q • e10 + a • e10 + b • e01 + c • e01) :=
      isMonicLead2_mul
        (isMonicLead2_mul
          (isMonicLead2_mul
            (isMonicLead2_mul (isMonicLead2_pow (facP_spec K).1 p)
              (isMonicLead2_pow (facQ_spec K).1 q))
            (isMonicLead2_pow (facA_spec K).1 a))
          (isMonicLead2_pow (facB_spec K).1 b))
        (isMonicLead2_pow (facC_spec K).1 c)
    have he_eq : p • e10 + q • e10 + a • e10 + b • e01 + c • e01 =
        Finsupp.equivFunOnFinite.symm v.1 := by
      ext i; fin_cases i
      · change (p • e10 + q • e10 + a • e10 + b • e01 + c • e01) 0 = v.1 0
        simp [e10, e01]
        dsimp only [v0, a, p, q, sW, sV]; omega
      · change (p • e10 + q • e10 + a • e10 + b • e01 + c • e01) 1 = v.1 1
        simp [e10, e01]
        dsimp only [v1, b, c]; omega
    rw [he_eq] at hlead_raw
    have hinv_raw :=
      peelInv2_mul
        (peelInv2_mul
          (peelInv2_mul
            (peelInv2_mul (peelInv2_pow (facP_spec K).2 p)
              (peelInv2_pow (facQ_spec K).2 q))
            (peelInv2_pow (facA_spec K).2 a))
          (peelInv2_pow (facB_spec K).2 b))
        (peelInv2_pow (facC_spec K).2 c)
    have hval := greedy_val_eq_valClosedD2 s L v0 v1 hW hV
    refine ⟨hlead_raw, fun w hw => ?_, fun u hu => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hinv_raw.1 w hw
      rw [mem_peelT]
      simp only [vecW, vecU, vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
        zero_add, one_mul]
      dsimp only [v0, v1, sV, sW, a, p, q, b, c] at h1 h2 h3 ⊢
      refine ⟨by omega, by omega, by omega⟩
    · have hu' := hinv_raw.2 u hu
      dsimp only [v0, v1, sV, sW, a, p, q, b, c] at hu' hval ⊢
      omega
  let vec (v : S) : peelT 2 s B L → K := fun w =>
    (polyOf v.1).coeff (Finsupp.equivFunOnFinite.symm w.1)
  have hker : ∀ v : S, (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s B L)).mulVec (vec v) = 0 := by
    intro v
    funext u
    rw [Pi.zero_apply, kroneckerPascal_mulVec_eq_shift1_coeff' _ _ _ (hpoly_spec v.1).2.1 u]
    by_contra hnz
    have hge := (hpoly_spec v.1).2.2 (Finsupp.equivFunOnFinite.symm u.1) hnz
    have hvalA : A + 1 ≤ valClosedD2 s L (v.1.1 0) (v.1.1 1) := (Finset.mem_filter.mp v.2).2
    have huH := (mem_peelH.mp u.2).2
    have hge' : valClosedD2 s L (v.1.1 0) (v.1.1 1) ≤ 2 * u.1 0 + u.1 1 := hge
    simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero] at huH
    omega
  have hdiag : ∀ v : S, vec v v.1 ≠ 0 := by
    intro v
    dsimp only [vec]
    rw [(hpoly_spec v.1).1.1]
    exact one_ne_zero
  have hsupp_tri : ∀ (v : S) (w : peelT 2 s B L), vec v w ≠ 0 →
      w = v.1 ∨ peelKey2 (Finsupp.equivFunOnFinite.symm w.1) <
        peelKey2 (Finsupp.equivFunOnFinite.symm v.1.1) := by
    intro v w hw
    rcases (hpoly_spec v.1).1.2 (Finsupp.equivFunOnFinite.symm w.1) hw with heq | hlt
    · left; apply Subtype.ext; funext i; exact congrFun (congrArg DFunLike.coe heq) i
    · exact Or.inr hlt
  have hmain := matrix_rank_le_card_sub_of_unitriangular_ker
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s B L)) S
    (fun w : peelT 2 s B L => peelKey2 (Finsupp.equivFunOnFinite.symm w.1))
    vec hker hdiag hsupp_tri
  rw [hScard, Fintype.card_coe] at hmain
  exact hmain

/-! #### Explicit `B -> B + 1` Bijection & Exact `d = 2` `peelSlice` Counting Identity -/

private def hq2 (s A q : ℕ) : ℕ :=
  if 2 * q ≤ A ∧ q ≤ s then min (s - q) (A - 2 * q) + 1 else 0

private def tq2 (s B L q : ℕ) : ℕ :=
  if 2 * q ≤ B ∧ q ≤ s then
    let bq := min (s - q) (B - 2 * q)
    let Lq := nextL 2 (s - q) (B - 2 * q) L
    if Lq ≤ bq then bq + 1 - Lq else 0
  else 0

private def tmid2 (s B L q : ℕ) : ℕ :=
  if 2 * q ≤ B ∧ q ≤ s then
    let bq1 := min (s - q) (B + 1 - 2 * q)
    let Lq := nextL 2 (s - q) (B - 2 * q) L
    if Lq ≤ bq1 then bq1 + 1 - Lq else 0
  else 0

private def peelRHS2 (s A B L : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (s + 1), (tq2 s B L q - hq2 s A q)

private theorem sum_hq2_eq_card_peelH (s A : ℕ) :
    ∑ q ∈ Finset.range (s + 1), hq2 s A q = (peelH 2 s A).card := by
  let fib (q : ℕ) : Finset (Fin 2 → ℕ) := (peelH 2 s A).filter fun u => u 0 = q
  have hpart : (peelH 2 s A).card = ∑ q ∈ Finset.range (s + 1), (fib q).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
      constructor
      · intro hu
        have hW := (mem_peelH.mp hu).1
        simp only [vecW, Fin.sum_univ_two] at hW
        exact ⟨u 0, by omega, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    · intro q1 _ q2 _ hne
      change Disjoint (fib q1) (fib q2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqs : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  dsimp only [hq2]
  by_cases h2q : 2 * q ≤ A
  · rw [ite_eq_left ⟨h2q, hqs⟩]
    let g : ℕ → (Fin 2 → ℕ) := fun u1 => ![q, u1]
    have heq : fib q = (Finset.range (min (s - q) (A - 2 * q) + 1)).image g := by
      ext u
      simp only [fib, Finset.mem_filter, mem_peelH, Finset.mem_image, Finset.mem_range,
        vecW, vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, hu0⟩
        refine ⟨u 1, by omega, ?_⟩
        funext i; fin_cases i <;> simp [g, hu0]
      · rintro ⟨u1, hu1, rfl⟩
        refine ⟨⟨?_, ?_⟩, rfl⟩
        · simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
        · simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => by
      have := congrFun h 1; simpa [g] using this), Finset.card_range]
  · rw [ite_eq_right (fun h => h2q h.1)]
    symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hU := (mem_peelH.mp hu'.1).2
    simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero] at hU
    omega

private theorem sum_tq2_eq_card_peelT (s B L : ℕ) :
    ∑ q ∈ Finset.range (s + 1), tq2 s B L q = (peelT 2 s B L).card := by
  -- Double counting via coordinate `v 1` and its contiguous `v 0`-fiber `[a(v1), a(v1) + t(v1))`!
  let a_f (v1 : ℕ) : ℕ := L - 2 * v1
  let b_f (v1 : ℕ) : ℕ := if v1 ≤ s ∧ v1 ≤ B then min (s - v1) ((B - v1) / 2) + 1 else 0
  let t_f (v1 : ℕ) : ℕ := b_f v1 - a_f v1
  have htq_card (q : ℕ) (hqs : q ≤ s) :
      tq2 s B L q = ((Finset.range (s + 1)).filter fun v1 => q < t_f v1).card := by
    have hiff (v1 : ℕ) :
        (v1 ≤ s ∧ q < t_f v1) ↔
        (2 * q ≤ B ∧ q ≤ s ∧ nextL 2 (s - q) (B - 2 * q) L ≤ v1 ∧
          v1 ≤ min (s - q) (B - 2 * q)) := by
      dsimp only [t_f, b_f, a_f]
      rw [nextL_le_iff]
      by_cases hc : v1 ≤ s ∧ v1 ≤ B
      · rw [ite_eq_left hc]
        constructor
        · rintro ⟨_, hlt⟩
          have hle : L - 2 * v1 + q ≤ min (s - v1) ((B - v1) / 2) := by omega
          have h1 : L - 2 * v1 + q ≤ s - v1 := (le_min_iff.mp hle).1
          have h2 : 2 * (L - 2 * v1 + q) ≤ B - v1 := by
            have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (le_min_iff.mp hle).2
            omega
          refine ⟨by omega, hqs, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨h2q, _, ⟨hL1, hL2⟩, hv1⟩
          refine ⟨by omega, ?_⟩
          have h1 : L - 2 * v1 + q ≤ s - v1 := by omega
          have h2 : L - 2 * v1 + q ≤ (B - v1) / 2 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
          omega
      · rw [ite_eq_right hc]
        constructor
        · rintro ⟨_, hlt⟩; omega
        · rintro ⟨_, _, _, hv1⟩; exfalso; exact hc ⟨by omega, by omega⟩
    dsimp only [tq2]
    by_cases h2q : 2 * q ≤ B
    · rw [ite_eq_left ⟨h2q, hqs⟩]
      let bq := min (s - q) (B - 2 * q)
      let Lq := nextL 2 (s - q) (B - 2 * q) L
      by_cases hLq : Lq ≤ bq
      · rw [ite_eq_left hLq]
        have heq : ((Finset.range (s + 1)).filter fun v1 => q < t_f v1) =
            (Finset.range (bq + 1 - Lq)).image (fun x => Lq + x) := by
          ext v1
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.lt_succ_iff]
          rw [hiff v1]
          constructor
          · rintro ⟨_, _, h1, h2⟩; exact ⟨v1 - Lq, by dsimp only [bq, Lq] at *; omega, by omega⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨h2q, hqs, by dsimp only [Lq]; omega, by dsimp only [bq, Lq] at *; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
      · rw [ite_eq_right hLq]
        symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v1 hv1
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hv1
        have := (hiff v1).mp hv1
        dsimp only [bq, Lq] at hLq; omega
    · rw [ite_eq_right (fun h => h2q h.1)]
      symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v1 hv1
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hv1
      exact h2q ((hiff v1).mp hv1).1
  have hsum_swap :
      ∑ q ∈ Finset.range (s + 1), tq2 s B L q =
      ∑ v1 ∈ Finset.range (s + 1), t_f v1 := by
    calc
      ∑ q ∈ Finset.range (s + 1), tq2 s B L q
        = ∑ q ∈ Finset.range (s + 1), ((Finset.range (s + 1)).filter fun v1 => q < t_f v1).card :=
          Finset.sum_congr rfl fun q hq => htq_card q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
      _ = ∑ q ∈ Finset.range (s + 1), ∑ v1 ∈ Finset.range (s + 1), if q < t_f v1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.card_filter]
      _ = ∑ v1 ∈ Finset.range (s + 1), ∑ q ∈ Finset.range (s + 1), if q < t_f v1 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ v1 ∈ Finset.range (s + 1), t_f v1 := by
          refine Finset.sum_congr rfl fun v1 hv1 => ?_
          have hv1s : v1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
          have htf_le : t_f v1 ≤ s + 1 := by dsimp only [t_f, b_f, a_f]; split_ifs <;> omega
          rw [← Finset.card_filter]
          have heq : ((Finset.range (s + 1)).filter fun q => q < t_f v1) = Finset.range (t_f v1) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [heq, Finset.card_range]
  rw [hsum_swap]
  let fib (v1 : ℕ) : Finset (Fin 2 → ℕ) := (peelT 2 s B L).filter fun v => v 1 = v1
  have hpart : (peelT 2 s B L).card = ∑ v1 ∈ Finset.range (s + 1), (fib v1).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
      constructor
      · intro hv
        have hW := (mem_peelT.mp hv).1
        simp only [vecW, Fin.sum_univ_two] at hW
        exact ⟨v 1, by omega, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro v1 _ v2 _ hne
      change Disjoint (fib v1) (fib v2)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun v1 hv1 => ?_
  have hv1s : v1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
  have hfib_eq : fib v1 = (Finset.range (t_f v1)).image (fun q => ![a_f v1 + q, v1]) := by
    ext v
    simp only [fib, Finset.mem_filter, mem_peelT, Finset.mem_image, Finset.mem_range,
      vecW, vecU, vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero, zero_add, one_mul]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hv1'⟩
      have hbc : v1 ≤ s ∧ v1 ≤ B := ⟨hv1s, by omega⟩
      have hdiv : v 0 ≤ (B - v1) / 2 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      refine ⟨v 0 - a_f v1, ?_, ?_⟩
      · dsimp only [t_f, b_f, a_f]; rw [ite_eq_left hbc]; omega
      · funext i; fin_cases i
        · change a_f v1 + (v 0 - a_f v1) = v 0; dsimp only [a_f]; omega
        · change v1 = v 1; exact hv1'.symm
    · rintro ⟨q, hq, rfl⟩
      dsimp only [t_f, b_f, a_f] at hq
      split_ifs at hq with hbc
      · have hle : L - 2 * v1 + q ≤ min (s - v1) ((B - v1) / 2) := by omega
        have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (le_min_iff.mp hle).2
        have hs' := (le_min_iff.mp hle).1
        refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [a_f]; omega
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [a_f]; omega
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [a_f]; omega
      · omega
  rw [hfib_eq, Finset.card_image_of_injective _ (fun x y h => by
    have := congrFun h 0; simp at this; omega), Finset.card_range]

private theorem sum_hq2_sub_tq2_eq_peelDefect (s A gap L : ℕ) (hL : L ≠ 0) :
    ∑ q ∈ Finset.range (s + 1), (hq2 s A q - tq2 s (A + gap) L q) =
      peelDefect 2 s A gap L := by
  simp only [peelDefect, hL, ↓reduceIte]
  let R := min s (A / 2) + 1
  have hR_le : R ≤ s + 1 := by dsimp only [R]; omega
  rw [← Finset.sum_subset (Finset.range_mono hR_le)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hqR : q < R := Finset.mem_range.mp hq
    have hqs : q ≤ s := by dsimp only [R] at hqR; omega
    have h2q : 2 * q ≤ A := by
      have hd : q ≤ A / 2 := by dsimp only [R] at hqR; omega
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hd; omega
    have hB' : A - 2 * q + gap = A + gap - 2 * q := by omega
    unfold hq2 tq2
    rw [ite_eq_left ⟨h2q, hqs⟩, ite_eq_left ⟨by omega, hqs⟩, hB']
    by_cases hLq0 : nextL 2 (s - q) (A + gap - 2 * q) L = 0
    · rw [hLq0, ite_eq_left rfl, ite_eq_left (Nat.zero_le _), Nat.sub_zero]; omega
    · rw [ite_eq_right hLq0]
  · intro q hq1 hqR
    have hqs : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
    have hnot : ¬ (2 * q ≤ A) := by
      intro h2q
      have hd : q ≤ A / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      exact hqR (Finset.mem_range.mpr (by dsimp only [R]; omega))
    unfold hq2; rw [ite_eq_right (fun h => hnot h.1), Nat.zero_sub]

private theorem card_peelH_add_rhs_eq (s A gap L : ℕ) :
    (peelH 2 s A).card + peelRHS2 s A (A + gap) L =
      (peelT 2 s (A + gap) L).card + peelDefect 2 s A gap L := by
  have hpoint :
      ∑ q ∈ Finset.range (s + 1), hq2 s A q +
        ∑ q ∈ Finset.range (s + 1), (tq2 s (A + gap) L q - hq2 s A q) =
      ∑ q ∈ Finset.range (s + 1), tq2 s (A + gap) L q +
        ∑ q ∈ Finset.range (s + 1), (hq2 s A q - tq2 s (A + gap) L q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by omega
  rw [sum_hq2_eq_card_peelH, sum_tq2_eq_card_peelT] at hpoint
  by_cases hL : L = 0
  · subst hL
    have hpd0 : peelDefect 2 s A gap 0 = 0 := by simp [peelDefect]
    have hsub0 : ∑ q ∈ Finset.range (s + 1), (hq2 s A q - tq2 s (A + gap) 0 q) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [hq2, tq2, nextL, Nat.zero_sub, mul_zero, Nat.not_lt_zero, ↓reduceIte, max_self,
        Nat.zero_le, Nat.sub_zero]
      split_ifs <;> omega
    rw [hsub0] at hpoint
    rw [hpd0]
    exact hpoint
  · rw [sum_hq2_sub_tq2_eq_peelDefect s A gap L hL] at hpoint
    exact hpoint

/-! #### 4-Lemma Explicit Bijection for `B -> B + 1` (`peelLeadSet2` vs `peelRHS2`) -/

private def inQs1Lin (s A B L q : ℕ) : Prop :=
  q ≤ s ∧ 2 * q ≤ B ∧ B + 1 ≤ s + q ∧
  L + 3 * q ≤ s + B + 1 ∧ 2 * L + 8 * q ≤ 4 * B + 3 ∧
  (A < 2 * q ∨ (L + q + A ≤ s + B ∧ 2 * L + 2 * q + 3 * A ≤ 4 * B))

private def inQs2Lin (s A B L q : ℕ) : Prop :=
  q ≤ s ∧ 2 * q ≤ B ∧ L + q ≤ 2 * B + 2 ∧ (2 * B + 2 - L - q) % 3 = 0 ∧
  B < 2 * L + 2 * q ∧ L + B + q + 1 ≤ 3 * s ∧
  2 * L + 5 * q ≤ 3 * s + B + 1 ∧ 2 * L + 8 * q ≤ 4 * B + 4 ∧
  (A < 2 * q ∨ (A + 1 ≤ s + q ∧ 2 * L + 3 * A + 2 ≤ 3 * s + B + q ∧ 2 * L + 2 * q + 3 * A ≤ 4 * B + 1))

private def inVsetLin (s A B L v0 : ℕ) : Prop :=
  v0 ≤ s ∧ 2 * v0 ≤ B + 1 ∧ B + 1 ≤ s + v0 ∧ 3 * v0 + L ≤ 2 * B + 2 ∧
  v0 + A + 1 + L ≤ B + 1 + s ∧ 2 * A + 2 + L ≤ B + 1 + s + v0 ∧ 2 * A + 2 + L ≤ 2 * B + 2 + v0

private theorem d1_step_iff (s A B L q : ℕ) (hAB : A ≤ B) (hqs : q ≤ s) :
    let d0 := tq2 s B L q - hq2 s A q
    let dm := tmid2 s B L q - hq2 s A q
    d0 ≤ dm ∧ dm ≤ d0 + 1 ∧ (d0 < dm ↔ inQs1Lin s A B L q) := by
  unfold tq2 tmid2 hq2
  dsimp only
  set L0 := nextL 2 (s - q) (B - 2 * q) L
  have hnext (V : ℕ) : L0 ≤ V ↔ L ≤ (s - q) + V ∧ 2 * L ≤ (B - 2 * q) + 3 * V :=
    nextL_le_iff 2 (s - q) (B - 2 * q) L V
  by_cases h2q : 2 * q ≤ B
  · simp only [h2q, hqs, and_self, ↓reduceIte]
    by_cases hBs : B + 1 ≤ s + q
    · have hm0 : min (s - q) (B - 2 * q) = B - 2 * q := by omega
      have hm1 : min (s - q) (B + 1 - 2 * q) = B + 1 - 2 * q := by omega
      rw [hm0, hm1]
      have hL1 := hnext (B + 1 - 2 * q)
      have hL2 := hnext (B - A)
      by_cases h2qA : 2 * q ≤ A
      · simp only [h2qA, and_self, ↓reduceIte]
        have hmA : min (s - q) (A - 2 * q) = A - 2 * q := by omega
        rw [hmA]
        by_cases hL : L0 ≤ B - A
        · have hL0_le : L0 ≤ B - 2 * q := by omega
          have hL1_le : L0 ≤ B + 1 - 2 * q := by omega
          rw [ite_eq_left hL0_le, ite_eq_left hL1_le]
          have hlin := hL2.mp hL
          unfold inQs1Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
        · have hle_eq :
              (if L0 ≤ B + 1 - 2 * q then B + 1 - 2 * q + 1 - L0 else 0) - (A - 2 * q + 1) = 0 ∧
              (if L0 ≤ B - 2 * q then B - 2 * q + 1 - L0 else 0) - (A - 2 * q + 1) = 0 := by
            split_ifs <;> omega
          rw [hle_eq.1, hle_eq.2]
          unfold inQs1Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          rcases h with ⟨_, _, _, _, _, h5 | ⟨h5a, h5b⟩⟩
          · omega
          · exact hL (hL2.mpr ⟨by omega, by omega⟩)
      · simp only [h2qA, false_and, ↓reduceIte, Nat.sub_zero]
        by_cases hL : L0 ≤ B + 1 - 2 * q
        · have hstep :
              (if L0 ≤ B + 1 - 2 * q then B + 1 - 2 * q + 1 - L0 else 0) =
              (if L0 ≤ B - 2 * q then B - 2 * q + 1 - L0 else 0) + 1 := by
            rw [ite_eq_left hL]; split_ifs <;> omega
          rw [hstep]
          have hlin := hL1.mp hL
          unfold inQs1Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
        · have hL0n : ¬ (L0 ≤ B - 2 * q) := by omega
          rw [ite_eq_right hL, ite_eq_right hL0n]
          unfold inQs1Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          exact hL (hL1.mpr ⟨by omega, by omega⟩)
    · have hm0 : min (s - q) (B - 2 * q) = s - q := by omega
      have hm1 : min (s - q) (B + 1 - 2 * q) = s - q := by omega
      rw [hm0, hm1]
      unfold inQs1Lin
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.2.1 hBs⟩⟩
  · have h2qA : ¬ (2 * q ≤ A) := by omega
    simp only [h2q, h2qA, false_and, ↓reduceIte, Nat.sub_zero]
    unfold inQs1Lin
    refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.1 h2q⟩⟩

private theorem d2_step_iff (s A B L q : ℕ) (hAB : A ≤ B) (hL : 1 ≤ L) (hqs : q ≤ s) :
    let dm := tmid2 s B L q - hq2 s A q
    let d1 := tq2 s (B + 1) L q - hq2 s A q
    dm ≤ d1 ∧ d1 ≤ dm + 1 ∧ (dm < d1 ↔ inQs2Lin s A B L q) := by
  unfold tq2 tmid2 hq2
  dsimp only
  by_cases h2q : 2 * q ≤ B
  · have h2q1 : 2 * q ≤ B + 1 := by omega
    simp only [h2q, h2q1, hqs, and_self, ↓reduceIte]
    set L0 := nextL 2 (s - q) (B - 2 * q) L
    set L1 := nextL 2 (s - q) (B + 1 - 2 * q) L
    have hL0_iff (V : ℕ) : L0 ≤ V ↔ L ≤ (s - q) + V ∧ 2 * L ≤ (B - 2 * q) + 3 * V :=
      nextL_le_iff 2 (s - q) (B - 2 * q) L V
    have hL1_iff (V : ℕ) : L1 ≤ V ↔ L ≤ (s - q) + V ∧ 2 * L ≤ (B + 1 - 2 * q) + 3 * V :=
      nextL_le_iff 2 (s - q) (B + 1 - 2 * q) L V
    have hL1_le_L0 : L1 ≤ L0 := (hL1_iff L0).mpr (by
      have h := (hL0_iff L0).mp (le_refl L0); omega)
    have hL0_le_L1_succ : L0 ≤ L1 + 1 := (hL0_iff (L1 + 1)).mpr (by
      have h := (hL1_iff L1).mp (le_refl L1); omega)
    have hdrop_iff : L1 < L0 ↔
        (B < 2 * L + 2 * q ∧ L + B + q + 1 ≤ 3 * s ∧
         3 * L1 = 2 * L + 2 * q - B - 1) := by
      constructor
      · intro hlt
        have h1 := (hL1_iff L1).mp (le_refl L1)
        have h0 : ¬ (L0 ≤ L1) := by omega
        rw [hL0_iff] at h0
        have hmod : 2 * L = (B + 1 - 2 * q) + 3 * L1 := by omega
        have hB2L : B < 2 * L + 2 * q := by omega
        have h3L1 : 3 * L1 = 2 * L + 2 * q - B - 1 := by omega
        refine ⟨hB2L, by omega, h3L1⟩
      · rintro ⟨hB2L, h3s, h3L1⟩
        by_contra hge
        have hle : L0 ≤ L1 := by omega
        have h := (hL0_iff L1).mp hle
        omega
    have hL1_3eq (h : L + q ≤ 2 * B + 2 ∧ (2 * B + 2 - L - q) % 3 = 0 ∧
        B < 2 * L + 2 * q ∧ L + B + q + 1 ≤ 3 * s) :
        3 * L1 = 2 * L + 2 * q - B - 1 := by
      let u := (2 * L + 2 * q - B - 1) / 3
      have hu3 : 3 * u = 2 * L + 2 * q - B - 1 := by omega
      have hle : L1 ≤ u := (hL1_iff u).mpr ⟨by omega, by omega⟩
      have hge : u ≤ L1 := by
        have h1 := (hL1_iff L1).mp (le_refl L1); omega
      omega
    set bq := min (s - q) (B + 1 - 2 * q)
    have hbq_le1 : bq ≤ s - q := min_le_left _ _
    have hbq_le2 : bq ≤ B + 1 - 2 * q := min_le_right _ _
    have hbq_iff (x : ℕ) : x ≤ bq ↔ x ≤ s - q ∧ x ≤ B + 1 - 2 * q := le_min_iff
    by_cases h2qA : 2 * q ≤ A
    · simp only [h2qA, and_self, ↓reduceIte]
      set aq := min (s - q) (A - 2 * q)
      have haq_le_bq : aq ≤ bq := by dsimp only [aq, bq]; omega
      by_cases hlt : L1 < L0
      · obtain ⟨hB2L, h3s, h3L1⟩ := hdrop_iff.mp hlt
        have hL0eq : L0 = L1 + 1 := by omega
        rw [hL0eq]
        by_cases hact : L1 + aq + 1 ≤ bq
        · have hL1_le : L1 ≤ bq := by omega
          have hstep :
              (if L1 ≤ bq then bq + 1 - L1 else 0) - (aq + 1) =
              ((if L1 + 1 ≤ bq then bq + 1 - (L1 + 1) else 0) - (aq + 1)) + 1 := by
            rw [ite_eq_left hL1_le]; split_ifs <;> omega
          rw [hstep]
          have haq_lt : aq < bq := by omega
          have hAsq : A + 1 ≤ s + q := by dsimp only [aq, bq] at haq_lt; omega
          have haq_eq : aq = A - 2 * q := by dsimp only [aq]; omega
          have hL1_bq := (hbq_iff L1).mp hL1_le
          have hact_bq := (hbq_iff (L1 + (A - 2 * q) + 1)).mp (by omega)
          have hmod3 : (2 * B + 2 - L - q) % 3 = 0 := by omega
          unfold inQs2Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, hmod3, by omega, by omega, by omega, by omega,
            Or.inr ⟨hAsq, by omega, by omega⟩⟩
        · have h0 :
              (if L1 ≤ bq then bq + 1 - L1 else 0) - (aq + 1) = 0 ∧
              (if L1 + 1 ≤ bq then bq + 1 - (L1 + 1) else 0) - (aq + 1) = 0 := by
            split_ifs <;> omega
          rw [h0.1, h0.2]
          unfold inQs2Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          rcases h with ⟨_, _, _, _, _, _, _, _, h9 | ⟨h9a, h9b, h9c⟩⟩
          · omega
          · have haq_eq : aq = A - 2 * q := by dsimp only [aq]; omega
            exact hact (by rw [haq_eq, hbq_iff]; omega)
      · have hEq : L1 = L0 := by omega
        rw [hEq]
        unfold inQs2Lin
        refine ⟨le_refl _, by omega, ?_⟩
        constructor
        · intro h; omega
        · intro hin
          have h3 := hL1_3eq ⟨hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.1⟩
          exact absurd (hdrop_iff.mpr ⟨hin.2.2.2.2.1, hin.2.2.2.2.2.1, h3⟩) hlt
    · simp only [h2qA, false_and, ↓reduceIte, Nat.sub_zero]
      by_cases hlt : L1 < L0
      · obtain ⟨hB2L, h3s, h3L1⟩ := hdrop_iff.mp hlt
        have hL0eq : L0 = L1 + 1 := by omega
        rw [hL0eq]
        by_cases hL1_le : L1 ≤ bq
        · have hstep :
              (if L1 ≤ bq then bq + 1 - L1 else 0) =
              (if L1 + 1 ≤ bq then bq + 1 - (L1 + 1) else 0) + 1 := by
            rw [ite_eq_left hL1_le]; split_ifs <;> omega
          rw [hstep]
          have hL1_bq := (hbq_iff L1).mp hL1_le
          have hmod3 : (2 * B + 2 - L - q) % 3 = 0 := by omega
          unfold inQs2Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, hmod3, by omega, by omega, by omega, by omega,
            Or.inl (by omega)⟩
        · have hL0n : ¬ (L1 + 1 ≤ bq) := by omega
          rw [ite_eq_right hL1_le, ite_eq_right hL0n]
          unfold inQs2Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          rcases h with ⟨_, _, _, _, _, _, h7, h8, _⟩
          exact hL1_le ((hbq_iff L1).mpr ⟨by omega, by omega⟩)
      · have hEq : L1 = L0 := by omega
        rw [hEq]
        unfold inQs2Lin
        refine ⟨le_refl _, by omega, ?_⟩
        constructor
        · intro h; omega
        · intro hin
          have h3 := hL1_3eq ⟨hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.1⟩
          exact absurd (hdrop_iff.mpr ⟨hin.2.2.2.2.1, hin.2.2.2.2.2.1, h3⟩) hlt
  · have h2qA : ¬ (2 * q ≤ A) := by omega
    simp only [h2q, h2qA, false_and, ↓reduceIte, Nat.sub_zero]
    by_cases h2q1 : 2 * q ≤ B + 1
    · simp only [h2q1, hqs, and_self, ↓reduceIte]
      have hB1 : B + 1 - 2 * q = 0 := by omega
      have hLpos : 1 ≤ nextL 2 (s - q) 0 L := by
        by_contra h0
        have hle : nextL 2 (s - q) 0 L ≤ 0 := by omega
        have := (nextL_le_iff 2 (s - q) 0 L 0).mp hle
        omega
      rw [hB1, Nat.min_eq_right (Nat.zero_le _), ite_eq_right (by omega)]
      unfold inQs2Lin
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.1 h2q⟩⟩
    · simp only [h2q1, false_and, ↓reduceIte]
      unfold inQs2Lin
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.1 h2q⟩⟩

private theorem bij_im1_mem (s A B L q : ℕ) (hAB : A ≤ B) (hq : inQs1Lin s A B L q) :
    let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
    let sh := lo - (B + 1 - s)
    inVsetLin s A B L (q + sh) := by
  dsimp only [inQs1Lin, inVsetLin] at hq ⊢
  omega

private theorem bij_im2_mem (s A B L q : ℕ) (hq : inQs2Lin s A B L q) :
    inVsetLin s A B L ((2 * B + 2 - L - q) / 3) := by
  dsimp only [inQs2Lin, inVsetLin] at hq ⊢
  omega

private theorem bij_disjoint (s A B L q1 q2 : ℕ)
    (hq1 : inQs1Lin s A B L q1) (hq2 : inQs2Lin s A B L q2) :
    let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
    let sh := lo - (B + 1 - s)
    q1 + sh ≠ (2 * B + 2 - L - q2) / 3 := by
  dsimp only [inQs1Lin, inQs2Lin] at hq1 hq2 ⊢
  omega

private theorem bij_surj_q1 (s A B L v0 : ℕ) (hAB : A ≤ B) (hL : 1 ≤ L) (hv : inVsetLin s A B L v0)
    (hnot2 : ¬ (2 * B + 2 - L - 3 * v0 ≤ s ∧
      2 * (2 * B + 2 - L - 3 * v0) ≤ B ∧
      inQs2Lin s A B L (2 * B + 2 - L - 3 * v0))) :
    let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
    let sh := lo - (B + 1 - s)
    sh ≤ v0 ∧ inQs1Lin s A B L (v0 - sh) := by
  dsimp only [inVsetLin, inQs2Lin, inQs1Lin] at hv hnot2 ⊢
  set q2 := 2 * B + 2 - L - 3 * v0
  have hauto : L + q2 ≤ 2 * B + 2 ∧ (2 * B + 2 - L - q2) % 3 = 0 ∧
      B < 2 * L + 2 * q2 ∧ L + B + q2 + 1 ≤ 3 * s := by
    dsimp only [q2]; omega
  have hfail : ¬ (q2 ≤ s ∧ 2 * q2 ≤ B ∧ 2 * L + 5 * q2 ≤ 3 * s + B + 1 ∧
      2 * L + 8 * q2 ≤ 4 * B + 4 ∧
      (A < 2 * q2 ∨ (A + 1 ≤ s + q2 ∧ 2 * L + 3 * A + 2 ≤ 3 * s + B + q2 ∧
        2 * L + 2 * q2 + 3 * A ≤ 4 * B + 1))) := by
    intro h
    exact hnot2 ⟨h.1, h.2.1, h.1, h.2.1, hauto.1, hauto.2.1, hauto.2.2.1, hauto.2.2.2,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsh_cases :
      let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
      let sh := lo - (B + 1 - s)
      (sh = 0 ∧ 2 * A + 2 + L ≤ 2 * (B + 1) + (B + 1 - s) ∧ 2 * A + 2 + L ≤ B + 1 + s + (B + 1 - s)) ∨
      (sh + (B + 1 - s) = 2 * A + 2 + L - 2 * (B + 1) ∧ 2 * (B + 1) + (B + 1 - s) ≤ 2 * A + 2 + L ∧ B + 1 ≤ s) ∨
      (sh + (B + 1 - s) = 2 * A + 2 + L - (B + 1 + s) ∧ B + 1 + s + (B + 1 - s) ≤ 2 * A + 2 + L ∧ s ≤ B + 1) := by
    omega
  rcases hsh_cases with ⟨hsh, h1, h2⟩ | ⟨hsh, h1, h2⟩ | ⟨hsh, h1, h2⟩
  · dsimp only [q2] at hfail; omega
  · dsimp only [q2] at hfail; omega
  · dsimp only [q2] at hfail; omega

/-- Exact `d = 2` `peelSlice` leading-set cardinality identity:
`(peelLeadSet2 s A (A + gap) L).card = peelRHS2 s A (A + gap) L`. -/
private theorem peelLeadSet2_card_eq_rhs (s A gap L : ℕ) :
    (peelLeadSet2 s A (A + gap) L).card = peelRHS2 s A (A + gap) L := by
  classical
  by_cases hL : L = 0
  · subst hL
    have hlead : peelLeadSet2 s A (A + gap) 0 = (peelT 2 s (A + gap) 0) \ (peelH 2 s A) := by
      ext v
      simp only [peelLeadSet2, Finset.mem_filter, Finset.mem_sdiff, mem_peelT, mem_peelH,
        vecW, vecU, vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
        zero_add, one_mul]
      have hval0 : v 0 + v 1 ≤ s → valClosedD2 s 0 (v 0) (v 1) = 2 * v 0 + v 1 := by
        intro hw; unfold valClosedD2; simp only [Nat.sub_zero]
        have h1 : 2 * v 0 + v 1 ≤ v 0 + v 1 + s := by omega
        have h2 : 2 * v 0 + v 1 ≤ (3 * v 0 + v 1 + s) / 2 := by omega
        have h3 : 2 * v 0 + v 1 ≤ 2 * v 0 + (v 0 + 2 * v 1) / 2 := by omega
        rw [min_eq_left (le_min h1 (le_min h2 h3))]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; rw [hval0 h1] at h3; exact ⟨⟨h1, h2, Nat.zero_le _⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; rw [hval0 h1]; exact ⟨⟨h1, h2, Nat.zero_le _⟩, by omega⟩
    have hsub : peelH 2 s A ⊆ peelT 2 s (A + gap) 0 := fun u hu => by
      rw [mem_peelH] at hu; rw [mem_peelT]; exact ⟨hu.1, by omega, Nat.zero_le _⟩
    have hcard := card_peelH_add_rhs_eq s A gap 0
    have hpd0 : peelDefect 2 s A gap 0 = 0 := by simp [peelDefect]
    rw [hpd0, add_zero] at hcard
    rw [hlead, Finset.card_sdiff_of_subset hsub]
    omega
  · have hL1 : 1 ≤ L := by omega
    induction gap with
    | zero =>
      rw [add_zero]
      have h0_l : (peelLeadSet2 s A A L).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hU := (mem_peelT.mp hv'.1).2.1
        simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero] at hU
        have hval : valClosedD2 s L (v 0) (v 1) ≤ 2 * v 0 + v 1 := min_le_left _ _
        omega
      have h0_r : peelRHS2 s A A L = 0 := by
        unfold peelRHS2
        refine Finset.sum_eq_zero fun q _ => ?_
        unfold tq2 hq2
        dsimp only
        split_ifs <;> omega
      rw [h0_l, h0_r]
    | succ gap ih =>
      set B := A + gap
      have hAB : A ≤ B := Nat.le_add_right A gap
      have hBsucc : A + (gap + 1) = B + 1 := by omega
      rw [hBsucc]
      let Vlayer : Finset (Fin 2 → ℕ) :=
        (peelLeadSet2 s A (B + 1) L).filter fun v => 2 * v 0 + v 1 = B + 1
      have hlead_split :
          (peelLeadSet2 s A (B + 1) L).card = (peelLeadSet2 s A B L).card + Vlayer.card := by
        have hsub : peelLeadSet2 s A B L ⊆ peelLeadSet2 s A (B + 1) L := by
          intro v hv
          simp only [peelLeadSet2, Finset.mem_filter, mem_peelT] at hv ⊢
          exact ⟨⟨hv.1.1, by omega, hv.1.2.2⟩, hv.2⟩
        have hsdiff : peelLeadSet2 s A (B + 1) L \ peelLeadSet2 s A B L = Vlayer := by
          ext v
          simp only [Vlayer, peelLeadSet2, Finset.mem_sdiff, Finset.mem_filter, mem_peelT,
            vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero]
          omega
        rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub; omega
      let Vset : Finset ℕ := (Finset.range (s + 1)).filter fun v0 => inVsetLin s A B L v0
      have hVcard : Vlayer.card = Vset.card := by
        refine Finset.card_bij (fun v _ => v 0) ?_ ?_ ?_
        · intro v hv
          have hv' := Finset.mem_filter.mp hv
          have hpl := Finset.mem_filter.mp hv'.1
          have hT := mem_peelT.mp hpl.1
          have hW : v 0 + v 1 ≤ s := by simpa [vecW, Fin.sum_univ_two] using hT.1
          have hU : 2 * v 0 + v 1 = B + 1 := hv'.2
          have hV : L ≤ v 0 + 2 * v 1 := by simpa [vecV, Fin.sum_univ_two] using hT.2.2
          have hval : A + 1 ≤ valClosedD2 s L (v 0) (v 1) := hpl.2
          unfold valClosedD2 at hval
          have hv1 : A + 1 ≤ v 0 + v 1 + s - L := (le_min_iff.mp (le_min_iff.mp hval).2).1
          have hv2 : A + 1 ≤ (3 * v 0 + v 1 + s - L) / 2 :=
            (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hval).2).2).1
          have hv3 : A + 1 ≤ 2 * v 0 + (v 0 + 2 * v 1 - L) / 2 :=
            (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hval).2).2).2
          have hd2 := Nat.mul_div_le (3 * v 0 + v 1 + s - L) 2
          have hd3 := Nat.mul_div_le (v 0 + 2 * v 1 - L) 2
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          unfold inVsetLin
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · intro v1 hv1 v2 hv2 h0
          have hU1 := (Finset.mem_filter.mp hv1).2
          have hU2 := (Finset.mem_filter.mp hv2).2
          funext i; fin_cases i
          · exact h0
          · change v1 1 = v2 1; omega
        · intro v0 hv0
          obtain ⟨_, hv0_in⟩ := Finset.mem_filter.mp hv0
          unfold inVsetLin at hv0_in
          refine ⟨![v0, B + 1 - 2 * v0], ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨mem_peelT.mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · simp only [vecW, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
              Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            unfold valClosedD2
            exact le_min (by omega) (le_min (by omega) (le_min (by omega) (by omega)))
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      let qs1 : Finset ℕ := (Finset.range (s + 1)).filter fun q => inQs1Lin s A B L q
      let qs2 : Finset ℕ := (Finset.range (s + 1)).filter fun q => inQs2Lin s A B L q
      have hrhs_split : peelRHS2 s A (B + 1) L = peelRHS2 s A B L + qs1.card + qs2.card := by
        unfold peelRHS2
        dsimp only [qs1, qs2]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqs : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        obtain ⟨h1a, h1b, h1c⟩ := d1_step_iff s A B L q hAB hqs
        obtain ⟨h2a, h2b, h2c⟩ := d2_step_iff s A B L q hAB hL1 hqs
        by_cases c1 : inQs1Lin s A B L q <;> by_cases c2 : inQs2Lin s A B L q <;>
          simp only [c1, c2, ↓reduceIte]
        · have := h1c.mpr c1; have := h2c.mpr c2; omega
        · have := h1c.mpr c1; have := mt h2c.mp c2; omega
        · have := mt h1c.mp c1; have := h2c.mpr c2; omega
        · have := mt h1c.mp c1; have := mt h2c.mp c2; omega
      let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
      let sh := lo - (B + 1 - s)
      have hbij : (qs1.disjSum qs2).card = Vset.card := by
        refine Finset.card_bij
          (fun x _ => Sum.elim (fun q => q + sh) (fun q => (2 * B + 2 - L - q) / 3) x)
          ?_ ?_ ?_
        · intro x hx
          rcases x with q | q
          · have hq := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx)
            have hv := bij_im1_mem s A B L q hAB hq.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv.1), hv⟩
          · have hq := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx)
            have hv := bij_im2_mem s A B L q hq.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv.1), hv⟩
        · intro x1 hx1 x2 hx2 heq
          rcases x1 with q1 | q1 <;> rcases x2 with q2 | q2
          · simp only [Sum.elim_inl] at heq; congr 1; omega
          · exfalso
            have h1 := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx2)).2
            exact bij_disjoint s A B L q1 q2 h1 h2 heq
          · exfalso
            have h1 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx2)).2
            exact bij_disjoint s A B L q2 q1 h2 h1 heq.symm
          · simp only [Sum.elim_inr] at heq
            have h1 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx2)).2
            dsimp only [inQs2Lin] at h1 h2
            congr 1; omega
        · intro v0 hv0
          have hv := (Finset.mem_filter.mp hv0).2
          let q2 := 2 * B + 2 - L - 3 * v0
          by_cases h2 : q2 ≤ s ∧ 2 * q2 ≤ B ∧ inQs2Lin s A B L q2
          · refine ⟨Sum.inr q2, Finset.inr_mem_disjSum.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2.1), h2.2.2⟩), ?_⟩
            simp only [Sum.elim_inr]
            dsimp only [q2, inVsetLin] at hv ⊢; omega
          · obtain ⟨hsh_le, hq1⟩ := bij_surj_q1 s A B L v0 hAB hL1 hv h2
            refine ⟨Sum.inl (v0 - sh), Finset.inl_mem_disjSum.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq1.1), hq1⟩), ?_⟩
            simp only [Sum.elim_inl]; omega
      rw [Finset.card_disjSum] at hbij
      rw [hlead_split, ih, hVcard, ← hbij, hrhs_split]
      omega

/-- **Public Export for `ExactPeelRankD3` (`peelLeadSet2_card_add_peelH_eq`):**
For EVERY `s, A, gap, L : ℕ`:
`(peelH 2 s A).card + (peelLeadSet2 s A (A + gap) L).card = (peelT 2 s (A + gap) L).card + peelDefect 2 s A gap L`. -/
theorem peelLeadSet2_card_add_peelH_eq (s A gap L : ℕ) :
    (peelH 2 s A).card + (peelLeadSet2 s A (A + gap) L).card =
      (peelT 2 s (A + gap) L).card + peelDefect 2 s A gap L := by
  rw [peelLeadSet2_card_eq_rhs]
  exact card_peelH_add_rhs_eq s A gap L

/-- **Exact `d = 2` `peelSlice` Rank Upper Bound (`peelSlice_d2_rank_le`):**
Characteristic-free over EVERY field `K` (including `ZMod 2` and `KoalaBear`). -/
theorem peelSlice_d2_rank_le (K : Type*) [Field K] (s A gap L : ℕ) :
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s (A + gap) L)).rank ≤
      (peelH 2 s A).card - peelDefect 2 s A gap L := by
  have h1 := peelSlice_d2_rank_add_lead_le K s A (A + gap) L
  have h2 := peelLeadSet2_card_eq_rhs s A gap L
  have h3 := card_peelH_add_rhs_eq s A gap L
  omega

/-- **Exact `d = 2` `peelSlice` Rank Equality (`peelSlice_d2_rank_eq`):**
For EVERY `s, A, gap, L : ℕ` and EVERY field `K` of EVERY characteristic:
`rank_K((P^{⊗ 2})_{peelH, peelT}) = |peelH| - peelDefect 2 s A gap L`. -/
theorem peelSlice_d2_rank_eq (K : Type*) [Field K] (s A gap L : ℕ) :
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s (A + gap) L)).rank =
      (peelH 2 s A).card - peelDefect 2 s A gap L :=
  le_antisymm (peelSlice_d2_rank_le K s A gap L) (peelSlice_rank_ge 2 K s A gap L)

/-! ### 3. Exact Order-`D = 2` Region-III & Global Contact Rank Equality -/

/-- Additive monomial order `(e_0, -e_1, e_2)` on `Fin 3 →₀ ℕ` (via `Prod.Lex`). -/
def domKey2 (e : Fin 3 →₀ ℕ) : ℕ ×ₗ ℤ ×ₗ ℕ :=
  toLex (e 0, toLex (-(e 1 : ℤ), e 2))

private theorem domKey2_lt_iff (a b : Fin 3 →₀ ℕ) :
    domKey2 a < domKey2 b ↔
      a 0 < b 0 ∨ (a 0 = b 0 ∧ b 1 < a 1) ∨ (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 < b 2) := by
  simp only [domKey2, Prod.Lex.lt_iff, ofLex_toLex, neg_lt_neg_iff, neg_inj, Nat.cast_lt,
    Nat.cast_inj]
  tauto

private theorem domKey2_add_lt_add_left (a b c : Fin 3 →₀ ℕ) (h : domKey2 a < domKey2 b) :
    domKey2 (c + a) < domKey2 (c + b) := by
  rw [domKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]; omega

private theorem domKey2_add_lt_add_right (a b c : Fin 3 →₀ ℕ) (h : domKey2 a < domKey2 b) :
    domKey2 (a + c) < domKey2 (b + c) := by
  rw [domKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]; omega

/-- The 6 explicit primal `Z`-polynomial factors for `D = 2` Region III (all with lead coeff `+1`
under `domKey2`). -/
def d2FacL0 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 0
def d2FacL1 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 0 - MvPolynomial.X 1
def d2FacL2 (K : Type*) [CommRing K] : ScalarPoly 2 K :=
  MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2
def d2FacY1 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 1
def d2FacY2 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 2
def d2FacQ2 (K : Type*) [CommRing K] : ScalarPoly 2 K :=
  MvPolynomial.X 0 * (MvPolynomial.X 2 - MvPolynomial.X 1) + MvPolynomial.X 1 ^ 2

private def IsMonicDom2 {K : Type*} [CommRing K] (P : ScalarPoly 2 K) (e : Fin 3 →₀ ℕ) : Prop :=
  P.coeff e = 1 ∧ ∀ w : Fin 3 →₀ ℕ, P.coeff w ≠ 0 → w = e ∨ domKey2 w < domKey2 e

private theorem isMonicDom2_one (K : Type*) [CommRing K] :
    IsMonicDom2 (1 : ScalarPoly 2 K) 0 := by
  refine ⟨by simp, fun w hw => ?_⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · exact Or.inl h.symm
  · exact absurd rfl hw

private theorem isMonicDom2_mul {K : Type*} [CommRing K]
    {P Q : ScalarPoly 2 K} {e1 e2 : Fin 3 →₀ ℕ}
    (hP : IsMonicDom2 P e1) (hQ : IsMonicDom2 Q e2) :
    IsMonicDom2 (P * Q) (e1 + e2) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e1, e2)]
    · rw [hP.1, hQ.1, mul_one]
    · intro x hx hne
      have hsum : x.1 + x.2 = e1 + e2 := Finset.mem_antidiagonal.mp hx
      by_cases h1 : P.coeff x.1 = 0
      · rw [h1, zero_mul]
      · by_cases h2 : Q.coeff x.2 = 0
        · rw [h2, mul_zero]
        · exfalso
          rcases hP.2 x.1 h1 with hx1 | hx1
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · exact hne (Prod.ext hx1 hx2)
            · have hlt := domKey2_add_lt_add_left x.2 e2 e1 hx2
              have h1' : e1 + x.2 = e1 + e2 := calc
                e1 + x.2 = x.1 + x.2 := by rw [hx1]
                _ = e1 + e2 := hsum
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · have hlt := domKey2_add_lt_add_right x.1 e1 e2 hx1
              have h1' : x.1 + e2 = e1 + e2 := calc
                x.1 + e2 = x.1 + x.2 := by rw [hx2]
                _ = e1 + e2 := hsum
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
            · have hlt1 := domKey2_add_lt_add_right x.1 e1 x.2 hx1
              have hlt2 := domKey2_add_lt_add_left x.2 e2 e1 hx2
              have hlt := hlt1.trans hlt2
              rw [hsum] at hlt
              exact lt_irrefl _ hlt
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (e1, e2).1 + (e1, e2).2 = e1 + e2)) h
  · intro w hw
    rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    rcases hP.2 x.1 (left_ne_zero_of_mul hxne) with hx1 | hx1
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inl (by rw [← hsum, hx1, hx2])
      · exact Or.inr (by rw [← hsum, hx1]; exact domKey2_add_lt_add_left x.2 e2 e1 hx2)
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inr (by rw [← hsum, hx2]; exact domKey2_add_lt_add_right x.1 e1 e2 hx1)
      · exact Or.inr (by
          rw [← hsum]
          exact (domKey2_add_lt_add_right x.1 e1 x.2 hx1).trans
            (domKey2_add_lt_add_left x.2 e2 e1 hx2))

private theorem isMonicDom2_pow {K : Type*} [CommRing K]
    {P : ScalarPoly 2 K} {e : Fin 3 →₀ ℕ} (hP : IsMonicDom2 P e) (n : ℕ) :
    IsMonicDom2 (P ^ n) (n • e) := by
  induction n with
  | zero => simpa using isMonicDom2_one K
  | succ n ih =>
    rw [pow_succ, add_smul, one_smul]
    exact isMonicDom2_mul ih hP

/-- Multiplicative invariant for primal `D = 2` polynomials:
homogeneous of grade `g`, `jetIdx ∈ [jmin, jmax]`, and `phiPlain 2 K P` has every monomial
with `tord = 3*w_0 + jetIdx w ≥ tmin`. -/
private def D2Inv {K : Type*} [CommRing K] (P : ScalarPoly 2 K) (g jmin jmax tmin : ℕ) : Prop :=
  (∀ w : Fin 3 →₀ ℕ, P.coeff w ≠ 0 →
    grade w = g ∧ jmin ≤ jetIdx w ∧ jetIdx w ≤ jmax) ∧
  (∀ w : Fin 3 →₀ ℕ, (phiPlain 2 K P).coeff w ≠ 0 → tmin ≤ 3 * w 0 + jetIdx w)

private theorem d2Inv_one (K : Type*) [CommRing K] :
    D2Inv (1 : ScalarPoly 2 K) 0 0 0 0 := by
  refine ⟨fun w hw => ?_, fun _ _ => Nat.zero_le _⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · subst h; simp [grade_zero, jetIdx_zero]
  · exact absurd rfl hw

private theorem d2Inv_mul {K : Type*} [CommRing K] {P Q : ScalarPoly 2 K}
    {g1 j1 J1 t1 g2 j2 J2 t2 : ℕ}
    (hP : D2Inv P g1 j1 J1 t1) (hQ : D2Inv Q g2 j2 J2 t2) :
    D2Inv (P * Q) (g1 + g2) (j1 + j2) (J1 + J2) (t1 + t2) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ : ∃ x ∈ Finset.antidiagonal w, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.1 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.1 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum, grade_add, jetIdx_add]; omega
  · rw [map_mul, MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ :
        ∃ x ∈ Finset.antidiagonal w,
          (phiPlain 2 K P).coeff x.1 * (phiPlain 2 K Q).coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.2 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.2 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum, jetIdx_add, Finsupp.add_apply]; omega

private theorem d2Inv_pow {K : Type*} [CommRing K] {P : ScalarPoly 2 K}
    {g j J t : ℕ} (hP : D2Inv P g j J t) (n : ℕ) :
    D2Inv (P ^ n) (n * g) (n * j) (n * J) (n * t) := by
  induction n with
  | zero => simpa using d2Inv_one K
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact d2Inv_mul ih hP

private def d2e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1
private def d2e1 : Fin 3 →₀ ℕ := Finsupp.single 1 1
private def d2e2 : Fin 3 →₀ ℕ := Finsupp.single 2 1

private theorem phiPlain2_X0 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_zero, Fin.sum_univ_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  ring

private theorem phiPlain2_X1 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  change phiPlain 2 K (MvPolynomial.X (0 : Fin 2).succ) = MvPolynomial.X (0 : Fin 2).succ
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem phiPlain2_X2 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  change phiPlain 2 K (MvPolynomial.X (1 : Fin 2).succ) = MvPolynomial.X (1 : Fin 2).succ
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem coeff_X3_eq {K : Type*} [CommRing K] (i : Fin 3) (w : Fin 3 →₀ ℕ) :
    (MvPolynomial.X i : ScalarPoly 2 K).coeff w = if Finsupp.single i 1 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]

private theorem grade_single3 (i : Fin 3) : grade (Finsupp.single i 1) = 1 := by
  fin_cases i <;> simp [grade]

private theorem jetIdx_single3 (i : Fin 3) : jetIdx (Finsupp.single i 1) = i.val := by
  fin_cases i <;> simp [jetIdx, Fin.sum_univ_three]

private theorem d2FacL0_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL0 K) d2e0 ∧ D2Inv (d2FacL0 K) 1 0 0 1 := by
  refine ⟨⟨by simp [d2FacL0, d2e0], fun w hw => ?_⟩, ?_, ?_⟩
  · unfold d2FacL0 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · intro w hw; unfold d2FacL0 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · intro w hw
    unfold d2FacL0 at hw
    rw [phiPlain2_X0, mv_coeff_add, mv_coeff_add,
      coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [jetIdx_single3]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · subst h2; simp [jetIdx_single3]
        · simp [h0, h1, h2] at hw

private theorem d2FacL1_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL1 K) d2e0 ∧ D2Inv (d2FacL1 K) 1 0 1 2 := by
  have hphi : phiPlain 2 K (d2FacL1 K) = MvPolynomial.X 0 + MvPolynomial.X 2 := by
    simp only [d2FacL1, map_sub, phiPlain2_X0, phiPlain2_X1]; ring
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacL1 d2e0
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp at this),
      sub_zero]
  · unfold d2FacL1 at hw
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · right; subst h1; rw [domKey2_lt_iff]; simp [d2e0]
      · simp [h0, h1] at hw
  · unfold d2FacL1 at hw
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [grade_single3, jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [grade_single3, jetIdx_single3]
      · simp [h0, h1] at hw
  · rw [hphi, mv_coeff_add, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [jetIdx_single3]
    · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
      · subst h2; simp [jetIdx_single3]
      · simp [h0, h2] at hw

private theorem d2FacL2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL2 K) d2e0 ∧ D2Inv (d2FacL2 K) 1 0 2 3 := by
  have hphi : phiPlain 2 K (d2FacL2 K) = MvPolynomial.X 0 := by
    simp only [d2FacL2, map_sub, phiPlain2_X0, phiPlain2_X1, phiPlain2_X2]; ring
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacL2 d2e0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq]
    have h01 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have h02 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    rw [ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02]
    ring
  · unfold d2FacL2 at hw
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · right; subst h1; rw [domKey2_lt_iff]; simp [d2e0]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · right; subst h2; rw [domKey2_lt_iff]; simp [d2e0]
        · simp [h0, h1, h2] at hw
  · unfold d2FacL2 at hw
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [grade_single3, jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [grade_single3, jetIdx_single3]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · subst h2; simp [grade_single3, jetIdx_single3]
        · simp [h0, h1, h2] at hw
  · rw [hphi, coeff_X3_eq] at hw
    split_ifs at hw with h0
    · subst h0; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacY1_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacY1 K) d2e1 ∧ D2Inv (d2FacY1 K) 1 1 1 1 := by
  refine ⟨⟨by simp [d2FacY1, d2e1], fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacY1 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · unfold d2FacY1 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · unfold d2FacY1 at hw; rw [phiPlain2_X1, coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacY2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacY2 K) d2e2 ∧ D2Inv (d2FacY2 K) 1 2 2 2 := by
  refine ⟨⟨by simp [d2FacY2, d2e2], fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacY2 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · unfold d2FacY2 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · unfold d2FacY2 at hw; rw [phiPlain2_X2, coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacQ2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacQ2 K) (d2e0 + d2e2) ∧ D2Inv (d2FacQ2 K) 2 1 2 4 := by
  have hQ : d2FacQ2 K =
      MvPolynomial.monomial (d2e0 + d2e2) 1 -
      MvPolynomial.monomial (d2e0 + d2e1) 1 +
      MvPolynomial.monomial (d2e1 + d2e1) 1 := by
    unfold d2FacQ2
    rw [mul_sub, sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [d2e0, d2e1, d2e2, MvPolynomial.monomial_mul_monomial, one_mul]
  have hphi : phiPlain 2 K (d2FacQ2 K) =
      MvPolynomial.monomial (d2e0 + d2e2) 1 -
      MvPolynomial.monomial (d2e0 + d2e1) 1 +
      MvPolynomial.monomial (d2e2 + d2e2) 1 := by
    have h1 : phiPlain 2 K (d2FacQ2 K) =
        MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 2 * MvPolynomial.X 2 := by
      simp only [d2FacQ2, map_add, map_sub, map_mul, map_pow, phiPlain2_X0, phiPlain2_X1,
        phiPlain2_X2]; ring
    rw [h1, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [d2e0, d2e1, d2e2, MvPolynomial.monomial_mul_monomial, one_mul]
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 2; simp [d2e0, d2e1, d2e2] at this),
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [d2e0, d2e1, d2e2] at this)]
    ring
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · exact Or.inl h1.symm
    · by_cases h2 : d2e0 + d2e1 = w
      · right; subst h2; rw [domKey2_lt_iff]; simp [d2e0, d2e1, d2e2]
      · by_cases h3 : d2e1 + d2e1 = w
        · right; subst h3; rw [domKey2_lt_iff]; simp [d2e0, d2e1, d2e2]
        · simp [h1, h2, h3] at hw
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · subst h1; simp [d2e0, d2e2, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
    · by_cases h2 : d2e0 + d2e1 = w
      · subst h2; simp [d2e0, d2e1, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
      · by_cases h3 : d2e1 + d2e1 = w
        · subst h3; simp [d2e1, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
        · simp [h1, h2, h3] at hw
  · rw [hphi, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · subst h1; simp [d2e0, d2e2, jetIdx_add, jetIdx_single3]
    · by_cases h2 : d2e0 + d2e1 = w
      · subst h2; simp [d2e0, d2e1, jetIdx_add, jetIdx_single3]
      · by_cases h3 : d2e2 + d2e2 = w
        · subst h3; simp [d2e2, jetIdx_add, jetIdx_single3]
        · simp [h1, h2, h3] at hw

/-- Exact closed-form `phiPlain 2` minimum `tord` achieved by the 6-factor primal polynomial at
`e ∈ blockDomExp 2 J s k`. -/
def valD2 (J k : ℕ) (e : Fin 3 →₀ ℕ) : ℕ :=
  let ji := jetIdx e
  min (ji + 3 * e 0)
    (min ((J + ji + 4 * e 0) / 2)
      (min (J + e 0 + e 2) (ji + e 0 + k)))

/-- Leading-monomial set of the 6-factor unitriangular kernel for `phiBlockMat 1 m J s k K`. -/
def leadSetD2 (m J s k : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (blockDomExp 2 J s k).filter fun e => m + J - k ≤ valD2 J k e

/-- Complement of `leadSetD2` inside `blockDomExp 2 J s k`. -/
def nonLeadSetD2 (m J s k : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (blockDomExp 2 J s k).filter fun e => valD2 J k e < m + J - k

/-- Unitriangular rank upper bound for `D = 2` Region III (`phiBlockMat 1 m J s k K`):
`rank_K(phiBlockMat 1 m J s k K) ≤ (nonLeadSetD2 m J s k).card` over EVERY field `K`. -/
theorem regionIII_D2_rank_le_nonLead (m J s k : ℕ) (K : Type*) [Field K] (hk : k ≤ J) :
    (phiBlockMat 1 m J s k K).rank ≤ (nonLeadSetD2 m J s k).card := by
  classical
  let S : Finset (blockDomExp 2 J s k) :=
    Finset.univ.filter fun e : blockDomExp 2 J s k => m + J - k ≤ valD2 J k e.1
  have hcard_sum : S.card + (nonLeadSetD2 m J s k).card = (blockDomExp 2 J s k).card := by
    have hS_eq : S.card = (leadSetD2 m J s k).card := by
      unfold leadSetD2
      refine Finset.card_bij (fun (e : blockDomExp 2 J s k) _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ?_)
      have he' := Finset.mem_filter.mp he
      exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
    rw [hS_eq]
    unfold leadSetD2 nonLeadSetD2
    have h := Finset.card_filter_add_card_filter_not (s := blockDomExp 2 J s k)
      (p := fun e => m + J - k ≤ valD2 J k e)
    simpa only [not_le] using h
  -- For each `e ∈ blockDomExp 2 J s k`, pick optimal `a` for `Q2` and greedy `(n2, n1, n0)` for `L2, L1, L0`.
  let polyOf (e : blockDomExp 2 J s k) : ScalarPoly 2 K :=
    let e0 := e.1 0
    let e1 := e.1 1
    let e2 := e.1 2
    let ji := jetIdx e.1
    let dlo := ji - (J - k)
    let dhi := J - ji
    let Amax := min e0 (min e2 dlo)
    let a := if dhi ≤ 2 * e0 then min Amax ((2 * e0 - dhi) / 2) else 0
    let rem0 := e0 - a
    let rise := min (2 * rem0) dhi
    let n2 := rise / 2
    let n1 := rise % 2
    let n0 := rem0 - n2 - n1
    d2FacQ2 K ^ a * d2FacL2 K ^ n2 * d2FacL1 K ^ n1 * d2FacL0 K ^ n0 *
      d2FacY1 K ^ e1 * d2FacY2 K ^ (e2 - a)
  have hpoly_spec (e : blockDomExp 2 J s k) :
      IsMonicDom2 (polyOf e) e.1 ∧
      (∀ w : Fin 3 →₀ ℕ, (polyOf e).coeff w ≠ 0 → w ∈ blockDomExp 2 J s k) ∧
      (∀ w : Fin 3 →₀ ℕ, (phiPlain 2 K (polyOf e)).coeff w ≠ 0 →
        valD2 J k e.1 ≤ 3 * w 0 + jetIdx w) := by
    obtain ⟨hgs, hlo, hhi⟩ := mem_blockDomExp.mp e.2
    have hji_eq : jetIdx e.1 = e.1 1 + 2 * e.1 2 := by
      simp [jetIdx, Fin.sum_univ_three]
    have hgr_eq : grade e.1 = e.1 0 + e.1 1 + e.1 2 := by
      simp [grade, Fin.sum_univ_three]
    let e0 := e.1 0
    let e1 := e.1 1
    let e2 := e.1 2
    let ji := jetIdx e.1
    let dlo := ji - (J - k)
    let dhi := J - ji
    let Amax := min e0 (min e2 dlo)
    let a := if dhi ≤ 2 * e0 then min Amax ((2 * e0 - dhi) / 2) else 0
    let rem0 := e0 - a
    let rise := min (2 * rem0) dhi
    let n2 := rise / 2
    let n1 := rise % 2
    let n0 := rem0 - n2 - n1
    have ha_le : a ≤ e0 ∧ a ≤ e2 ∧ a ≤ dlo := by
      dsimp only [a, Amax]; split_ifs <;> omega
    have hrem : n2 + n1 + n0 = rem0 := by
      dsimp only [n0, n1, n2, rise]; omega
    have hlead_raw : IsMonicDom2 (polyOf e)
        (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) :=
      isMonicDom2_mul
        (isMonicDom2_mul
          (isMonicDom2_mul
            (isMonicDom2_mul
              (isMonicDom2_mul (isMonicDom2_pow (d2FacQ2_spec K).1 a)
                (isMonicDom2_pow (d2FacL2_spec K).1 n2))
              (isMonicDom2_pow (d2FacL1_spec K).1 n1))
            (isMonicDom2_pow (d2FacL0_spec K).1 n0))
          (isMonicDom2_pow (d2FacY1_spec K).1 e1))
        (isMonicDom2_pow (d2FacY2_spec K).1 (e2 - a))
    have he_eq :
        a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2 =
          e.1 := by
      ext i; fin_cases i
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 0 = e.1 0
        simp [d2e0, d2e1, d2e2]
        dsimp only [e0, rem0] at hrem ha_le ⊢; omega
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 1 = e.1 1
        simp [d2e0, d2e1, d2e2, e1]
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 2 = e.1 2
        simp [d2e0, d2e1, d2e2]
        dsimp only [e2] at ha_le ⊢; omega
    rw [he_eq] at hlead_raw
    have hinv_raw :=
      d2Inv_mul
        (d2Inv_mul
          (d2Inv_mul
            (d2Inv_mul
              (d2Inv_mul (d2Inv_pow (d2FacQ2_spec K).2 a)
                (d2Inv_pow (d2FacL2_spec K).2 n2))
              (d2Inv_pow (d2FacL1_spec K).2 n1))
            (d2Inv_pow (d2FacL0_spec K).2 n0))
          (d2Inv_pow (d2FacY1_spec K).2 e1))
        (d2Inv_pow (d2FacY2_spec K).2 (e2 - a))
    have hval_bound :
        valD2 J k e.1 ≤ a * 4 + n2 * 3 + n1 * 2 + n0 * 1 + e1 * 1 + (e2 - a) * 2 := by
      have hlin : a * 4 + n2 * 3 + n1 * 2 + n0 * 1 + e1 * 1 + (e2 - a) * 2 =
          ji + e0 + a + rise := by
        have : 2 * n2 + n1 = rise := by dsimp only [n2, n1]; omega
        dsimp only [e0, e1, e2, ji, rem0] at hji_eq ha_le hrem this ⊢; omega
      rw [hlin]
      have hmin_ge :
          min (ji + 3 * e0) (min ((J + ji + 4 * e0) / 2) (min (J + e0 + e2) (ji + e0 + k))) ≤
            ji + e0 + a + rise := by
        dsimp only [a, Amax, rem0, rise, dlo, dhi, ji, e0, e2] at hlo hhi ⊢
        by_cases hcase : J - jetIdx e.1 ≤ 2 * e.1 0
        · rw [ite_eq_left hcase]
          by_cases hmin : min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) ≤
              (2 * e.1 0 - (J - jetIdx e.1)) / 2
          · rw [min_eq_left hmin]
            have hrise : min (2 * (e.1 0 - min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k)))))
                (J - jetIdx e.1) = J - jetIdx e.1 := by omega
            rw [hrise]
            have h1 : min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = e.1 0 ∨
                min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = e.1 2 ∨
                min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = jetIdx e.1 - (J - k) := by omega
            rcases h1 with hm | hm | hm <;> rw [hm]
            · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by omega)))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by omega)))
          · have hmin_eq : min (min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))))
                ((2 * e.1 0 - (J - jetIdx e.1)) / 2) = (2 * e.1 0 - (J - jetIdx e.1)) / 2 :=
              min_eq_right (by omega)
            rw [hmin_eq]
            have hrise2 : min (2 * (e.1 0 - (2 * e.1 0 - (J - jetIdx e.1)) / 2))
                (J - jetIdx e.1) = J - jetIdx e.1 := by omega
            rw [hrise2]
            exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
        · rw [ite_eq_right hcase]
          exact (min_le_left _ _).trans (by omega)
      exact hmin_ge
    refine ⟨hlead_raw, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨hgw, hjl, hjh⟩ := hinv_raw.1 w hw
      rw [mem_blockDomExp]
      have h2n : 2 * n2 + n1 = rise := by dsimp only [n2, n1]; omega
      dsimp only [e0, e1, e2, ji, dlo, dhi, rem0, rise] at hgs hlo hhi hji_eq hgr_eq ha_le hrem h2n hgw hjl hjh ⊢
      refine ⟨by omega, by omega, by omega⟩
    · exact hval_bound.trans (hinv_raw.2 w hw)
  let vec (e : S) : blockDomExp 2 J s k → K := fun w => (polyOf e.1).coeff w.1
  have hker : ∀ e : S, (phiBlockMat 1 m J s k K).mulVec (vec e) = 0 := by
    intro e
    funext w
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hphi_eq :
        ∑ x : blockDomExp 2 J s k, phiBlockMat 1 m J s k K w x * vec e x =
        (phiPlain 2 K (polyOf e.1)).coeff w.1 := by
      conv_rhs => rw [(polyOf e.1).as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hsub : (polyOf e.1).support ⊆ blockDomExp 2 J s k :=
        fun x hx => (hpoly_spec e.1).2.1 x (MvPolynomial.mem_support_iff.mp hx)
      rw [Finset.sum_subset hsub (fun x _ hx => by
        simp [MvPolynomial.notMem_support_iff.mp hx])]
      rw [← Finset.sum_coe_sort (blockDomExp 2 J s k)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsm : MvPolynomial.monomial x.1 ((polyOf e.1).coeff x.1) =
          (polyOf e.1).coeff x.1 • MvPolynomial.monomial x.1 (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hphi_eq]
    by_contra hnz
    have hge := (hpoly_spec e.1).2.2 w.1 hnz
    have hval := (Finset.mem_filter.mp e.2).2
    obtain ⟨_, _, hm_lt⟩ := mem_blockTargExp.mp w.2
    omega
  have hdiag : ∀ e : S, vec e e.1 ≠ 0 := by
    intro e; dsimp only [vec]; rw [(hpoly_spec e.1).1.1]; exact one_ne_zero
  have hsupp_tri : ∀ (e : S) (w : blockDomExp 2 J s k), vec e w ≠ 0 →
      w = e.1 ∨ domKey2 w.1 < domKey2 e.1.1 := by
    intro e w hw
    rcases (hpoly_spec e.1).1.2 w.1 hw with heq | hlt
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr hlt
  have hmain := matrix_rank_le_card_sub_of_unitriangular_ker
    (phiBlockMat 1 m J s k K) S (fun w : blockDomExp 2 J s k => domKey2 w.1)
    vec hker hdiag hsupp_tri
  have hcardC : Fintype.card (blockDomExp (1 + 1) J s k) = (blockDomExp 2 J s k).card := by
    exact Fintype.card_coe (blockDomExp 2 J s k)
  rw [hcardC] at hmain
  omega

/-! #### Exact `J -> J + 1` Four-Interval Counting Theorem for `D = 2` Region III -/

private def ilenZ (a b : ℤ) : ℤ := max 0 (b - a + 1)

private theorem ediv2_bounds (x : ℤ) : 2 * Int.ediv x 2 ≤ x ∧ x ≤ 2 * Int.ediv x 2 + 1 := by
  have h1 : 2 * Int.ediv x 2 + Int.emod x 2 = x := Int.mul_ediv_add_emod x 2
  have h2 : 0 ≤ Int.emod x 2 := Int.emod_nonneg x (by decide)
  have h3 : Int.emod x 2 < 2 := Int.emod_lt_of_pos x (by decide)
  omega

private theorem ilenZ_zero_if (a b : ℤ) (h : b < a) : ilenZ a b = 0 := by
  dsimp only [ilenZ]; omega

private theorem card_filter_Icc_int (s : ℕ) (a b : ℤ) (ha : 0 ≤ a) (hb : b ≤ s) :
    (((Finset.range (s + 1)).filter fun x : ℕ => a ≤ (x : ℤ) ∧ (x : ℤ) ≤ b).card : ℤ) =
      ilenZ a b := by
  dsimp only [ilenZ]
  by_cases hle : a ≤ b
  · have hnat :
        ((Finset.range (s + 1)).filter fun x : ℕ => a ≤ (x : ℤ) ∧ (x : ℤ) ≤ b) =
        (Finset.range ((b - a + 1).toNat)).image (fun i => a.toNat + i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨_, h1, h2⟩
        exact ⟨x - a.toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hnat, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    omega
  · have hemp : ((Finset.range (s + 1)).filter fun x : ℕ => a ≤ (x : ℤ) ∧ (x : ℤ) ≤ b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx; simp only [Finset.mem_filter] at hx; omega
    rw [hemp, Finset.card_empty]; omega

private theorem d2_step_le_sub1 (s lo Tmax J : ℤ)
    (hloJ : lo ≤ J) (hJ : J < 2 * s)
    (hc2 : Tmax + s + 2 * lo ≤ 3 * J + 3) :
    ilenZ 0 (min (Int.ediv (2*s - J - 1) 2) (Int.ediv (Tmax + s - J - 2) 2)) =
    ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Int.ediv (Tmax + s - J + 1) 2)))
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) +
    ilenZ (Int.ediv (J + 2) 2) (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (Tmax + s - J - 2)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (Tmax + s - J + 1)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  by_cases hts : Tmax ≤ s + 1
  · have hA2 : min (Int.ediv (2*s - J - 1) 2) (Int.ediv (Tmax + s - J - 2) 2) =
        Int.ediv (Tmax + s - J - 2) 2 := by omega
    have hR2 : max (Int.ediv (2*Tmax - J) 2) (Int.ediv (Tmax + s - J + 1) 2) =
        Int.ediv (Tmax + s - J + 1) 2 := by omega
    rw [hA2, hR2]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) = 0 := by
        apply ilenZ_zero_if; omega
      rw [hRh, hRlo0, add_zero]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      have hRloH : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
          min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) := by omega
      rw [hRh, hRloH]
      by_cases hsr : 2 * s ≤ 4 * Tmax + 2 * lo - 3 * J - 4
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = s := by omega
        rw [this]; dsimp only [ilenZ]; omega
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
            Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
        rw [this]; dsimp only [ilenZ]; omega
  · have hA2 : min (Int.ediv (2*s - J - 1) 2) (Int.ediv (Tmax + s - J - 2) 2) =
        Int.ediv (2*s - J - 1) 2 := by omega
    have hR2 : max (Int.ediv (2*Tmax - J) 2) (Int.ediv (Tmax + s - J + 1) 2) =
        Int.ediv (2*Tmax - J) 2 := by omega
    rw [hA2, hR2]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) = 0 := by
        apply ilenZ_zero_if; omega
      rw [hRh, hRlo0, add_zero]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      have hRloH : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
          min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) := by omega
      rw [hRh, hRloH]
      by_cases hsr : 2 * s ≤ 4 * Tmax + 2 * lo - 3 * J - 4
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = s := by omega
        rw [this]; dsimp only [ilenZ]; omega
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
            Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
        rw [this]; dsimp only [ilenZ]; omega

private theorem d2_step_le_sub2 (s lo Tmax J : ℤ)
    (hloJ : lo ≤ J) (hJ : J < 2 * s) (hsJ : s ≤ J + 1) (hc2 : 3 * J + 3 < Tmax + s + 2 * lo) :
    ilenZ 0 (min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3)) =
    ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)))
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) +
    ilenZ (Int.ediv (J + 2) 2) (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) +
    ilenZ (max (Tmax + 1) (3*J + 4 - Tmax - 2*lo))
          (min s (Int.ediv (Tmax + 2*lo - 1) 2)) := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  have := ediv2_bounds (Tmax + 2*lo - 1)
  by_cases hA : 2 * (Tmax + s + lo - 2*J - 3) ≤ 2 * s - J - 1
  · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
        Tmax + s + lo - 2*J - 3 := by omega
    rw [hAm]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) = 0 := by
        apply ilenZ_zero_if; omega
      have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
      have hRm : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
          max 0 (Tmax + s + lo - 2*J - 1) := by omega
      rw [hRh, hRlo0, hRhiL, hRm, add_zero]
      by_cases h4 : 2 * s ≤ Tmax + 2 * lo - 1
      · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
        rw [hm4]; dsimp only [ilenZ]; omega
      · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = Int.ediv (Tmax + 2*lo - 1) 2 := by omega
        rw [hm4]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      rw [hRh]
      by_cases h5 : 2 * Tmax + 2 * lo ≤ 3 * J + 3
      · have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
        have hm5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
            Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
        rw [hRhiL, hm5]
        by_cases h4 : 2 * s ≤ Tmax + 2 * lo - 1
        · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
          rw [hm4]
          by_cases hRm : 2 * (Tmax + s + lo - 2*J - 1) ≤ 2 * Tmax - J
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                Int.ediv (2*Tmax - J) 2 := by omega
            rw [this]; dsimp only [ilenZ]; omega
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                max 0 (Tmax + s + lo - 2*J - 1) := by omega
            rw [this]; dsimp only [ilenZ]; omega
        · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = Int.ediv (Tmax + 2*lo - 1) 2 := by omega
          rw [hm4]
          by_cases hRm : 2 * (Tmax + s + lo - 2*J - 1) ≤ 2 * Tmax - J
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                Int.ediv (2*Tmax - J) 2 := by omega
            rw [this]; dsimp only [ilenZ]; omega
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                max 0 (Tmax + s + lo - 2*J - 1) := by omega
            rw [this]; dsimp only [ilenZ]; omega
      · have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
        have hm5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = min s Tmax := by omega
        rw [hRhiL, hm5]
        by_cases hst : s ≤ Tmax
        · have hRhi0 : ilenZ (Tmax + 1) (min s (Int.ediv (Tmax + 2*lo - 1) 2)) = 0 := by
            apply ilenZ_zero_if; omega
          have hst' : min s Tmax = s := by omega
          rw [hRhi0, hst', add_zero]
          by_cases hRm : 2 * (Tmax + s + lo - 2*J - 1) ≤ 2 * Tmax - J
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                Int.ediv (2*Tmax - J) 2 := by omega
            rw [this]; dsimp only [ilenZ]; omega
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                max 0 (Tmax + s + lo - 2*J - 1) := by omega
            rw [this]; dsimp only [ilenZ]; omega
        · have hst' : min s Tmax = Tmax := by omega
          have hRm0 : ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)))
              (s + J + 1 - Tmax - lo) = 0 := by apply ilenZ_zero_if; omega
          rw [hst', hRm0, zero_add]
          by_cases h4 : 2 * s ≤ Tmax + 2 * lo - 1
          · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
            rw [hm4]; dsimp only [ilenZ]; omega
          · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = Int.ediv (Tmax + 2*lo - 1) 2 := by omega
            rw [hm4]; dsimp only [ilenZ]; omega
  · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
        Int.ediv (2*s - J - 1) 2 := by omega
    have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
    have hm5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = min s Tmax := by omega
    have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
    have hRem0 : ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)))
        (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) = 0 := by apply ilenZ_zero_if; omega
    rw [hAm, hRhiL, hm5, hm4, hRem0, zero_add]
    by_cases hst : s ≤ Tmax
    · have hst' : min s Tmax = s := by omega
      rw [hst']; dsimp only [ilenZ]; omega
    · have hst' : min s Tmax = Tmax := by omega
      rw [hst']; dsimp only [ilenZ]; omega

private theorem d2_step_gt_case (s lo Tmax J : ℤ)
    (hlo : 1 ≤ lo) (hT : 0 ≤ Tmax) (hloJ : lo ≤ J) (hTJ : Tmax ≤ J)
    (hsJ : J + 1 < s) :
    ilenZ (s - J - 1) (min (Int.ediv (2*s - J - 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3))) =
    ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))))
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) +
    ilenZ (Int.ediv (J + 2) 2) (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) +
    ilenZ (max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)))
          (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (Tmax + 2*s - 2*J - 3)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (Tmax + 2*s - 2*J)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  have := ediv2_bounds (Tmax + 2*lo - 1)
  by_cases hc2 : Tmax + 2 * lo ≤ 2 * J + 2
  · have hA : min (Int.ediv (2*s - J - 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)) =
        Int.ediv (Tmax + 2*s - 2*J - 3) 2 := by omega
    have hR : max 0 (max (Int.ediv (2*Tmax - J) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))) =
        Int.ediv (Tmax + 2*s - 2*J) 2 := by omega
    have hRhi0 : ilenZ (max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)))
        (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) = 0 := by apply ilenZ_zero_if; omega
    rw [hA, hR, hRhi0, add_zero]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = 0 := by apply ilenZ_zero_if; omega
      rw [hRh, hRlo0, add_zero]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      have hRloH : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
          Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
      rw [hRh, hRloH]; dsimp only [ilenZ]; omega
  · have hA1 : max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3) =
        Tmax + s + lo - 2*J - 3 := by omega
    have hR : max 0 (max (Int.ediv (2*Tmax - J) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))) =
        Tmax + s + lo - 2*J - 1 := by omega
    have hRhiH : min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2) = J + 1 := by omega
    have hRhiL : max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)) =
        max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) := by omega
    rw [hA1, hR, hRhiH, hRhiL]
    by_cases hA2 : 2 * (Tmax + s + lo - 2*J - 3) ≤ 2 * s - J - 1
    · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
          Tmax + s + lo - 2*J - 3 := by omega
      rw [hAm]
      by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
      · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
        have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
            (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = 0 := by apply ilenZ_zero_if; omega
        have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
        rw [hRh, hRlo0, hRhiL2, add_zero]; dsimp only [ilenZ]; omega
      · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
        rw [hRh]
        by_cases h5 : 2 * Tmax + 2 * lo ≤ 3 * J + 3
        · have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
          have hm5 : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
              Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
          rw [hRhiL2, hm5]; dsimp only [ilenZ]; omega
        · have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
          have hm5 : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = Tmax := by omega
          rw [hRhiL2, hm5]; dsimp only [ilenZ]; omega
    · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
          Int.ediv (2*s - J - 1) 2 := by omega
      have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
      have hm5 : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = Tmax := by omega
      have hRem0 : ilenZ (Tmax + s + lo - 2*J - 1)
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) = 0 := by apply ilenZ_zero_if; omega
      rw [hAm, hRhiL2, hm5, hRem0, zero_add]; dsimp only [ilenZ]; omega

private theorem d2_step_ilen_all (s lo Tmax J : ℤ)
    (hlo : 1 ≤ lo) (hT : 0 ≤ Tmax) (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    let add_lo := max 0 (s - J - 1)
    let add_hi := min (Int.ediv (2*s - J - 1) 2)
      (max (Int.ediv (Tmax + s - J - 2) 2) (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)))
    let rem_lo := max 0 (max (Int.ediv (2*Tmax - J) 2) (max (Int.ediv (Tmax + s - J + 1) 2)
      (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))))
    let rem_hi := min s (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo))
    let rlo_lo := Int.ediv (J + 2) 2
    let rlo_hi := min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))
    let rhi_lo := max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo))
    let rhi_hi := min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2))
    ilenZ add_lo add_hi = ilenZ rem_lo rem_hi + ilenZ rlo_lo rlo_hi + ilenZ rhi_lo rhi_hi := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (Tmax + s - J - 2)
  have := ediv2_bounds (Tmax + 2*s - 2*J - 3)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (Tmax + s - J + 1)
  have := ediv2_bounds (Tmax + 2*s - 2*J)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  have := ediv2_bounds (Tmax + 2*lo - 1)
  dsimp only
  by_cases hsJ : s ≤ J + 1
  · have h1 : max 0 (s - J - 1) = 0 := by omega
    have h2 : max (Int.ediv (Tmax + s - J - 2) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)) =
        max (Int.ediv (Tmax + s - J - 2) 2) (Tmax + s + lo - 2*J - 3) := by omega
    have h3 : max (Int.ediv (Tmax + s - J + 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1)) =
        max (Int.ediv (Tmax + s - J + 1) 2) (Tmax + s + lo - 2*J - 1) := by omega
    have h4 : min s (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) =
        min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) := by omega
    rw [h1, h2, h3, h4]
    by_cases hc2 : Tmax + s + 2 * lo ≤ 3 * J + 3
    · have hA : max (Int.ediv (Tmax + s - J - 2) 2) (Tmax + s + lo - 2*J - 3) =
          Int.ediv (Tmax + s - J - 2) 2 := by omega
      have hR : max (Int.ediv (Tmax + s - J + 1) 2) (Tmax + s + lo - 2*J - 1) =
          Int.ediv (Tmax + s - J + 1) 2 := by omega
      have hRhi0 : ilenZ (max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)))
          (min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2))) = 0 := by apply ilenZ_zero_if; omega
      rw [hA, hR, hRhi0, add_zero]
      exact d2_step_le_sub1 s lo Tmax J hloJ hJ hc2
    · have hA : max (Int.ediv (Tmax + s - J - 2) 2) (Tmax + s + lo - 2*J - 3) =
          Tmax + s + lo - 2*J - 3 := by omega
      have hR : max (Int.ediv (Tmax + s - J + 1) 2) (Tmax + s + lo - 2*J - 1) =
          Tmax + s + lo - 2*J - 1 := by omega
      have hRhiL : max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)) =
          max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) := by omega
      have hRhiH : min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) =
          min s (Int.ediv (Tmax + 2*lo - 1) 2) := by omega
      rw [hA, hR, hRhiL, hRhiH]
      exact d2_step_le_sub2 s lo Tmax J hloJ hJ hsJ (by omega)
  · have h1 : max 0 (s - J - 1) = s - J - 1 := by omega
    have h2 : max (Int.ediv (Tmax + s - J - 2) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)) =
        max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3) := by omega
    have h3 : max (Int.ediv (Tmax + s - J + 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1)) =
        max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1) := by omega
    have h4 : min s (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) =
        min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) := by omega
    have h5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
        min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) := by omega
    have h6 : min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) =
        min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2) := by omega
    rw [h1, h2, h3, h4, h5, h6]
    exact d2_step_gt_case s lo Tmax J hlo hT hloJ hTJ (by omega)

private theorem valD2_mono_J (J lo : ℕ) (e : Fin 3 →₀ ℕ) :
    valD2 J (J - lo) e ≤ valD2 (J + 1) (J + 1 - lo) e := by
  unfold valD2
  refine le_min (min_le_left _ _) (le_min ?_ (le_min ?_ ?_))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by omega)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by omega)))

private theorem valD2_lt_iff (J k M : ℕ) (e : Fin 3 →₀ ℕ) :
    valD2 J k e < M ↔
      jetIdx e + 3 * e 0 < M ∨ (J + jetIdx e + 4 * e 0) / 2 < M ∨
      J + e 0 + e 2 < M ∨ jetIdx e + e 0 + k < M := by
  unfold valD2
  simp only [min_lt_iff]

private theorem valD2_ge_iff (J k M : ℕ) (e : Fin 3 →₀ ℕ) :
    M ≤ valD2 J k e ↔
      M ≤ jetIdx e + 3 * e 0 ∧ M ≤ (J + jetIdx e + 4 * e 0) / 2 ∧
      M ≤ J + e 0 + e 2 ∧ M ≤ jetIdx e + e 0 + k := by
  unfold valD2
  simp only [le_min_iff]

/-- Parametric `nonLeadSetD2` holding `(s, Tmax, lo)` fixed while varying `J` (so `k = J - lo`,
`m = Tmax + s - lo`). -/
private def HparamD2 (s Tmax lo J : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  nonLeadSetD2 (Tmax + s - lo) J s (J - lo)

private def pdParamD2 (s Tmax lo J : ℕ) : ℕ :=
  peelDefect0 2 (Tmax + s - lo) J s (J - lo)

private theorem HparamD2_add_card (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    ((HparamD2 s Tmax lo (J + 1) \ HparamD2 s Tmax lo J).card : ℤ) =
      ilenZ (max 0 ((s : ℤ) - J - 1))
        (min (Int.ediv (2*(s:ℤ) - J - 1) 2)
          (max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
            (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)))) := by
  have hs : 1 ≤ s := by omega
  have hM0 : Tmax + s - lo + J - (J - lo) = Tmax + s := by omega
  have hM1 : Tmax + s - lo + (J + 1) - (J + 1 - lo) = Tmax + s := by omega
  have hlo0 : J - (J - lo) = lo := by omega
  have hlo1 : (J + 1) - (J + 1 - lo) = lo := by omega
  let add_lo : ℤ := max 0 ((s : ℤ) - J - 1)
  let add_hi : ℤ := min (Int.ediv (2*(s:ℤ) - J - 1) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)))
  have hbij : (HparamD2 s Tmax lo (J + 1) \ HparamD2 s Tmax lo J).card =
      ((Finset.range (s + 1)).filter fun e0 : ℕ =>
        add_lo ≤ (e0 : ℤ) ∧ (e0 : ℤ) ≤ add_hi).card := by
    have hdiv1 := ediv2_bounds (2*(s:ℤ) - J - 1)
    have hdiv2 := ediv2_bounds ((Tmax:ℤ) + s - J - 2)
    have hdiv3 := ediv2_bounds ((Tmax:ℤ) + 2*s - 2*J - 3)
    refine Finset.card_bij (fun e _ => e 0) ?_ ?_ ?_
    · intro e he
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he
      have hgr : e 0 + e 1 + e 2 = s := by
        have := he.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hJeq : jetIdx e = J + 1 := by
        by_contra hne
        have hleJ : jetIdx e ≤ J := by omega
        have hvm := valD2_mono_J J lo e
        exact he.2 ⟨⟨he.1.1.1, he.1.1.2.1, hleJ⟩, lt_of_le_of_lt hvm he.1.2⟩
      have hlt := (valD2_lt_iff (J + 1) (J + 1 - lo) (Tmax + s) e).mp he.1.2
      clear he
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp only [add_lo, add_hi]
      refine ⟨by omega, by omega, le_min (by omega) ?_⟩
      rcases hlt with h1 | h2 | h3 | h4
      · exact le_max_of_le_left (by omega)
      · exact le_max_of_le_left (by omega)
      · exact le_max_of_le_right (le_max_of_le_left (by omega))
      · exact le_max_of_le_right (le_max_of_le_right (by omega))
    · intro e1 he1 e2 he2 h0
      have hJ1 : jetIdx e1 = J + 1 ∧ grade e1 = s := by
        simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
          mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he1
        refine ⟨?_, he1.1.1.1⟩
        by_contra hne
        have hvm := valD2_mono_J J lo e1
        exact he1.2 ⟨⟨he1.1.1.1, he1.1.1.2.1, by omega⟩, lt_of_le_of_lt hvm he1.1.2⟩
      have hJ2 : jetIdx e2 = J + 1 ∧ grade e2 = s := by
        simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
          mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he2
        refine ⟨?_, he2.1.1.1⟩
        by_contra hne
        have hvm := valD2_mono_J J lo e2
        exact he2.2 ⟨⟨he2.1.1.1, he2.1.1.2.1, by omega⟩, lt_of_le_of_lt hvm he2.1.2⟩
      have hg1 : e1 0 + e1 1 + e1 2 = s := by
        have := hJ1.2; simp [grade, Fin.sum_univ_three] at this; omega
      have hg2 : e2 0 + e2 1 + e2 2 = s := by
        have := hJ2.2; simp [grade, Fin.sum_univ_three] at this; omega
      have hj1 : e1 1 + 2 * e1 2 = J + 1 := by
        have := hJ1.1; simp [jetIdx, Fin.sum_univ_three] at this; omega
      have hj2 : e2 1 + 2 * e2 2 = J + 1 := by
        have := hJ2.1; simp [jetIdx, Fin.sum_univ_three] at this; omega
      ext i; fin_cases i
      · exact h0
      · change e1 1 = e2 1; omega
      · change e1 2 = e2 2; omega
    · intro e0 he0
      simp only [Finset.mem_filter, Finset.mem_range] at he0
      dsimp only [add_lo, add_hi] at he0
      have he0_lo : (s : ℤ) - J - 1 ≤ e0 := (le_max_right _ _).trans he0.2.1
      have he0_cap : (e0 : ℤ) ≤ Int.ediv (2*(s:ℤ) - J - 1) 2 := he0.2.2.trans (min_le_left _ _)
      have he0_max : (e0 : ℤ) ≤ max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
          (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)) :=
        he0.2.2.trans (min_le_right _ _)
      let e2 := J + 1 + e0 - s
      let e1 := s - e0 - e2
      let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e0, e1, e2]
      have he0' : e 0 = e0 := rfl
      have he1' : e 1 = e1 := rfl
      have he2' : e 2 = e2 := rfl
      have hgr : grade e = s := by
        have : grade e = e 0 + e 1 + e 2 := by simp [grade, Fin.sum_univ_three]
        rw [this, he0', he1', he2']; dsimp only [e1, e2]; omega
      have hji : jetIdx e = J + 1 := by
        have : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        rw [this, he1', he2']; dsimp only [e1, e2]; omega
      refine ⟨e, ?_, he0'⟩
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1, hgr, hji]
      refine ⟨⟨⟨trivial, by omega, le_refl _⟩, ?_⟩, fun h => by omega⟩
      rw [valD2_lt_iff, hji, he0', he2']
      have hbr : (e0 : ℤ) ≤ Int.ediv ((Tmax:ℤ) + s - J - 2) 2 ∨
          (e0 : ℤ) ≤ Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2 ∨
          (e0 : ℤ) ≤ (Tmax:ℤ) + s + lo - 2*J - 3 := by omega
      rcases hbr with h1 | h2 | h3
      · right; left; omega
      · right; right; left; dsimp only [e2]; omega
      · right; right; right; omega
  rw [hbij]
  have := ediv2_bounds (2*(s:ℤ) - J - 1)
  exact card_filter_Icc_int s add_lo add_hi (by dsimp only [add_lo]; omega)
    (by dsimp only [add_hi]; omega)

private theorem remSet_elem_spec (s Tmax lo J x0 x1 x2 : ℕ)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J)
    (hgr : x0 + x1 + x2 = s) (hlo_e : lo ≤ x1 + 2 * x2) (hhi_e : x1 + 2 * x2 ≤ J)
    (hg1 : Tmax + s ≤ x1 + 2 * x2 + 3 * x0)
    (hg2 : Tmax + s ≤ (J + 1 + (x1 + 2 * x2) + 4 * x0) / 2)
    (hg3 : Tmax + s ≤ J + 1 + x0 + x2)
    (hg4 : Tmax + s ≤ x1 + 2 * x2 + x0 + (J + 1 - lo))
    (hlt : x1 + 2 * x2 + 3 * x0 < Tmax + s ∨
           (J + (x1 + 2 * x2) + 4 * x0) / 2 < Tmax + s ∨
           J + x0 + x2 < Tmax + s ∨
           x1 + 2 * x2 + x0 + (J - lo) < Tmax + s) :
    (x2 : ℤ) = max (2*(Tmax:ℤ) + s - J - 1 - 3*x0)
      (max ((Tmax:ℤ) + s - J - 1 - x0) ((Tmax:ℤ) + lo - J - 1)) ∧
    x0 ≤ s ∧
    2*(Tmax:ℤ) - J ≤ 2*x0 + 1 ∧
    (Tmax:ℤ) + s - J + 1 ≤ 2*x0 + 1 ∧
    (Tmax:ℤ) + 2*s - 2*J ≤ 2*x0 + 1 ∧
    (Tmax:ℤ) + s + lo - 2*J - 1 ≤ x0 ∧
    (x0 : ℤ) ≤ (Tmax:ℤ) + s - J - 1 ∧
    (x0 : ℤ) ≤ (s:ℤ) + J + 1 - Tmax - lo := by
  have hg2' : 2 * (Tmax + s) ≤ J + 1 + (x1 + 2 * x2) + 4 * x0 := by omega
  have hx2 : (x2 : ℤ) = max (2*(Tmax:ℤ) + s - J - 1 - 3*x0)
      (max ((Tmax:ℤ) + s - J - 1 - x0) ((Tmax:ℤ) + lo - J - 1)) := by
    rcases hlt with hl1 | hl2 | hl3 | hl4 <;> omega
  refine ⟨hx2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem HparamD2_rem_card (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    ((HparamD2 s Tmax lo J \ HparamD2 s Tmax lo (J + 1)).card : ℤ) =
      ilenZ
        (max 0 (max (Int.ediv (2*(Tmax:ℤ) - J) 2)
          (max (Int.ediv ((Tmax:ℤ) + s - J + 1) 2)
            (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2) ((Tmax:ℤ) + s + lo - 2*J - 1)))))
        (min (s : ℤ) (min ((Tmax:ℤ) + s - J - 1) ((s:ℤ) + J + 1 - Tmax - lo))) := by
  have hs : 1 ≤ s := by omega
  have hM0 : Tmax + s - lo + J - (J - lo) = Tmax + s := by omega
  have hM1 : Tmax + s - lo + (J + 1) - (J + 1 - lo) = Tmax + s := by omega
  have hlo0 : J - (J - lo) = lo := by omega
  have hlo1 : (J + 1) - (J + 1 - lo) = lo := by omega
  let rem_lo : ℤ := max 0 (max (Int.ediv (2*(Tmax:ℤ) - J) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J + 1) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2) ((Tmax:ℤ) + s + lo - 2*J - 1))))
  let rem_hi : ℤ := min (s : ℤ) (min ((Tmax:ℤ) + s - J - 1) ((s:ℤ) + J + 1 - Tmax - lo))
  have hbij : (HparamD2 s Tmax lo J \ HparamD2 s Tmax lo (J + 1)).card =
      ((Finset.range (s + 1)).filter fun e0 : ℕ =>
        rem_lo ≤ (e0 : ℤ) ∧ (e0 : ℤ) ≤ rem_hi).card := by
    have hdiv1 := ediv2_bounds (2*(Tmax:ℤ) - J)
    have hdiv2 := ediv2_bounds ((Tmax:ℤ) + s - J + 1)
    have hdiv3 := ediv2_bounds ((Tmax:ℤ) + 2*s - 2*J)
    refine Finset.card_bij (fun e _ => e 0) ?_ ?_ ?_
    · intro e he
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he
      have hgr : e 0 + e 1 + e 2 = s := by
        have := he.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hge : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e := by
        by_contra hlt
        exact he.2 ⟨⟨he.1.1.1, he.1.1.2.1, by omega⟩, by omega⟩
      obtain ⟨hg1, hg2, hg3, hg4⟩ := (valD2_ge_iff (J + 1) (J + 1 - lo) (Tmax + s) e).mp hge
      have hlt := (valD2_lt_iff J (J - lo) (Tmax + s) e).mp he.1.2
      have hlo_e := he.1.1.2.1
      have hhi_e := he.1.1.2.2
      rw [hji] at hlo_e hhi_e hg1 hg2 hg4 hlt
      obtain ⟨_, hs0, h1, h2, h3, h4, hb1, hb2⟩ :=
        remSet_elem_spec s Tmax lo J (e 0) (e 1) (e 2) hloJ hTJ
          hgr hlo_e hhi_e hg1 hg2 hg3 hg4 hlt
      have hrl1 : Int.ediv (2*(Tmax:ℤ) - J) 2 ≤ e 0 := by omega
      have hrl2 : Int.ediv ((Tmax:ℤ) + s - J + 1) 2 ≤ e 0 := by omega
      have hrl3 : Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2 ≤ e 0 := by omega
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp only [rem_lo, rem_hi]
      refine ⟨Nat.lt_succ_of_le hs0, ?_, ?_⟩
      · exact max_le (Int.natCast_nonneg _) (max_le hrl1 (max_le hrl2 (max_le hrl3 h4)))
      · exact le_min (Int.ofNat_le.mpr hs0) (le_min hb1 hb2)
    · intro e1 he1 e2 he2 h0
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he1 he2
      have hg1 : e1 0 + e1 1 + e1 2 = s := by
        have := he1.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hg2 : e2 0 + e2 1 + e2 2 = s := by
        have := he2.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hj1 : jetIdx e1 = e1 1 + 2 * e1 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hj2 : jetIdx e2 = e2 1 + 2 * e2 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hge1 : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e1 := by
        by_contra hlt; exact he1.2 ⟨⟨he1.1.1.1, he1.1.1.2.1, by omega⟩, by omega⟩
      have hge2 : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e2 := by
        by_contra hlt; exact he2.2 ⟨⟨he2.1.1.1, he2.1.1.2.1, by omega⟩, by omega⟩
      obtain ⟨ha1, hb1, hc1, hd1⟩ := (valD2_ge_iff (J + 1) (J + 1 - lo) (Tmax + s) e1).mp hge1
      obtain ⟨ha2, hb2, hc2, hd2⟩ := (valD2_ge_iff (J + 1) (J + 1 - lo) (Tmax + s) e2).mp hge2
      have hlt1 := (valD2_lt_iff J (J - lo) (Tmax + s) e1).mp he1.1.2
      have hlt2 := (valD2_lt_iff J (J - lo) (Tmax + s) e2).mp he2.1.2
      have hlo1' := he1.1.1.2.1; have hhi1' := he1.1.1.2.2
      have hlo2' := he2.1.1.2.1; have hhi2' := he2.1.1.2.2
      rw [hj1] at hlo1' hhi1' ha1 hb1 hd1 hlt1
      rw [hj2] at hlo2' hhi2' ha2 hb2 hd2 hlt2
      have hx2_1 := (remSet_elem_spec s Tmax lo J (e1 0) (e1 1) (e1 2) hloJ hTJ
        hg1 hlo1' hhi1' ha1 hb1 hc1 hd1 hlt1).1
      have hx2_2 := (remSet_elem_spec s Tmax lo J (e2 0) (e2 1) (e2 2) hloJ hTJ
        hg2 hlo2' hhi2' ha2 hb2 hc2 hd2 hlt2).1
      have he2_eq : e1 2 = e2 2 := by rw [h0] at hx2_1; omega
      ext i; fin_cases i
      · exact h0
      · change e1 1 = e2 1; omega
      · exact he2_eq
    · intro e0 he0
      simp only [Finset.mem_filter, Finset.mem_range] at he0
      dsimp only [rem_lo, rem_hi] at he0
      have hrl1 : Int.ediv (2*(Tmax:ℤ) - J) 2 ≤ e0 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans he0.2.1)
      have hrl2 : Int.ediv ((Tmax:ℤ) + s - J + 1) 2 ≤ e0 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans he0.2.1))
      have hrl3 : Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2 ≤ e0 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans he0.2.1)))
      have hrl4 : (Tmax:ℤ) + s + lo - 2*J - 1 ≤ e0 :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans he0.2.1)))
      have hrh1 : (e0 : ℤ) ≤ (Tmax:ℤ) + s - J - 1 :=
        he0.2.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hrh2 : (e0 : ℤ) ≤ (s:ℤ) + J + 1 - Tmax - lo :=
        he0.2.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      let aZ : ℤ := 2 * (Tmax : ℤ) + s - J - 1 - 3 * e0
      let bZ : ℤ := (Tmax : ℤ) + s - J - 1 - e0
      let cZ : ℤ := (Tmax : ℤ) + lo - J - 1
      let e2Z : ℤ := max aZ (max bZ cZ)
      have he2_nn : 0 ≤ e2Z := by dsimp only [e2Z, bZ]; omega
      let e2 := e2Z.toNat
      have he2_cast : (e2 : ℤ) = e2Z := Int.toNat_of_nonneg he2_nn
      have he02_le : e0 + e2 ≤ s := by dsimp only [e2Z, aZ, bZ, cZ] at he2_cast; omega
      let e1 := s - e0 - e2
      let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e0, e1, e2]
      have he0' : e 0 = e0 := rfl
      have he1' : e 1 = e1 := rfl
      have he2' : e 2 = e2 := rfl
      have hgr : grade e = s := by
        have : grade e = e 0 + e 1 + e 2 := by simp [grade, Fin.sum_univ_three]
        rw [this, he0', he1', he2']; dsimp only [e1]; omega
      have hji : jetIdx e = e1 + 2 * e2 := by
        have : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        rw [this, he1', he2']
      refine ⟨e, ?_, he0'⟩
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1, hgr, hji]
      have he2_eq : (e2 : ℤ) = aZ ∨ (e2 : ℤ) = bZ ∨ (e2 : ℤ) = cZ := by
        rw [he2_cast]; dsimp only [e2Z]; omega
      refine ⟨⟨⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [e1, e2Z, cZ] at he2_cast ⊢; omega
      · dsimp only [e1, e2Z, aZ, bZ, cZ] at he2_cast ⊢; omega
      · rw [valD2_lt_iff, hji, he0', he2']
        rcases he2_eq with hm | hm | hm
        · right; left; dsimp only [e1, aZ] at hm ⊢; omega
        · right; right; left; dsimp only [bZ] at hm; omega
        · right; right; right; dsimp only [e1, cZ] at hm ⊢; omega
      · intro h
        have hlt1 := h.2
        have hge1 : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e := by
          rw [valD2_ge_iff, hji, he0', he2']
          dsimp only [e1, e2Z, aZ, bZ, cZ] at he2_cast ⊢
          refine ⟨by omega, by omega, by omega, by omega⟩
        omega
  rw [hbij]
  exact card_filter_Icc_int s rem_lo rem_hi (by dsimp only [rem_lo]; omega)
    (by dsimp only [rem_hi]; omega)

private theorem pdParamD2_step (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) :
    (pdParamD2 s Tmax lo J : ℤ) - (pdParamD2 s Tmax lo (J + 1) : ℤ) =
      ilenZ (Int.ediv ((J : ℤ) + 2) 2)
        (min (s : ℤ) (min (Tmax : ℤ) (Int.ediv (4*(Tmax:ℤ) + 2*lo - 3*J - 4) 2))) +
      ilenZ (max ((Tmax:ℤ) + 1) (max (Int.ediv ((J:ℤ) + 2) 2) (3*(J:ℤ) + 4 - Tmax - 2*lo)))
        (min (s : ℤ) (min ((J:ℤ) + 1) (Int.ediv ((Tmax:ℤ) + 2*lo - 1) 2))) := by
  let rlo_lo : ℤ := Int.ediv ((J : ℤ) + 2) 2
  let rlo_hi : ℤ := min (s : ℤ) (min (Tmax : ℤ) (Int.ediv (4*(Tmax:ℤ) + 2*lo - 3*J - 4) 2))
  let rhi_lo : ℤ := max ((Tmax:ℤ) + 1) (max (Int.ediv ((J:ℤ) + 2) 2) (3*(J:ℤ) + 4 - Tmax - 2*lo))
  let rhi_hi : ℤ := min (s : ℤ) (min ((J:ℤ) + 1) (Int.ediv ((Tmax:ℤ) + 2*lo - 1) 2))
  let term (J' sr : ℕ) : ℕ :=
    if J' + 1 ≤ 2 * sr then
      peelDefect 1 sr (2 * sr - J' - 1) (J' + 1 - Tmax) (initL1 2 Tmax lo sr)
    else 0
  have hpd_eq (J' : ℕ) (hloJ' : lo ≤ J') (hTJ' : Tmax ≤ J') :
      pdParamD2 s Tmax lo J' = ∑ sr ∈ Finset.range (s + 1), term J' sr := by
    unfold pdParamD2 peelDefect0
    have hT_eq : Tmax + s - lo + J' - s - (J' - lo) = Tmax := by omega
    have hlo_eq : J' - (J' - lo) = lo := by omega
    rw [hT_eq, hlo_eq]
    by_cases hJ' : J' < 2 * s
    · rw [ite_eq_left hJ']
      let R := min s ((2 * s - J' - 1) / 2) + 1
      have hRle : R ≤ s + 1 := by dsimp only [R]; omega
      calc
        ∑ r ∈ Finset.range R,
            peelDefect 1 (s - r) (2 * (s - r) - J' - 1) (J' + 1 - Tmax) (initL1 2 Tmax lo (s - r))
          = ∑ r ∈ Finset.range R, term J' (s - r) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrR : r < R := Finset.mem_range.mp hr
            have h2r : 2 * r ≤ 2 * s - J' - 1 := by
              have hd : r ≤ (2 * s - J' - 1) / 2 := by dsimp only [R] at hrR; omega
              have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hd; omega
            dsimp only [term]; rw [ite_eq_left (by omega)]
        _ = ∑ r ∈ Finset.range (s + 1), term J' (s - r) := by
            refine Finset.sum_subset (Finset.range_mono hRle) fun r hr1 hr2 => ?_
            have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
            have hgt : ¬ (J' + 1 ≤ 2 * (s - r)) := by
              intro hle
              have hd : r ≤ (2 * s - J' - 1) / 2 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
              exact hr2 (Finset.mem_range.mpr (by dsimp only [R]; omega))
            dsimp only [term]; rw [ite_eq_right hgt]
        _ = ∑ sr ∈ Finset.range (s + 1), term J' sr := by
            refine Finset.sum_bij (fun r _ => s - r)
              (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
              (fun r1 hr1 r2 hr2 h => by
                have := Finset.mem_range.mp hr1; have := Finset.mem_range.mp hr2; omega)
              (fun sr hsr => ⟨s - sr, Finset.mem_range.mpr (by have := Finset.mem_range.mp hsr; omega),
                by have := Finset.mem_range.mp hsr; omega⟩)
              (fun _ _ => rfl)
    · rw [ite_eq_right hJ']
      symm; refine Finset.sum_eq_zero fun sr hsr => ?_
      have := Finset.mem_range.mp hsr
      dsimp only [term]; rw [ite_eq_right (by omega)]
  rw [hpd_eq J hloJ hTJ, hpd_eq (J + 1) (by omega) (by omega)]
  have hstep_sr (sr : ℕ) (hsr : sr ≤ s) :
      term (J + 1) sr ≤ term J sr ∧
      term J sr ≤ term (J + 1) sr + 1 ∧
      (term (J + 1) sr < term J sr ↔
        ((rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi) ∨
         (rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi))) := by
    have hdivJ := ediv2_bounds ((J:ℤ) + 2)
    have hdivL := ediv2_bounds (4*(Tmax:ℤ) + 2*lo - 3*J - 4)
    have hdivH := ediv2_bounds ((Tmax:ℤ) + 2*lo - 1)
    dsimp only [term, peelDefect, rlo_lo, rlo_hi, rhi_lo, rhi_hi]
    set L1 := initL1 2 Tmax lo sr
    have hL1_iff (V : ℕ) : L1 ≤ V ↔ lo ≤ sr + V ∧ Tmax + 2 * lo ≤ 2 * sr + 3 * V :=
      initL1_le_iff 2 Tmax lo sr V
    have hL1_ge : J + 2 - Tmax ≤ L1 ↔
        (sr + J + 2 ≤ Tmax + lo ∨ 2 * sr + 3 * J + 4 ≤ 4 * Tmax + 2 * lo) := by
      have hnot : J + 2 - Tmax ≤ L1 ↔ ¬ (L1 ≤ J + 1 - Tmax) := by omega
      rw [hnot, hL1_iff]; omega
    have hL1_hi : (1 ≤ L1 ∧ J + 2 ≤ sr + L1) ↔
        (2 * sr < Tmax + 2 * lo ∧ 3 * J + 4 ≤ Tmax + 2 * lo + sr) := by
      by_cases h1 : sr < J + 2
      · have hnot : J + 2 ≤ sr + L1 ↔ ¬ (L1 ≤ J + 1 - sr) := by omega
        have hnz : 1 ≤ L1 ↔ ¬ (L1 ≤ 0) := by omega
        rw [hnot, hnz, hL1_iff, hL1_iff]; omega
      · have hnz : 1 ≤ L1 ↔ ¬ (L1 ≤ 0) := by omega
        rw [hnz, hL1_iff]; omega
    by_cases hL0 : L1 = 0
    · have hno_lo : ¬ (J + 2 - Tmax ≤ L1) := by omega
      have hno_hi : ¬ (1 ≤ L1 ∧ J + 2 ≤ sr + L1) := by omega
      rw [hL1_ge] at hno_lo; rw [hL1_hi] at hno_hi
      simp only [hL0, ↓reduceIte]
      have h0_eq :
          (if J + 1 + 1 ≤ 2 * sr then 0 else 0) = 0 ∧
          (if J + 1 ≤ 2 * sr then 0 else 0) = 0 := by simp
      rw [h0_eq.1, h0_eq.2]
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
      exfalso
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    · have hL1_pos : 1 ≤ L1 := by omega
      simp only [hL0, ↓reduceIte]
      by_cases h2sr : J + 1 ≤ 2 * sr
      · rw [ite_eq_left h2sr]
        have hB1 : 2 * sr - J - 1 + (J + 1 - Tmax) = 2 * sr - Tmax := by omega
        rw [hB1]
        by_cases h2sr2 : J + 2 ≤ 2 * sr
        · rw [ite_eq_left h2sr2]
          have hB2 : 2 * sr - (J + 1) - 1 + (J + 1 + 1 - Tmax) = 2 * sr - Tmax := by omega
          rw [hB2]
          by_cases hsrJ : sr ≤ J + 1
          · have hm1 : min sr (2 * sr - J - 1) = 2 * sr - J - 1 := by omega
            have hm2 : min sr (2 * sr - (J + 1) - 1) = 2 * sr - J - 2 := by omega
            rw [hm1, hm2]
            by_cases hsrT : sr ≤ Tmax
            · have hminB : min sr (2 * sr - Tmax) = 2 * sr - Tmax := by omega
              rw [hminB]
              have hiff_lt :
                  (2 * sr - J - 2 + 1 - if L1 ≤ 2 * sr - Tmax then 2 * sr - Tmax + 1 - L1 else 0) <
                  (2 * sr - J - 1 + 1 - if L1 ≤ 2 * sr - Tmax then 2 * sr - Tmax + 1 - L1 else 0) ↔
                  J + 2 - Tmax ≤ L1 := by
                split_ifs <;> omega
              refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
              rw [hiff_lt, hL1_ge]
              constructor
              · intro h; left; exact ⟨by omega, by omega⟩
              · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
            · have hminB : min sr (2 * sr - Tmax) = sr := by omega
              rw [hminB]
              have hiff_lt :
                  (2 * sr - J - 2 + 1 - if L1 ≤ sr then sr + 1 - L1 else 0) <
                  (2 * sr - J - 1 + 1 - if L1 ≤ sr then sr + 1 - L1 else 0) ↔
                  (1 ≤ L1 ∧ J + 2 ≤ sr + L1) := by
                split_ifs <;> omega
              refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
              rw [hiff_lt, hL1_hi]
              constructor
              · intro h; right; exact ⟨by omega, by omega⟩
              · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
          · have hm1 : min sr (2 * sr - J - 1) = sr := by omega
            have hm2 : min sr (2 * sr - (J + 1) - 1) = sr := by omega
            rw [hm1, hm2]
            refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
            exfalso; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
        · rw [ite_eq_right h2sr2]
          have h2eq : 2 * sr = J + 1 := by omega
          have hm0 : min sr (2 * sr - J - 1) = 0 := by omega
          rw [hm0]
          by_cases hsrT : sr ≤ Tmax
          · have hminB : min sr (2 * sr - Tmax) = 2 * sr - Tmax := by omega
            rw [hminB]
            have hiff_lt :
                0 < 0 + 1 - (if L1 ≤ 2 * sr - Tmax then 2 * sr - Tmax + 1 - L1 else 0) ↔
                J + 2 - Tmax ≤ L1 := by
              split_ifs <;> omega
            refine ⟨Nat.zero_le _, by split_ifs <;> omega, ?_⟩
            rw [hiff_lt, hL1_ge]
            constructor
            · intro h; left; exact ⟨by omega, by omega⟩
            · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
          · have hminB : min sr (2 * sr - Tmax) = sr := by omega
            rw [hminB]
            have hiff_lt :
                0 < 0 + 1 - (if L1 ≤ sr then sr + 1 - L1 else 0) ↔
                (1 ≤ L1 ∧ J + 2 ≤ sr + L1) := by
              split_ifs <;> omega
            refine ⟨Nat.zero_le _, by split_ifs <;> omega, ?_⟩
            rw [hiff_lt, hL1_hi]
            constructor
            · intro h; right; exact ⟨by omega, by omega⟩
            · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      · rw [ite_eq_right h2sr, ite_eq_right (by omega)]
        refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
        exfalso; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  let Slo := (Finset.range (s + 1)).filter fun sr : ℕ => rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi
  let Shi := (Finset.range (s + 1)).filter fun sr : ℕ => rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi
  have hnat : ∑ sr ∈ Finset.range (s + 1), term J sr =
      (∑ sr ∈ Finset.range (s + 1), term (J + 1) sr) + Slo.card + Shi.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sr hsr => ?_
    have hsr_le : sr ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr)
    obtain ⟨h1, h2, h3⟩ := hstep_sr sr hsr_le
    have hnot_both : ¬ ((rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi) ∧
        (rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi)) := by
      intro ⟨a, b⟩; dsimp only [rlo_hi, rhi_lo] at a b; omega
    by_cases c1 : rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi
    · by_cases c2 : rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi
      · exact absurd ⟨c1, c2⟩ hnot_both
      · rw [ite_eq_left c1, ite_eq_right c2]
        have := h3.mpr (Or.inl c1); omega
    · by_cases c2 : rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi
      · rw [ite_eq_right c1, ite_eq_left c2]
        have := h3.mpr (Or.inr c2); omega
      · rw [ite_eq_right c1, ite_eq_right c2]
        have : ¬ (term (J + 1) sr < term J sr) := fun h => by
          rcases h3.mp h with h1' | h2'
          · exact c1 h1'
          · exact c2 h2'
        omega
  have hcast_eq :
      ((∑ sr ∈ Finset.range (s + 1), term J sr : ℕ) : ℤ) -
        ((∑ sr ∈ Finset.range (s + 1), term (J + 1) sr : ℕ) : ℤ) =
      (Slo.card : ℤ) + (Shi.card : ℤ) := by
    have hz := congrArg (Int.ofNat) hnat
    omega
  rw [hcast_eq]
  have := ediv2_bounds ((J:ℤ) + 2)
  have hlo_c : (Slo.card : ℤ) = ilenZ rlo_lo rlo_hi :=
    card_filter_Icc_int s rlo_lo rlo_hi (by dsimp only [rlo_lo]; omega)
      (by dsimp only [rlo_hi]; omega)
  have hhi_c : (Shi.card : ℤ) = ilenZ rhi_lo rhi_hi :=
    card_filter_Icc_int s rhi_lo rhi_hi (by dsimp only [rhi_lo]; omega)
      (by dsimp only [rhi_hi]; omega)
  rw [hlo_c, hhi_c]

private theorem HparamD2_step (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    ((HparamD2 s Tmax lo (J + 1)).card : ℤ) - ((HparamD2 s Tmax lo J).card : ℤ) =
      ((pdParamD2 s Tmax lo J : ℤ) - (pdParamD2 s Tmax lo (J + 1) : ℤ)) := by
  let H0 := HparamD2 s Tmax lo J
  let H1 := HparamD2 s Tmax lo (J + 1)
  have hdiff_H : (H1.card : ℤ) - (H0.card : ℤ) =
      ((H1 \ H0).card : ℤ) - ((H0 \ H1).card : ℤ) := by
    have h1 := Finset.card_sdiff_add_card_inter H1 H0
    have h2 := Finset.card_sdiff_add_card_inter H0 H1
    rw [Finset.inter_comm] at h2
    omega
  let add_lo : ℤ := max 0 ((s : ℤ) - J - 1)
  let add_hi : ℤ := min (Int.ediv (2*(s:ℤ) - J - 1) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)))
  let rem_lo : ℤ := max 0 (max (Int.ediv (2*(Tmax:ℤ) - J) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J + 1) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2) ((Tmax:ℤ) + s + lo - 2*J - 1))))
  let rem_hi : ℤ := min (s : ℤ) (min ((Tmax:ℤ) + s - J - 1) ((s:ℤ) + J + 1 - Tmax - lo))
  let rlo_lo : ℤ := Int.ediv ((J : ℤ) + 2) 2
  let rlo_hi : ℤ := min (s : ℤ) (min (Tmax : ℤ) (Int.ediv (4*(Tmax:ℤ) + 2*lo - 3*J - 4) 2))
  let rhi_lo : ℤ := max ((Tmax:ℤ) + 1) (max (Int.ediv ((J:ℤ) + 2) 2) (3*(J:ℤ) + 4 - Tmax - 2*lo))
  let rhi_hi : ℤ := min (s : ℤ) (min ((J:ℤ) + 1) (Int.ediv ((Tmax:ℤ) + 2*lo - 1) 2))
  have hAdd_card : ((H1 \ H0).card : ℤ) = ilenZ add_lo add_hi :=
    HparamD2_add_card s Tmax lo J hlo hT hlo_le hloJ hTJ hJ
  have hRem_card : ((H0 \ H1).card : ℤ) = ilenZ rem_lo rem_hi :=
    HparamD2_rem_card s Tmax lo J hlo hT hlo_le hloJ hTJ hJ
  have hpd_diff : (pdParamD2 s Tmax lo J : ℤ) - (pdParamD2 s Tmax lo (J + 1) : ℤ) =
      ilenZ rlo_lo rlo_hi + ilenZ rhi_lo rhi_hi :=
    pdParamD2_step s Tmax lo J hlo hT hlo_le hloJ hTJ
  rw [hdiff_H, hAdd_card, hRem_card, hpd_diff]
  have hmain := d2_step_ilen_all (s : ℤ) (lo : ℤ) (Tmax : ℤ) (J : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  change ilenZ add_lo add_hi =
      ilenZ rem_lo rem_hi + ilenZ rlo_lo rlo_hi + ilenZ rhi_lo rhi_hi at hmain
  rw [hmain]; ring

private theorem nonLeadSetD2_card_eq (m J s k : ℕ) (hreg : m ≤ s + k) (hk : k < J) :
    (nonLeadSetD2 m J s k).card = (blockTargExp 2 m J s k).card - peelDefect0 2 m J s k := by
  by_cases hT0 : m + J ≤ s + k
  · -- Target set is empty because `jetIdx e + 3 * e 0 ≥ grade e = s ≥ m + J - k`.
    have htarg0 : blockTargExp 2 m J s k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨hgs, _, hm_lt⟩ := mem_blockTargExp.mp he
      have h1 := grade_eq_add_jdiff e
      have h2 := jdiff_le_jetIdx e
      omega
    have hnon0 : nonLeadSetD2 m J s k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he' := Finset.mem_filter.mp he
      obtain ⟨hgs, hlo, hhi⟩ := mem_blockDomExp.mp he'.1
      have hgr : e 0 + e 1 + e 2 = s := by simp [grade, Fin.sum_univ_three] at hgs; omega
      have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hlt := (valD2_lt_iff J k (m + J - k) e).mp he'.2
      rcases hlt with l1 | l2 | l3 | l4 <;> omega
    rw [hnon0, htarg0, Finset.card_empty, Nat.zero_sub]
  · let lo := J - k
    let Tmax := m + J - s - k
    have hlo1 : 1 ≤ lo := by dsimp only [lo]; omega
    have hT1 : 1 ≤ Tmax := by dsimp only [Tmax]; omega
    have hlo_le : lo ≤ Tmax + s := by dsimp only [lo, Tmax]; omega
    have hTJ : Tmax ≤ J := by dsimp only [Tmax]; omega
    have hloJ : lo ≤ J := by dsimp only [lo]; omega
    have hTarg_eq (J' : ℕ) (hloJ' : lo ≤ J') :
        blockTargExp 2 (Tmax + s - lo) J' s (J' - lo) = blockTargExp 2 m J s k := by
      ext e
      simp only [mem_blockTargExp]
      have h1 : J' - (J' - lo) = J - k := by dsimp only [lo]; omega
      have h2 : Tmax + s - lo + J' - (J' - lo) = m + J - k := by dsimp only [Tmax, lo]; omega
      omega
    have hbase : ∀ J0 : ℕ, 2 * s ≤ J0 → lo ≤ J0 → Tmax ≤ J0 →
        (HparamD2 s Tmax lo J0).card + pdParamD2 s Tmax lo J0 =
          (blockTargExp 2 m J s k).card := by
      intro J0 hJ0 hloJ0 hTJ0
      have hpd : pdParamD2 s Tmax lo J0 = 0 := by
        unfold pdParamD2 peelDefect0; rw [ite_eq_right (by omega)]
      rw [hpd, add_zero, ← hTarg_eq J0 hloJ0]
      congr 1
      ext e
      simp only [HparamD2, nonLeadSetD2, Finset.mem_filter, mem_blockDomExp, mem_blockTargExp]
      have hM : Tmax + s - lo + J0 - (J0 - lo) = Tmax + s := by omega
      have hlo' : J0 - (J0 - lo) = lo := by omega
      rw [hM, hlo']
      constructor
      · rintro ⟨⟨hgs, hlo_e, _⟩, hlt⟩
        have hgr : e 0 + e 1 + e 2 = s := by simp [grade, Fin.sum_univ_three] at hgs; omega
        have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        have hlt' := (valD2_lt_iff J0 (J0 - lo) (Tmax + s) e).mp hlt
        refine ⟨hgs, hlo_e, ?_⟩
        rcases hlt' with l1 | l2 | l3 | l4 <;> omega
      · rintro ⟨hgs, hlo_e, hlt⟩
        have hgr : e 0 + e 1 + e 2 = s := by simp [grade, Fin.sum_univ_three] at hgs; omega
        have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        refine ⟨⟨hgs, hlo_e, by omega⟩, ?_⟩
        have hle : valD2 J0 (J0 - lo) e ≤ jetIdx e + 3 * e 0 := min_le_left _ _
        omega
    have hinv : ∀ d : ℕ, ∀ J' : ℕ, J' + d = max J (2 * s) → lo ≤ J' → Tmax ≤ J' →
        (HparamD2 s Tmax lo J').card + pdParamD2 s Tmax lo J' =
          (blockTargExp 2 m J s k).card := by
      intro d
      induction d with
      | zero =>
        intro J' hJ' hloJ' hTJ'
        exact hbase J' (by omega) hloJ' hTJ'
      | succ d ih =>
        intro J' hJ' hloJ' hTJ'
        by_cases hJ2s : J' < 2 * s
        · have hnext := ih (J' + 1) (by omega) (by omega) (by omega)
          have hstep := HparamD2_step s Tmax lo J' hlo1 hT1 hlo_le hloJ' hTJ' hJ2s
          omega
        · exact hbase J' (by omega) hloJ' hTJ'
    have hfull := hinv (max J (2 * s) - J) J (by omega) hloJ hTJ
    have hH_eq : HparamD2 s Tmax lo J = nonLeadSetD2 m J s k := by
      unfold HparamD2
      have hm_eq : Tmax + s - lo = m := by dsimp only [Tmax, lo]; omega
      have hk_eq : J - lo = k := by dsimp only [lo]; omega
      rw [hm_eq, hk_eq]
    have hP_eq : pdParamD2 s Tmax lo J = peelDefect0 2 m J s k := by
      unfold pdParamD2
      have hm_eq : Tmax + s - lo = m := by dsimp only [Tmax, lo]; omega
      have hk_eq : J - lo = k := by dsimp only [lo]; omega
      rw [hm_eq, hk_eq]
    rw [hH_eq, hP_eq] at hfull
    omega

/-- **Exact Order-`D = 2` Region-III Block Rank Equality (`regionIII_D2_rank_eq`):**
For EVERY Region-III block (`k < J`, `m ≤ s + k`) and EVERY field `K` (including `ZMod 2` and
`KoalaBear`), `rank_K(phiBlockMat 1 m J s k K) = |blockTargExp| - peelDefect0 2 m J s k`. -/
theorem regionIII_D2_rank_eq (m J s k : ℕ) (K : Type*) [Field K]
    (hreg : m ≤ s + k) (hk : k < J) :
    (phiBlockMat 1 m J s k K).rank =
      (blockTargExp 2 m J s k).card - peelDefect0 2 m J s k := by
  apply le_antisymm
  · rw [← nonLeadSetD2_card_eq m J s k hreg hk]
    exact regionIII_D2_rank_le_nonLead m J s k K hk.le
  · exact regionIII_rank_ge 1 m J s k K hreg hk

/-- **Exact Order-`D = 2` Euler-Block Rank Equality (`blockMat_D2_rank_eq`):**
Across ALL three regions (Region I, Region II, Region III) and EVERY field `K`:
`(blockMat 1 m J s k K).rank = peelBlockLB 2 m J s k`. -/
theorem blockMat_D2_rank_eq (m J s k : ℕ) (K : Type*) [Field K] :
    (blockMat 1 m J s k K).rank = peelBlockLB 2 m J s k := by
  apply le_antisymm
  · rw [blockMat_rank_eq_phiBlockMat]
    unfold peelBlockLB
    split_ifs with hreg
    · unfold blockB0
      have h1 : (phiBlockMat 1 m J s k K).rank ≤ (blockDomExp 2 J s k).card := by
        have h := LinearMap.finrank_range_add_finrank_ker (phiBlockMat 1 m J s k K).mulVecLin
        rw [Module.finrank_fintype_fun_eq_card] at h
        have hc : Fintype.card (blockDomExp (1 + 1) J s k) = (blockDomExp 2 J s k).card :=
          Fintype.card_coe (blockDomExp 2 J s k)
        change Module.finrank K (LinearMap.range (phiBlockMat 1 m J s k K).mulVecLin) ≤ _
        omega
      have h2 : (phiBlockMat 1 m J s k K).rank ≤ (blockTargExp 2 m J s k).card := by
        have h := Submodule.finrank_le (LinearMap.range (phiBlockMat 1 m J s k K).mulVecLin)
        rw [Module.finrank_fintype_fun_eq_card] at h
        have hc : Fintype.card (blockTargExp (1 + 1) m J s k) = (blockTargExp 2 m J s k).card :=
          Fintype.card_coe (blockTargExp 2 m J s k)
        exact h.trans_eq hc
      exact le_min h1 h2
    · push Not at hreg
      exact (regionIII_D2_rank_eq m J s k K hreg.2 hreg.1).le
  · exact peelBlockLB_le_blockMat_rank 1 m J s k K

/-- **Global Exact Characteristic-Free Order-`D = 2` Contact Rank Theorem
(`localContact_D2_finrank_eq_peelLB`):**
Valid at ANY evaluation point `(x, r) : K × K`, ANY `(m, B, J)`, and ANY field `K` of ANY
characteristic (including `ZMod 2` and `KoalaBear`). -/
theorem localContact_D2_finrank_eq_peelLB (m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K
        (LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J K))) =
      peelLB 2 m B J := by
  apply le_antisymm
  · refine (localContact_finrank_le_sum_blockMat_rank 1 m B J x r).trans_eq ?_
    unfold peelLB
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    exact blockMat_D2_rank_eq m J s k K
  · exact localContact_finrank_ge_peelLB 1 m B J x r

end

end ProximityPrize.SubmissionLower.ExactPeelRankD2
