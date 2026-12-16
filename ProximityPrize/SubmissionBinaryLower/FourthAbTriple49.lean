import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbChi47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)


variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
noncomputable def triple49 (D:KerD45Data) := Finset.univ.filter fun j => 3 ≤ D.k j

theorem triple_degree49 : (loc (triple49 D)).natDegree = D.n3 := by
  unfold triple49 KerD45Data.n3
  exact loc_deg (Finset.univ.filter fun j : I => 3 ≤ D.k j)

omit [CharP F 2] in
theorem vtriple49 (h:0< v4 i x (loc (triple49 D))) :
    v4 i x Ndom=1 ∧ v4 i x (loc (triple49 D))=1 := by
  have dvd : loc (triple49 D) ∣ Ndom := by
    rw [v_univ47]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have := vdvd i x ndomN dvd
  have := vnode i x
  omega

theorem op_shift49 (y:K) :
    op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
      (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
       loc (highPlaneSites S)^4*f.E := by
  rw [←f.oe]
  unfold OpSite
  change _ = op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
  rw [show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
         (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
       Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*Ndom) by
           rw [add_pow_char _ _ 2,←f.dd]
           linear_combination Ndom*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
      op_add, op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_aM _ _ _ f.mh,mul_zero,add_zero]


include f in
theorem v_shift49 (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3≤ D.k j) :
    At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (highPlaneSites S))) ∧
    At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 ∧
    3≤ v4 i x (D.gj 1) ∧ 1≤ v4 i x (D.gj 2) := by
  let ℓ := X-C (BinaryIRSProfile.domain j)
  have ln : ℓ≠0 := X_sub_C_ne_zero _
  have lt : 0 < v4 i x ℓ := by
    apply (vroot i x ln).mpr
    rw [hj,veval];simp [ℓ]
  have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g) : At4 i x g (n:ℤ) := by
    intro gn
    have := vdvd i x gn d
    rw [vpow i x ln] at this
    exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
  have bn : D.gj 1≠0 := left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
    rw [f.mm];exact mul_ne_zero ndomN f.m0)
  refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega : 5 ≤ 2*D.k j-1)).trans (recv47 D j)),
      div 3 _ ((pow_dvd_pow _ (by omega : 3 ≤ 2*D.k j-3)).trans
        (B6407HighThreeProfile.native_middle_contact (D:=D) j)) bn,
      div 1 _ ((pow_dvd_pow _ (by omega : 1 ≤ 2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)) D.g2_ne_zero⟩
  intro nz
  by_cases hg:0< v4 i x (loc (highPlaneSites S))
  case neg => have := vnn i x (S.R+delta S*C (D.y j));omega
  obtain ⟨k,hk,hx⟩ := vloc i x hg
  have kj : k=j := BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hj))
  subst k
  have val := in_plane_value S (Finset.mem_filter.mp hk).1
  have y : 0< v4 i x (S.R+delta S*C (D.y j)) := by
    apply (vroot i x nz).mpr
    rw [hj,veval,eval_add,eval_mul,eval_C,val]
    simp [delta,CharTwo.add_self_eq_zero]
  have := vnode i x
  have := vsplit i x S
  have := vnn i x (loc (low D))
  have := vnn i x (loc (off S))
  omega


theorem v_bound49 (h:0< v4 i x (loc (triple49 D))) :
    1 ≤ v4 i x (D.gj 2) ∧ 3 ≤ v4 i x (D.gj 1) ∧
    2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (highPlaneSites S)))
      (5+2*v4 i x (delta S)) ≤ 4*v4 i x (loc (highPlaneSites S))+v4 i x f.E := by
  obtain ⟨j,hj,hx⟩ := vloc i x h
  obtain ⟨r,c,b,a⟩ := f.v_shift49 i x j hx (Finset.mem_filter.mp hj).2
  refine ⟨a,b,?_⟩
  let J := Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
      (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
  have he : op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E := f.op_shift49 (D.y j)
  have hn : op (D.gj 2) f.κ J ≠0 := by
    rw [he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
  have jn : J≠0 := by intro z;simp [z,op] at hn
  have b2 := (a4 i x (D.gj 1)).mul (r.pow 2)
  have c2 := c.mul ((a4 i x (delta S)).pow 2)
  have jv := ((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  have ov := vop i x (D.gj 2) f.κ J hn
  rw [he,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ov
  have := vtriple49 i x h
  unfold J at ov
  norm_num at jv ov
  omega


theorem price_triple49 (p:Cool f) (h:0< v4 i x (loc (triple49 D))) :
    3+v4 i x (loc (off S)) ≤ v4 i x f.E ∧
    (v4 i x f.E = 3 → v4 i x (delta S) ≤ 4 ∧ 3 ≤ v4 i x p.n) := by
  obtain ⟨av,bv,ov⟩ := f.v_bound49 i x h
  have vn := (vtriple49 i x h).1
  have l := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have g := vnn i x (loc (highPlaneSites S))
  have hs := vsplit i x S
  have d := vnn i x (delta S)
  have ta := vtri i x (pow_ne_zero 4 p.an)
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
    (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
  rw [vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
      vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn] at ta
  norm_num at ta
  constructor
  · omega
  intro eq
  have bn : D.gj 1≠0 := left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
    rw [f.mm];exact mul_ne_zero ndomN f.m0)
  have me := congrArg (v4 i x) p.meb
  rw [vmul i x (mul_ne_zero (mul_ne_zero ndomN f.en) bn) (pow_ne_zero _ (loc_nonzero _)),
      vmul i x (mul_ne_zero ndomN f.en) bn,vmul i x ndomN f.en,vpow i x (loc_nonzero _),
      vpow i x (mul_ne_zero ndomN p.nn),vmul i x ndomN p.nn] at me
  have qe := congrArg (v4 i x) p.qh
  rw [Q,vmul i x (mul_ne_zero f.qn (loc_nonzero _)) f.en,vmul i x f.qn (loc_nonzero _),
       vmul i x p.nn (pow_ne_zero _ p.an),vpow i x p.an] at qe
  have dv := vdvd i x f.qn (show f.Δ∣f.q from ⟨_,f.qd⟩)
  have de := f.vΔ i x
  norm_num at me qe
  omega


theorem price_sums49 (p:Cool f) (χ:K[X]) (cn:χ≠0)
    (div:delta S∣Cool.Link.Root.nod S*f.E*p.n*χ) :
    3*D.n3+(loc (off S)).natDegree ≤ f.E.natDegree ∧
    (delta S).natDegree+4*D.n3 ≤ (Cool.Link.Root.nod S).natDegree+2*f.E.natDegree+p.n.natDegree+χ.natDegree := by
  let i := algebraMap K (AlgebraicClosure K)
  have old : loc (off S)∣f.E := by
    apply at4_dvd47 i (loc_nonzero _)
    intro x _
    by_cases u : 0< v4 i x (loc (off S))
    case neg => have := vnn i x f.E;omega
    have o := voff i x S u
    by_contra! h
    have e := f.ve_bound i x
    have a : v4 i x (D.gj 2)=0 := by have := vnn i x (D.gj 2);omega
    have l := congrArg (v4 i x) f.Hsq
    have nn := mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero
    have al := mul_ne_zero nn f.en
    have n : f.H^2 + Ndom*f.J^2 ≠0 := f.Hsq ▸ al
    have b : At4 i x f.H 1 := by
      exact (((a4 i x (loc (off S))).pow 2).mul (a40 i x _)).weaken (by omega)
    have c : At4 i x (Ndom*f.J^2) 1 :=
      ((a4 i x Ndom).mul (a40 i x _)).weaken (by omega)
    have r := (((b.pow 2).weaken (by norm_num : (1:ℤ) ≤ (2:ℕ)*(1:ℤ))).add c) n
    rw [vmul i x nn f.en,vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst] at l
    omega
  have one : (loc (triple49 D))^3*loc (off S)∣f.E := by
    apply at4_dvd47 i (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) (loc_nonzero _))
    intro x _
    rw [vmul i x (pow_ne_zero _ (loc_nonzero _)) (loc_nonzero _),vpow i x (loc_nonzero _)]
    by_cases h : 0< v4 i x (loc (triple49 D))
    · have := vtriple49 i x h
      have := f.price_triple49 i x p h
      omega
    · have := vdvd i x f.en old
      omega
  have an := Cool.Link.Root.nod_nz S
  have two : delta S*(loc (triple49 D))^4 ∣ Cool.Link.Root.nod S*f.E*p.n*χ*f.E := by
    apply at4_dvd47 i (mul_ne_zero (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _)))
    intro x ne
    rw [vmul i x (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _)),vpow i x (loc_nonzero _),
      vmul i x (left_ne_zero_of_mul ne) f.en]
    have od := vdvd i x (left_ne_zero_of_mul ne) div
    have ev := vnn i x f.E
    by_cases h : 0< v4 i x (loc (triple49 D))
    case neg => omega
    have := vtriple49 i x h
    have := f.price_triple49 i x p h
    have := vnn i x (loc (off S))
    by_cases ge:4≤ v4 i x f.E
    · omega
    have := vnn i x (Cool.Link.Root.nod S)
    have := vnn i x χ
    rw [vmul i x (mul_ne_zero (mul_ne_zero an f.en) p.nn) cn,
      vmul i x (mul_ne_zero an f.en) p.nn,vmul i x an f.en]
    omega
  have r1 := natDegree_le_of_dvd one f.en
  have r2 := natDegree_le_of_dvd two
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero an f.en) p.nn) cn) f.en)
  rw [natDegree_mul (pow_ne_zero _ (loc_nonzero _)) (loc_nonzero _),natDegree_pow,triple_degree49] at r1
  rw [natDegree_mul (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _)),natDegree_pow,triple_degree49,
      natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero an f.en) p.nn) cn) f.en,
      natDegree_mul (mul_ne_zero (mul_ne_zero an f.en) p.nn) cn,
      natDegree_mul (mul_ne_zero an f.en) p.nn,natDegree_mul an f.en] at r2
  omega

end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
