import ProximityPrize.SubmissionLower.GraphKey91
import ProximityPrize.SubmissionLower.GraphAtoms91
import ProximityPrize.SubmissionLower.TwistMul91
import ProximityPrize.SubmissionLower.Jet91Atoms
import ProximityPrize.SubmissionLower.Proof04Plus91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row Shape extend atJet)
open K1_13_6 (GenericField separant)
open K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
open K1_13_6_2_4 (Exponent)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow partialFlow5 flowNumerator5 separant5)
open Proof04 (up rowMap slope deg idx chart91)
open Jet91 (Build Spec sep second atomG Fee remove_sepG remove_graphG prod_auxG graph_relG)
open Part23 (five four Caps Jets)
variable [regime87 : ContactRegime87] {p:Shape} {g:Row 4} {P:Row 5} {b j t h k:ℤ}
theorem twist91_fits (hs:Spec p g) : up (twist91 g) ∈ five.box GenericField ![p.b-2,p.j-6,0] := by
  classical
  unfold twist91
  split
  · rw [map_one]
    apply five.mem_box.mpr
    intro i
    change weightedTotalDegree _ (1:Five) ≤ _
    rw [← map_one (C:GenericField →+* Five),weightedTotalDegree_C]
    exact Nat.zero_le _
  rw [up_second91]
  have hb:=hs.hb
  have hj:=hs.hj
  rw [Part23.Weights.box]
  apply (mem_restrictSupport_iff _).mpr
  intro m hm
  have h:=hs.fits_second.termsG hm
  apply Proof04.mem_five.mpr
  change Proof04.total m≤p.b-2 ∧ Proof04.index m≤p.j-6 ∧ m 4≤0
  simp only [Proof04.total,Proof04.index]
  omega

def allowed91 (g:Row 4) (u v:ℕ) (hb:2≤u) (hj:3≤v) (l:ℕ) : Submodule GenericField Five :=
  (chart91 (twist91 g) hb hj).space l ⊔
    (Ideal.span {rowMap (rawGraph g)}:Ideal Five).restrictScalars GenericField

theorem baseAtom91 (hs:Spec p g) (hb:2≤p.b) (hj:3≤p.j)
    (n:ℕ) {m:Exponent} {s:ℕ}
    (hm:Fee p m 0 s (1+n*((p.b:ℤ)-1)) (4+n*((p.j:ℤ)-2))
      (2+n*(p.t:ℤ)) (1+n) (2+n)) :
    atomG g m 0 s ∈ allowed91 g p.b p.j hb hj (n+4) := by
  have er : (rowMap (second g))^s = (up (twist91 g))^s ∨ (rowMap (second g))^s=0 := by
    rcases choice91 g with e|e
    · left;rw [e]
    cases s <;> simp [e]
  unfold atomG
  rw [pow_zero,mul_one]
  rcases er with e|e
  swap
  · rw [e,mul_zero]
    exact Submodule.zero_mem _
  rw [e]
  apply Submodule.mem_sup_left
  apply Proof04.chart91_mem hb hj (twist91_fits hs)
  · unfold Fee at hm;omega
  · have := hs.hb
    have := hs.hj
    unfold Proof04.total
    simp only [Fee,zero_mul,add_zero] at hm
    have ha : 1+n*((p.b:ℤ)-1) ≤ (n+4:ℤ)*((p.b:ℤ)-1) := by nlinarith
    exact_mod_cast (show (m 0:ℤ)+m 1+m 2+m 3+m 4+s*((p.b-2:ℕ):ℤ) ≤
        ((n+4:ℕ):ℤ)*((p.b-1:ℕ):ℤ) by
      rw [Nat.cast_sub (by omega:2≤p.b),Nat.cast_sub (by omega:1≤p.b)]
      push_cast;omega)
  · have := hs.hj
    unfold Proof04.index
    simp only [Fee,zero_mul,add_zero] at hm
    have ha : 4+n*((p.j:ℤ)-2) ≤ (n+4:ℤ)*((p.j:ℤ)-2) := by nlinarith
    exact_mod_cast (show (m 1:ℤ)+2*m 2+3*m 3+4*m 4+s*((p.j-6:ℕ):ℤ) ≤
        ((n+4:ℕ):ℤ)*((p.j-2:ℕ):ℤ) by
      rw [Nat.cast_sub (by omega:6≤p.j),Nat.cast_sub (by omega:2≤p.j)]
      push_cast;omega)
  · unfold Fee at hm;omega

theorem nzFour91 : (4:GenericField) ≠ 0 := by
  let e := (Koala6978.Jet4.polyToGeneric.comp Polynomial.C).comp K1_13.embed
  let : CharP GenericField K1.p := charP_of_injective_ringHom e.injective K1.p
  intro hz
  have hd := (CharP.cast_eq_zero_iff GenericField K1.p 4).mp (by simpa using hz)
  exact (not_le_of_gt (show 4 < K1.p by decide)) (Nat.le_of_dvd (by decide) hd)

theorem allAtoms91 (hs:Spec p g) (hb:2≤p.b) (hj:3≤p.j)
    (n:ℕ) {m:Exponent} {r s:ℕ}
    (hm:Fee p m r s (1+n*((p.b:ℤ)-1)) (4+n*((p.j:ℤ)-2))
      (2+n*(p.t:ℤ)) (1+n) (2+n)) :
    atomG g m r s ∈ allowed91 g p.b p.j hb hj (n+4) := by
  induction r generalizing m with
  | zero => exact baseAtom91 hs hb hj n hm
  | succ r ih =>
    by_cases hz : m 4=0
    · have hq := prod_auxG (allowed91 g p.b p.j hb hj (n+4)) g m r s (rowMap (sep g))
        (fun z hz' => ih (remove_sepG hm hz' hs hz (by positivity)))
      convert hq using 1
      simp only [atomG,pow_succ];ring
    · have hh : Finsupp.single 4 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      obtain ⟨v,hv⟩ : ∃ v, m=v+Finsupp.single 4 1 :=
        ⟨m-Finsupp.single 4 1,(tsub_add_cancel_of_le hh).symm⟩
      subst m
      have hq := prod_auxG (allowed91 g p.b p.j hb hj (n+4)) g v r s (rowMap (Jet91.lower g))
        (fun z hz' => ih (remove_graphG hm hz' hs))
      have hx : atomG g v r s * rowMap (rawGraph g) ∈ allowed91 g p.b p.j hb hj (n+4) := by
        apply Submodule.mem_sup_right
        exact Ideal.mul_mem_left (Ideal.span {rowMap (rawGraph g)}) _ (Ideal.subset_span (by simp))
      have hf := Submodule.sub_mem _ hx hq
      rw [← graph_relG] at hf
      simpa only [smul_smul,inv_mul_cancel₀ nzFour91,one_smul] using
        Submodule.smul_mem _ (4:GenericField)⁻¹ hf

theorem numShadow91 (hs:Spec p g) (hb:2≤p.b) (hj:3≤p.j) (n:ℕ) :
    rowMap (num (totalDeriv g) n) ∈ allowed91 g p.b p.j hb hj (n+4) := by
  have he := (num91 hs n).expandG
  refine Submodule.span_le.mpr ?_ he
  rintro _ ⟨m,r,s,hm,rfl⟩
  exact allAtoms91 hs hb hj n hm

end
end Koala6979.Solve14

