import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthWr47
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.FourthJoin47

-- Source unit FourthCubic47.lean
section UnitOfFourthCubic47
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
set_option maxHeartbeats 850000

noncomputable def zc47 (q : ℕ) (z : K) : K[X] := C (z^q)^2
noncomputable def cubic47 (x a b c d : K[X]) : K[X] := a+x*b+x^2*c+x^3*d

theorem zc47_unit {q : ℕ} (hq : q=1∨q=2) {y z : K} (h : y≠z) :
    IsUnit (zc47 q y - zc47 q z) := by
  rw [zc47,zc47,← map_pow,← map_pow,← map_sub,isUnit_C,isUnit_iff_ne_zero,sub_ne_zero]
  intro eq
  have e : y^q=z^q := frobenius_inj K 2 (by simpa only [frobenius_def] using eq)
  rcases hq with rfl|rfl
  · exact h (by simpa only [pow_one] using e)
  exact h (frobenius_inj K 2 (by simpa only [frobenius_def] using e))

theorem zc47_const (q : ℕ) (z : K) : zc47 q z = C ((z^q)^2) := (map_pow _ _ _).symm

theorem zc47_deg (q : ℕ) (z : K) : (zc47 q z).natDegree=0 := by
  rw [zc47_const,natDegree_C]

theorem cubic47_closed {q : ℕ} (hq : q=1∨q=2) {S : Finset K} (hs : 4≤ S.card)
    (P : K[X]→ Prop) (sub : ∀{u v},P u → P v → P (u-v))
    (mul : ∀(x : K[X]) {u},x.natDegree=0 → P u → P (x*u))
    (cancel : ∀ {x u},IsUnit x → P (x*u) → P u)
    {a b c d : K[X]} (f : ∀ z∈S,P (cubic47 (zc47 q z) a b c d)) :
    P a ∧ P b ∧ P c ∧ P d := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0< S.card)
  have f2 : ∀ z∈S.erase i, P (b+zc47 q i*c+(zc47 q i)^2*d+
      zc47 q z*(c+zc47 q i*d)+(zc47 q z)^2*d) := by
    intro z hz
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hz
    apply cancel (zc47_unit hq n)
    convert sub (f z m) (f i hi) using 1
    unfold cubic47
    ring
  have h2 := Finset.card_erase_of_mem hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0<(S.erase i).card)
  have f1 : ∀ z∈(S.erase i).erase j,P (c+zc47 q i*d+zc47 q j*d+zc47 q z*d) := by
    intro z hz
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hz
    apply cancel (zc47_unit hq n)
    convert sub (f2 z m) (f2 j hj) using 1
    ring
  have h1 := Finset.card_erase_of_mem hj
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0<((S.erase i).erase j).card)
  have h0 := Finset.card_erase_of_mem hk
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (by omega : 0<(((S.erase i).erase j).erase k).card)
  obtain ⟨n,m⟩ := Finset.mem_erase.mp hl
  have hd : P d := by
    apply cancel (zc47_unit hq n)
    convert sub (f1 l m) (f1 k hk) using 1
    ring
  have dp : ∀ z,P (zc47 q z*d) := fun z => mul _ (zc47_deg q z) hd
  have hc : P c := by
    convert sub (sub (sub (f1 k hk) (dp k)) (dp j)) (dp i) using 1
    ring
  have hb : P b := by
    convert sub (sub (sub (sub (sub (f2 j hj) (mul _ (zc47_deg q j) (dp j)))
      (mul _ (zc47_deg q j) (dp i))) (mul _ (zc47_deg q j) hc))
      (mul _ (zc47_deg q i) (dp i))) (mul _ (zc47_deg q i) hc) using 1
    ring
  refine ⟨?_,hb,hc,hd⟩
  convert sub (sub (sub (f i hi) (mul _ (zc47_deg q i) hb))
    (mul _ (zc47_deg q i) (mul _ (zc47_deg q i) hc)))
    (mul _ (zc47_deg q i) (mul _ (zc47_deg q i) (dp i))) using 1
  unfold cubic47
  ring

theorem cubic47_dvd {q : ℕ} (hq : q=1∨q=2) {S : Finset K} (hs : 4≤ S.card)
    {M a b c d : K[X]} (f : ∀ z∈S,M ∣ cubic47 (zc47 q z) a b c d) :
    M ∣ a ∧ M ∣ b ∧ M ∣ c ∧ M ∣ d :=
  cubic47_closed hq hs (fun u => M ∣ u) (fun u v => dvd_sub u v)
    (fun x _ _ h => dvd_mul_of_dvd_right h x) (fun n => n.dvd_mul_left.mp) f

theorem cubic47_deg {q : ℕ} (hq : q=1∨q=2) {S : Finset K} (hs : 4≤ S.card)
    {n : ℕ} {a b c d : K[X]} (f : ∀z∈S,(cubic47 (zc47 q z) a b c d).natDegree≤ n) :
    a.natDegree≤ n ∧ b.natDegree≤ n ∧ c.natDegree≤ n ∧ d.natDegree≤ n := by
  refine cubic47_closed hq hs (fun u => u.natDegree≤ n)
    (fun {u v} hu hv => (natDegree_sub_le u v).trans (max_le hu hv)) ?_ ?_ f
  · intro x u hx hu
    exact (natDegree_mul_le.trans (by omega) : (x*u).natDegree≤ n)
  · intro x u hx hu
    by_cases hz : u=0
    · simp [hz]
    rw [natDegree_mul hx.ne_zero hz] at hu
    omega

private theorem cubic47_diff {q : ℕ} (hq : q=1∨q=2) {S : Finset K}
    (i : K) (F : K → K[X]) :
    ∃ G : K → K[X], ∀ z∈S.erase i, F i + (zc47 q z-zc47 q i)*G z = F z := by
  have e : ∀ z,∃ v : K[X], z∈S.erase i → F i+(zc47 q z-zc47 q i)*v=F z := by
    intro z
    by_cases h : z∈S.erase i
    · obtain ⟨v,hv⟩ := (show zc47 q z-zc47 q i ∣ F z-F i from (zc47_unit hq (Finset.mem_erase.mp h).1).dvd)
      exact ⟨v,fun _ => by rw [←hv]; abel⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose G h using e
  exact ⟨G,h⟩

theorem cubic47_solve {q : ℕ} (hq : q=1∨q=2) {S : Finset K} (hs : 4≤ S.card) (F : K → K[X]) :
    ∃ a b c d : K[X], ∃ U⊆S, 4≤ U.card ∧ ∀ z∈U,cubic47 (zc47 q z) a b c d = F z := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0< S.card)
  have h2 := Finset.card_erase_of_mem hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0<(S.erase i).card)
  have h1 := Finset.card_erase_of_mem hj
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0<((S.erase i).erase j).card)
  have h0 := Finset.card_erase_of_mem hk
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (by omega : 0<(((S.erase i).erase j).erase k).card)
  obtain ⟨G,hg⟩ := cubic47_diff (S:=S) hq i F
  obtain ⟨H,hh⟩ := cubic47_diff (S:=S.erase i) hq j G
  obtain ⟨J,hu⟩ := cubic47_diff (S:=(S.erase i).erase j) hq k H
  simp only [Finset.mem_erase] at hj hk hl
  let c := H k - zc47 q k * J l
  let a := G j - zc47 q j * c
  let b := c - zc47 q j * J l
  refine ⟨F i-zc47 q i*a,a-zc47 q i*b,b-zc47 q i*J l,J l,{i,j,k,l},?_,?_,?_⟩
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|h|h <;> subst z
    exact hi
    exact hj.2
    exact hk.2.2
    exact hl.2.2.2
  · have ij := Ne.symm hj.1
    have ik := Ne.symm hk.2.1
    have il := Ne.symm hl.2.2.1
    have jk := Ne.symm hk.1
    have jl := Ne.symm hl.2.1
    have kl := Ne.symm hl.1
    simp [ij,ik,il,jk,jl,kl]
  intro z hz
  have pack : cubic47 (zc47 q z) (F i-zc47 q i*a) (a-zc47 q i*b) (b-zc47 q i*J l) (J l) =
      F i+(zc47 q z-zc47 q i)*(G j+(zc47 q z-zc47 q j)*(H k+(zc47 q z-zc47 q k)*J l)) := by
    unfold cubic47 a b c
    ring
  rw [pack]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with h|h|h|h <;> subst z
  · simp
  · simp only [sub_self,zero_mul,add_zero]
    exact hg _ (Finset.mem_erase.mpr hj)
  · rw [sub_self,zero_mul,add_zero,hh _ (by simpa only [Finset.mem_erase] using hk)]
    exact hg _ (Finset.mem_erase.mpr hk.2)
  · rw [hu _ (by simpa only [Finset.mem_erase] using hl),
      hh _ (by simpa only [Finset.mem_erase] using hl.2)]
    exact hg _ (Finset.mem_erase.mpr hl.2.2)


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthCubic47

-- Source unit FourthShift47.lean
section UnitOfFourthShift47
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
open B6401ContactKerD B6401QuotInterp
private theorem dcontact (D : KerD45Data) :
    D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0 := by
  have hFdeg : D.F.natDegree ≤ 1 := by
    unfold F
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
    dsimp only [Function.comp_apply]
    have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    refine natDegree_mul_le.trans ?_
    have h1 : (cC (D.f_coord e)).natDegree = 0 := by unfold cC; simp
    have h2 : (kerDBasisPoly (A := Fld) e.1).natDegree ≤ e.1.1 + e.1.2.1 := by
      unfold kerDBasisPoly cR cY cX
      refine natDegree_mul_le.trans ?_
      have hb : ((C X ^ 2 : ContactPoly Fld) ^ e.1.2.2.1).natDegree = 0 := by
        rw [← map_pow, ← map_pow, natDegree_C]
      rw [hb, add_zero]
      refine natDegree_mul_le.trans ?_
      have ha : ((C (C X) ^ 2 : ContactPoly Fld) ^ e.1.2.2.2).natDegree = 0 := by
        rw [← map_pow, ← map_pow, natDegree_C]
      rw [ha, add_zero]
      refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
      refine natDegree_pow_le.trans ?_
      have hlin : (C X + C (C X) * X : ContactPoly Fld).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      simpa only [mul_one] using (Nat.mul_le_mul_left e.1.2.1 hlin)
    omega

  have hv : evalContact D.F D.P=0 := by unfold F;exact D.hFvan
  rw [B6407ScalarSecant.eval_linear D.F hFdeg] at hv
  rw [mul_comm D.P.derivative];unfold f0 f1;exact hv

theorem fp_eq (D : KerD45Data) :
    D.f1.eval D.P=D.gj 2*D.P^4 + D.gj 1*D.P^2 + D.gj 0 := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  norm_num [eval_add,eval_mul,eval_C,eval_X]
  ring

theorem up_fp (S : KerD45Syzygy D) : (S.UP*D.f1.eval D.P).derivative=0 := by
  have one (j : Fin 3) : (S.UP*D.gj j).derivative=
      delta S * ((D.Pj j).comp (X^2)+D.P*(D.Bj j).comp (X^2)+D.P.derivative*D.gj j) := by
    rw [UP,add_mul,mul_comm S.R,derivative_add,syzygy_derivative,derivative_mul,
       derivative_mul,derivative_comp_square,gj_derivative]
    unfold delta;ring
  have two := dcontact D
  rw [D.f0_eq_sum,Fin.sum_univ_three,fp_eq] at two
  norm_num [eval_add,eval_mul,eval_C,eval_X] at two
  rw [fp_eq,mul_add,mul_add,←mul_assoc,←mul_assoc S.UP,
      derivative_add,derivative_add,derivative_mul,derivative_fourth,one,
      derivative_mul,derivative_square,one,one]
  linear_combination delta S * two

noncomputable def fits47 (S : KerD45Syzygy D) := highPlaneSites S ∩ D.Az
noncomputable def misses47 (S : KerD45Syzygy D) := highPlaneSites S \ D.Az

theorem loc_partition47 (S : KerD45Syzygy D) :
    loc (highPlaneSites S)=loc (fits47 S)*loc (misses47 S) := by
  have h : fits47 S ∪ misses47 S = highPlaneSites S := by
    ext; simp [fits47,misses47]
  have hd : Disjoint (fits47 S) (misses47 S) :=
    Finset.disjoint_left.mpr fun _ x y => (Finset.mem_sdiff.mp y).2 (Finset.mem_inter.mp x).2
  unfold loc
  rw [← Finset.prod_union hd,h]

theorem fits47_size (S : KerD45Syzygy D) :
    1478981≤(loc (fits47 S)).natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree := by
  have h : D.Az ⊆ fits47 S ∪ low D ∪ off S := by
    intro i hi
    by_cases c : D.k i<2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩))
    by_cases u : i∈planeIndices S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨u,by omega⟩,hi⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,u⟩)
  have size : 1478981≤ D.Az.card := D.hAz_card
  have h1 := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (fits47 S) (low D)
  rw [loc_deg,loc_deg,loc_deg]
  omega

structure Shift (S : KerD45Syzygy D) where
  L0 : K[X]
  T0 : K[X]
  ln : L0≠0
  tn : T0≠0
  lu : S.UP=loc (fits47 S)*L0
  tf : D.f1.eval D.P=loc (fits47 S)^3*T0
  ltflat : (L0*T0).derivative=0
  ld : (loc (fits47 S)).natDegree+L0.natDegree≤(delta S).natDegree+wY+over47 S
  td : 3*(loc (fits47 S)).natDegree+T0.natDegree≤4*wY+cost D

theorem shift47 (S : KerD45Syzygy D) : Nonempty (Shift S) := by
  have lu : loc (fits47 S)∣S.UP := by
    rw [←pow_one (loc (fits47 S))]
    apply loc_dvd_pow
    intro j h
    obtain ⟨u,a⟩ := Finset.mem_inter.mp h
    rw [pow_one]
    exact S.dvd_UP_of_isU0 j a (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2
  have tf : loc (fits47 S)^3∣D.f1.eval D.P := by
    apply loc_dvd_pow
    intro j h
    obtain ⟨u,a⟩ := Finset.mem_inter.mp h
    have := (Finset.mem_filter.mp u).2
    exact (pow_dvd_pow _ (by omega : 3≤2*D.k j-1)).trans (D.pow_dvd_f1_eval_P j a)
  obtain ⟨L0,hL⟩ := lu
  obtain ⟨T0,hT⟩ := tf
  have an := loc_nonzero (fits47 S)
  have ln := right_ne_zero_of_mul (show loc (fits47 S)*L0≠0 by rw [←hL];exact S.UP_ne_zero)
  have tn := right_ne_zero_of_mul (show loc (fits47 S)^3*T0≠0 by rw [←hT];exact D.f1_eval_P_ne_zero)
  refine ⟨⟨L0,T0,ln,tn,hL,hT,?_,?_,?_⟩⟩
  · have eq := up_fp S
    rw [hL,hT,show loc (fits47 S)*L0*(loc (fits47 S)^3*T0)=loc (fits47 S)^4*(L0*T0) by ring,
        derivative_mul,derivative_fourth,zero_mul,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ an)
  · have e := S.natDegree_UP_le_max
    rw [hL,natDegree_mul an ln] at e
    unfold delta over47;unfold delta
    rw [natDegree_comp_X_sq];omega
  · have e := D.natDegree_f1_eval_P_le
    rw [hT,natDegree_mul (pow_ne_zero _ an) tn,natDegree_pow] at e
    have := D.hWF_lo
    unfold cost;norm_num [wY] at *;omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShift47

-- Source unit FourthMatrix47.lean
section UnitOfFourthMatrix47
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
set_option maxHeartbeats 650000
open B6407NativeLabelAssembly
structure Family47 (S : Finset K) (q : ℕ) where
  a : K → K[X]
  b : K → K[X]
  c : K → K[X]
  H : K[X]
  Y0 : K[X]
  Y1 : K[X]
  hn : H≠0
  hd : 2088002≤ H.natDegree
  hu : H.natDegree≤2097152
  hs : Squarefree H
  an : ∀ z∈S, a z≠0
  ad : ∀ z∈S, (a z).natDegree≤308000
  bd : ∀ z∈S, (b z).natDegree≤308000
  cd : ∀ z∈S, (c z).natDegree≤4502300
  fit : ∀ z∈S, H^3 ∣ c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2

  noRoot : ∀ z∈S, ∀ N T : K[X], T≠0 → a z*N^4+H*b z*T^2*N^2+c z*T^4=0 → False

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
def Dependent : Prop :=
  ∃ U V R T : K[X], (U≠0∨V≠0∨R≠0∨T≠0) ∧
     ∀ z∈S, f.a z*(U+C (z^q)^4*V)=f.b z*(R+C (z^q)^2*T)
def Linear : Prop :=
  ∃ U V R : K[X], R≠0 ∧ ∀ z∈S, f.a z*(U+C (z^q)^2*V)=f.b z*R
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrix47

-- Source unit FourthDiv47.lean
section UnitOfFourthDiv47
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
set_option maxHeartbeats 850000

namespace Family47

theorem unit47 {p : K[X]} (pn : p≠0) : IsUnit p ↔ p.natDegree=0 := by
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree pn]
  simp

theorem reduce47 (a b : K[X]) (an : a≠0 ∨ b≠0) :
    ∃ c A B : K[X], c≠0 ∧ a=c*A ∧ b=c*B ∧ IsCoprime A B := by
  let c := EuclideanDomain.gcd a b
  obtain ⟨A,hA⟩ : c ∣ a := EuclideanDomain.gcd_dvd_left ..
  obtain ⟨B,hB⟩ : c ∣ b := EuclideanDomain.gcd_dvd_right ..
  have cn : c≠0 := by
    intro z
    rw [z,zero_mul] at hA hB
    exact an.elim (fun h => h hA) (fun h => h hB)
  refine ⟨c,A,B,cn,hA,hB,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
  apply mul_left_cancel₀ cn
  rw [mul_one]
  calc
    _ = a*EuclideanDomain.gcdA a b + b*EuclideanDomain.gcdB a b := by
      linear_combination -(EuclideanDomain.gcdA a b)*hA - (EuclideanDomain.gcdB a b)*hB
    _ = c := (EuclideanDomain.gcd_eq_gcd_ab a b).symm

theorem sumDiv47 {S : Finset K} (M : K[X]) (mn : M≠0) (d : K→ K[X])
    (hd : ∀z∈S,d z ∣ M)
    (few : ∀ p : K[X], ¬IsUnit p → (S.filter fun z => p ∣ d z).card≤3) :
    ∑ z∈S,(d z).natDegree ≤ 3*M.natDegree := by
  by_cases u : IsUnit M
  · have eq : ∑ z∈S,(d z).natDegree = 0 := Finset.sum_eq_zero fun z hz => by
      have n := isUnit_of_dvd_unit (hd z hz) u
      exact (unit47 n.ne_zero).mp n
    omega
  obtain ⟨p,hp,c,mc⟩ := WfDvdMonoid.exists_irreducible_factor u mn
  have pn := hp.ne_zero
  have cn : c≠0 := right_ne_zero_of_mul (mc ▸ mn : p*c≠0)
  have pd : 0< p.natDegree := Nat.pos_of_ne_zero (mt (unit47 pn).mpr hp.not_isUnit)
  have md : M.natDegree=p.natDegree+c.natDegree := by rw [mc,natDegree_mul pn cn]
  have drop : ∀z∈S,∃ v : K[X], v ∣ c ∧ v ∣ d z ∧
      (d z).natDegree=v.natDegree+(if p ∣ d z then p.natDegree else 0) := by
    intro z hz
    have dM := hd z hz
    have dn := ne_zero_of_dvd_ne_zero mn dM
    rw [mc] at dM
    by_cases h : p ∣ d z
    · obtain ⟨v,hv⟩ := h
      rw [hv] at dM dn
      refine ⟨v,(mul_dvd_mul_iff_left pn).mp dM,hv ▸ dvd_mul_left _ _,?_⟩
      rw [ite_eq_left (show p∣d z from ⟨v,hv⟩),hv,natDegree_mul pn (right_ne_zero_of_mul dn)]
      omega
    · have hcop := (hp.coprime_iff_not_dvd.mpr h).symm
      exact ⟨d z,hcop.dvd_of_dvd_mul_left dM,dvd_refl _,by rw [ite_eq_right h,Nat.add_zero]⟩
  choose! e ed ed' he using drop
  have hh : ∀ t : K[X], ¬IsUnit t → (S.filter fun z => t ∣ e z).card≤3 := by
    intro t ht
    apply le_trans _ (few t ht)
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz,he'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,he'.trans (ed' z hz)⟩
  have hsum := sumDiv47 (S:=S) c cn e ed hh
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,
      smul_eq_mul]
  have lim := Nat.mul_le_mul_right p.natDegree (few p hp.not_isUnit)
  omega
termination_by M.natDegree
decreasing_by omega

theorem manyUnit47 {S : Finset K} {M : K[X]} (mn : M≠0) (d : K→ K[X])
    (hd : ∀z∈S,d z ∣ M)
    (few : ∀ p : K[X], ¬IsUnit p → (S.filter fun z => p ∣ d z).card≤3) :
    S.card ≤ (S.filter fun z => IsUnit (d z)).card + 3*M.natDegree := by
  have e : (S.filter fun z => ¬IsUnit (d z)).card ≤ 3*M.natDegree := by
    apply le_trans _ (sumDiv47 M mn d hd few)
    have pt (z : K) (hz : z∈S) :
        (if ¬IsUnit (d z) then 1 else 0) ≤ (d z).natDegree := by
      split
      · rename_i h
        have := mt (unit47 (ne_zero_of_dvd_ne_zero mn (hd z hz))).mpr h
        omega
      exact Nat.zero_le _
    simpa only [Finset.sum_boole,Nat.cast_id] using Finset.sum_le_sum pt
  have := Finset.card_filter_add_card_filter_not (s:=S) (fun z => IsUnit (d z))
  omega

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthDiv47

-- Source unit FourthPair47.lean
section UnitOfFourthPair47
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
set_option maxHeartbeats 850000

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
noncomputable def ax47 (x R T : K[X]) := R+x*T
noncomputable def bx47 (x U V W : K[X]) := U+x*V+x^2*W
noncomputable def rs47 (R T U V W : K[X]) := T^2*U-R*T*V+R^2*W

theorem rs47_ideal (x R T U V W : K[X]) :
    rs47 R T U V W = T^2*bx47 x U V W+ax47 x R T*((R-x*T)*W-T*V) := by
  unfold ax47 bx47 rs47
  ring

structure Pair47 (lin : Prop) (R T U V W : K[X]) : Prop where
  active : ∀z∈S, ax47 (zc47 q z) R T ≠ 0
  rel : ∀z∈S, f.a z*bx47 (zc47 q z) U V W=f.b z*ax47 (zc47 q z) R T
  low : lin → T=0 ∧ W=0
  high : ¬lin → V=0 ∧ rs47 R T U V W ≠ 0

def primitivePair47 (R T U V W : K[X]) : Prop :=
  ∀d:K[X], d ∣ R → d ∣ T → d ∣ U → d ∣ V → d ∣ W → IsUnit d

variable {f} {R T U V W : K[X]} {lin : Prop}

theorem primitive47 {R T U V W : K[X]} (s : Pair47 f lin R T U V W) (hs : 4≤ S.card) :
    ∃ r t u v w : K[X],Pair47 f lin r t u v w ∧ primitivePair47 r t u v w := by
  by_cases ok : primitivePair47 R T U V W
  · exact ⟨R,T,U,V,W,s,ok⟩
  unfold primitivePair47 at ok
  push Not at ok
  obtain ⟨d,⟨r,rfl⟩,⟨t,rfl⟩,⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,nd⟩ := ok
  have ha (x:K[X]) : ax47 x (d*r) (d*t)=d*ax47 x r t := by unfold ax47;ring
  have hb (x:K[X]) : bx47 x (d*u) (d*v) (d*w)=d*bx47 x u v w := by unfold bx47;ring
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0< S.card)
  have dn : d≠0 := by
    have := s.active i hi
    rw [ha] at this
    exact left_ne_zero_of_mul this
  have sx : Pair47 f lin r t u v w := by
    constructor
    · intro z hz
      have := s.active z hz
      rw [ha] at this
      exact right_ne_zero_of_mul this
    · intro z hz
      have e := s.rel z hz
      rw [ha,hb,mul_left_comm,mul_left_comm (f.b z)] at e
      exact mul_left_cancel₀ dn e
    · intro h
      obtain ⟨a,b⟩ := s.low h
      exact ⟨(mul_eq_zero.mp a).resolve_left dn,(mul_eq_zero.mp b).resolve_left dn⟩
    · intro h
      obtain ⟨a,b⟩ := s.high h
      refine ⟨(mul_eq_zero.mp a).resolve_left dn,fun z => b ?_⟩
      calc
        _ = d^3*rs47 r t u v w := by unfold rs47;ring
        _ = 0 := by rw [z,mul_zero]
  have dp : 0< d.natDegree := Nat.pos_of_ne_zero (mt (unit47 dn).mpr nd)
  have lt : max r.natDegree t.natDegree < max (d*r).natDegree (d*t).natDegree := by
    by_cases rn : r=0
    · have nn : t≠0 := by
        intro z
        have := sx.active i hi
        simp [ax47,rn,z] at this
      rw [rn,natDegree_zero,natDegree_mul dn nn]
      omega
    by_cases tn : t=0
    · rw [tn,natDegree_zero,natDegree_mul dn rn]
      omega
    rw [natDegree_mul dn rn,natDegree_mul dn tn]
    omega
  exact primitive47 sx hs
termination_by max R.natDegree T.natDegree
decreasing_by subst_vars; exact lt

theorem Pair47.control (s : Pair47 f lin R T U V W) (hq : q=1∨q=2) (hs : 4≤ S.card) :
    ∃ M:K[X], M≠0 ∧ M.natDegree ≤ 308000+3*max R.natDegree T.natDegree ∧
      ∀z∈S,∀d:K[X], d∣ax47 (zc47 q z) R T → d∣bx47 (zc47 q z) U V W → d∣M := by
  by_cases l : lin
  · obtain ⟨ht,_⟩ := s.low l
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0< S.card)
    have h := s.active i hi
    rw [ax47,ht,mul_zero,add_zero] at h
    refine ⟨R,h,by omega,?_⟩
    intro z hz d a b
    simpa only [ax47,ht,mul_zero,add_zero] using a
  obtain ⟨v,n⟩ := s.high l
  let k := 308000 + max R.natDegree T.natDegree
  have cap (z : K) (hz : z∈S) :
      (cubic47 (zc47 q z) U V W 0).natDegree≤ k := by
    have hz0 : (ax47 (zc47 q z) R T).natDegree≤ max R.natDegree T.natDegree := by
      unfold ax47
      apply (natDegree_add_le _ _).trans
      exact max_le_max le_rfl (by rw [zc47_const];exact natDegree_C_mul_le _ _)
    have hp : (f.a z*bx47 (zc47 q z) U V W).natDegree≤ k := by
      rw [s.rel z hz]
      exact natDegree_mul_le.trans (Nat.add_le_add (f.bd z hz) hz0)
    rw [cubic47,mul_zero,add_zero]
    change (bx47 (zc47 q z) U V W).natDegree≤ k
    by_cases nn : bx47 (zc47 q z) U V W=0
    · simp [nn]
    rw [natDegree_mul (f.an z hz) nn] at hp
    omega
  obtain ⟨bu,_,bw,_⟩ := cubic47_deg hq hs cap
  refine ⟨rs47 R T U V W,n,?_,?_⟩
  · rw [rs47,v,mul_zero,sub_zero]
    have a1 := natDegree_mul_le (p:=T^2) (q:=U)
    have a2 := natDegree_mul_le (p:=R^2) (q:=W)
    rw [natDegree_pow] at a1 a2
    dsimp [k] at bu bw
    exact (natDegree_add_le _ _).trans (by omega)
  · intro z hz d a b
    rw [rs47_ideal (zc47 q z)]
    exact dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthPair47

-- Source unit FourthMany47.lean
section UnitOfFourthMany47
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
set_option maxHeartbeats 850000

namespace Family47

theorem scale47 (a b E D : K[X]) (an : a≠0) (en : E≠0) (eq : a*D=b*E) :
    ∃ n d : K[X], n≠0 ∧ d≠0 ∧ n*E=d*a ∧ n*D=d*b ∧ IsCoprime d n ∧ d∣E ∧ d∣D := by
  obtain ⟨m,n,d,mn,h1,h2,cop⟩ := reduce47 a E (Or.inl an)
  have dn : d≠0 := right_ne_zero_of_mul (h2 ▸ en : m*d≠0)
  have nn : n≠0 := right_ne_zero_of_mul (h1 ▸ an : m*n≠0)
  have e : n*D=d*b := by
    apply mul_left_cancel₀ mn
    rw [←mul_assoc,←mul_assoc,←h1,←h2,eq,mul_comm]
  exact ⟨n,d,nn,dn,by rw [h1,h2];ring,e,cop.symm,by rw [h2];exact dvd_mul_left _ _,
    cop.symm.dvd_of_dvd_mul_left ⟨b,e⟩⟩

theorem factor47 {a b E D n d : K[X]} (one : IsUnit d) (e : n*E=d*a) (r : n*D=d*b) :
    ∃ v : K[X], a=v*E ∧ b=v*D := by
  obtain ⟨v,hv⟩ := (show d∣n from one.dvd)
  rw [hv,mul_assoc] at e r
  exact ⟨v,((one.mul_right_inj).mp e).symm,((one.mul_right_inj).mp r).symm⟩

variable {S : Finset K} {q : ℕ} {f : Family47 S q}
variable {R T U V W : K[X]} {lin : Prop}

theorem Pair47.many (s : Pair47 f lin R T U V W) (hq : q=1∨q=2) (hs : 100000000≤ S.card)
    (prim : primitivePair47 R T U V W) :
    ∃ Xs⊆S, S.card ≤ Xs.card+4000000 ∧
      ∀z∈Xs, ∃ v : K[X], f.a z=v*ax47 (zc47 q z) R T ∧ f.b z=v*bx47 (zc47 q z) U V W := by
  obtain ⟨M,mn,md,mf⟩ := s.control hq (by omega)
  have vals (z : K) (hz : z∈S) := scale47 _ _ _ _ (f.an z hz) (s.active z hz) (s.rel z hz)
  choose! n d nn dn left right cop da db using vals
  have div (z : K) (hz : z∈S) := mf z hz (d z) (da z hz) (db z hz)
  have few (p : K[X]) (np : ¬IsUnit p) : (S.filter fun z => p∣d z).card≤3 := by
    by_contra! h
    let B := S.filter fun z => p∣d z
    have e (z : K) (hz : z∈B) : p ∣ cubic47 (zc47 q z) R T 0 0 := by
      obtain ⟨i,j⟩ := Finset.mem_filter.mp hz
      simpa only [cubic47,ax47,mul_zero,add_zero] using j.trans (da z i)
    have v (z : K) (hz : z∈B) : p ∣ cubic47 (zc47 q z) U V W 0 := by
      obtain ⟨i,j⟩ := Finset.mem_filter.mp hz
      simpa only [cubic47,bx47,mul_zero,add_zero] using j.trans (db z i)
    have hb : 4≤ B.card := h
    obtain ⟨i,j,_⟩ := cubic47_dvd hq hb e
    obtain ⟨k,l,m,_⟩ := cubic47_dvd hq hb v
    exact np (prim p i j k l m)
  have sm := sumDiv47 M mn d div few
  let k := 3*M.natDegree/99999997
  let A := S.filter fun z => (d z).natDegree ≤ k
  have hA : 4≤ A.card := by
    by_contra! no
    let B := S.filter fun z => ¬(d z).natDegree ≤ k
    have size : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not ..
    have low : 99999997*(k+1)≤3*M.natDegree := calc
      _ ≤ B.card*(k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _z∈B,(k+1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ z∈B,(d z).natDegree := by
          apply Finset.sum_le_sum
          intro z hz
          exact Nat.lt_of_not_ge (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z∈S,(d z).natDegree := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ 3*M.natDegree := sm
    unfold k at low
    omega
  have bound (z : K) (hz : z∈A) :
      (cubic47 (zc47 q z) R T 0 0).natDegree≤ k+308000 := by
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hz
    have le : (n z * ax47 (zc47 q z) R T).natDegree ≤ k+308000 := by
      rw [left z i]
      exact natDegree_mul_le.trans (Nat.add_le_add j (f.ad z i))
    rw [natDegree_mul (nn z i) (s.active z i)] at le
    simp only [cubic47,mul_zero,add_zero]
    unfold ax47 at le
    omega
  obtain ⟨r,t,_⟩ := cubic47_deg hq hA bound
  have cost : 3*M.natDegree ≤ 4000000 := by unfold k at r t;omega
  refine ⟨_,Finset.filter_subset (fun z => IsUnit (d z)) S,
    (manyUnit47 mn d div few).trans (Nat.add_le_add_left cost _),?_⟩
  intro z hz
  obtain ⟨i,j⟩ := Finset.mem_filter.mp hz
  exact factor47 j (left z i) (right z i)
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMany47

-- Source unit FourthToken47.lean
section UnitOfFourthToken47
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
set_option maxHeartbeats 850000

namespace Family47

theorem cubic47_transfer {q : ℕ} (hq : q=1∨q=2) {S : Finset K} (hs : 4≤ S.card)
    {M a b c d : K[X]} (f : ∀z∈S, M ∣ cubic47 (zc47 q z) a b c d) (x : K[X]) :
    M ∣ cubic47 x a b c d := by
  obtain ⟨i,j,k,l⟩ := cubic47_dvd hq hs f
  exact dvd_add (dvd_add (dvd_add i (dvd_mul_of_dvd_right j _)) (dvd_mul_of_dvd_right k _))
    (dvd_mul_of_dvd_right l _)

theorem degCubic47 (q : ℕ) (z : K) {a b c d : K[X]} {n : ℕ}
    (ad : a.natDegree≤ n) (bd : b.natDegree≤ n) (cd : c.natDegree≤ n) (dd : d.natDegree≤ n) :
    (cubic47 (zc47 q z) a b c d).natDegree ≤ n := by
  have cz := zc47_deg q z
  have z1 := natDegree_mul_le (p:=zc47 q z) (q:=b)
  have z2 := natDegree_mul_le (p:=zc47 q z ^ 2) (q:=c)
  have z3 := natDegree_mul_le (p:=zc47 q z ^ 3) (q:=d)
  rw [natDegree_pow] at z2 z3
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ad (by omega)))
      (by omega))) (by omega))

theorem vanish47 {H zz : K[X]} (hd : 2088002≤ H.natDegree)
    (zd : zz.natDegree≤5734300) (h : H^3 ∣ zz) : zz=0 := by
  by_contra n
  have := natDegree_le_of_dvd h n
  rw [natDegree_pow] at this
  omega

theorem linCubic47 (x a b c d g p r u v : K[X]) :
    cubic47 x a b c d + g*cubic47 x p r u v =
    cubic47 x (a+g*p) (b+g*r) (c+g*u) (d+g*v) := by
  unfold cubic47
  ring

theorem cubic47_scale (x a b c d g : K[X]) :
    cubic47 x (g*a) (g*b) (g*c) (g*d) = g*cubic47 x a b c d := by
  unfold cubic47
  ring

theorem cog47 {q : ℕ} (hq : q=1∨q=2) {S : Finset K} (hs : 4≤ S.card)
    {H g a b c d p r u v : K[X]}
    (e : ∀z∈S,H^3 ∣ cubic47 (zc47 q z) a b c d + g*cubic47 (zc47 q z) p r u v)
    (x : K[X]) : H^3 ∣ cubic47 x a b c d + g*cubic47 x p r u v := by
  simp only [linCubic47] at e ⊢
  exact cubic47_transfer hq hs e x

def Token47 (H p r u v g a b c d : K[X]) : Prop :=
  g≠0 ∧ g.natDegree≤1232000 ∧
  a.natDegree≤5426300 ∧ b.natDegree≤5426300 ∧ c.natDegree≤5426300 ∧ d.natDegree≤5426300 ∧
  ∀ x:K[X], H^3 ∣ cubic47 x a b c d + g*cubic47 x p r u v

variable {S : Finset K} {q : ℕ} {f : Family47 S q} {J : Finset K} {h : K→ K[X]} {p r u v : K[X]}

theorem mkToken47 (hq : q=1∨q=2) (s : J⊆S) (hs : 4≤ J.card)
    (hn : ∀ z∈J,h z≠0) (hd : ∀ z∈J,(h z).natDegree≤308000)
    (fit : ∀ z∈J, f.H^3 ∣ f.c z + h z*cubic47 (zc47 q z) p r u v) :
    ∃ g a b c d : K[X],Token47 f.H p r u v g a b c d := by
  obtain ⟨L,lj,lc⟩ := Finset.exists_subset_card_eq hs
  let g := ∏ z∈L,h z
  let j := fun z:K => ∏ y∈L.erase z,h y
  have pd (U : Finset K) (sub : U⊆J) : (∏ i∈U,h i).natDegree≤ U.card*308000 := by
    apply (natDegree_prod_le U h).trans
    have d := Finset.sum_le_sum (s:=U) (f:=fun i => (h i).natDegree) (g:=fun _ => 308000)
      (fun z hz => hd z (sub hz))
    rw [Finset.sum_const,smul_eq_mul] at d
    exact d
  obtain ⟨a,b,c,d,T,tl,tc,sol⟩ := cubic47_solve hq (le_of_eq lc.symm) (fun z => j z*f.c z)
  have bound (z : K) (hz : z∈T) : (cubic47 (zc47 q z) a b c d).natDegree≤5426300 := by
    rw [sol z hz]
    have jd := pd (L.erase z) ((Finset.erase_subset z L).trans lj)
    rw [Finset.card_erase_of_mem (tl hz),lc] at jd
    exact natDegree_mul_le.trans (Nat.add_le_add jd (f.cd z (s (lj (tl hz)))))
  obtain ⟨ad,bd,cd,dd⟩ := cubic47_deg hq tc bound
  refine ⟨g,a,b,c,d,Finset.prod_ne_zero_iff.mpr (fun z hz => hn z (lj hz)),
    ?_,ad,bd,cd,dd,?_⟩
  · have := pd L lj
    rw [lc] at this
    exact this
  apply cog47 hq tc
  intro z hz
  have gg : g = j z*h z := (Finset.prod_erase_mul L h (tl hz)).symm
  rw [sol z hz,gg,mul_assoc,←mul_add]
  exact dvd_mul_of_dvd_right (fit z (lj (tl hz))) _

theorem mulCap47 {g a : K[X]} {n : ℕ} (gn : g≠0) (h : (g*a).natDegree≤ n) :
    a.natDegree≤ n := by
  by_cases an : a=0
  · simp [an]
  rw [natDegree_mul gn an] at h
  omega

theorem Token47.identity {g a b c d : K[X]} (t : Token47 f.H p r u v g a b c d)
    {z : K} (hz : z∈S) {h : K[X]} (hd : h.natDegree≤308000)
    (fit : f.H^3 ∣ f.c z + h*cubic47 (zc47 q z) p r u v) :
    g*f.c z = h*cubic47 (zc47 q z) a b c d := by
  obtain ⟨_,gd,ad,bd,cd,dd,et⟩ := t
  apply sub_eq_zero.mp
  apply vanish47 f.hd
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add gd (f.cd z hz)))
      (natDegree_mul_le.trans (Nat.add_le_add hd (degCubic47 q z ad bd cd dd))))
  convert dvd_sub (dvd_mul_of_dvd_right fit g) (dvd_mul_of_dvd_right (et (zc47 q z)) h) using 1
  ring
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthToken47

-- Source unit FourthExactC47.lean
section UnitOfFourthExactC47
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
set_option maxHeartbeats 850000

namespace Family47

variable {S : Finset K} {q : ℕ} {f : Family47 S q} {J : Finset K} {h : K→ K[X]} {p r u v : K[X]}

theorem exactCubic47 (hq : q=1∨q=2) (s : J⊆S) (hs : 4≤ J.card)
    (hn : ∀ z∈J,h z≠0) (hd : ∀ z∈J,(h z).natDegree≤308000)
    (fit : ∀ z∈J, f.H^3 ∣ f.c z + h z*cubic47 (zc47 q z) p r u v) :
    ∃ g a b c d : K[X],Token47 f.H p r u v g a b c d ∧
      ∃ L⊆J,J.card ≤ L.card+3696000 ∧ ∀ z∈L,∃ w:K[X],
        h z=w*g ∧ f.c z=w*cubic47 (zc47 q z) a b c d := by
  obtain ⟨g₀,a₀,b₀,c₀,d₀,t₀⟩ := mkToken47 hq s hs hn hd fit
  let P := fun k:ℕ => ∃g a b c d:K[X],Token47 f.H p r u v g a b c d ∧ g.natDegree=k
  have ex : ∃k,P k := ⟨_,_,_,_,_,_,t₀,rfl⟩
  obtain ⟨g,a,b,c,d,tk,gd⟩ := Nat.find_spec ex
  have gn := tk.1
  have rc (z:K) (hz:z∈J) := reduce47 (h z) g (Or.inr gn)
  choose! l n m ln lh lg co using rc
  have div (z:K) (hz:z∈J) : m z ∣ g := by rw [lg z hz];exact dvd_mul_left _ _
  have iden (z:K) (hz:z∈J) :
      m z*f.c z=n z*cubic47 (zc47 q z) a b c d := by
    have e := Token47.identity tk (s hz) (hd z hz) (fit z hz)
    rw [lg z hz,lh z hz,mul_assoc,mul_assoc] at e
    exact mul_left_cancel₀ (ln z hz) e
  have few (e:K[X]) (no : ¬IsUnit e) : (J.filter fun z => e∣m z).card≤3 := by
    by_contra! hsz
    let B := J.filter fun z => e∣m z
    have cb : 4≤ B.card := hsz
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0< B.card)
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hy
    obtain ⟨G,eq⟩ := j.trans (div y i)
    have en : e≠0 := left_ne_zero_of_mul (eq ▸ gn : e*G≠0)
    have nn : G≠0 := right_ne_zero_of_mul (eq ▸ gn : e*G≠0)
    have hc (z:K) (hz:z∈B) : e∣cubic47 (zc47 q z) a b c d := by
      obtain ⟨hz,zv⟩ := Finset.mem_filter.mp hz
      exact zv.trans ((co z hz).symm.dvd_of_dvd_mul_left ⟨f.c z,(iden z hz).symm⟩)
    obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc'⟩,⟨d',hd'⟩⟩ := cubic47_dvd hq cb hc
    have mini : P G.natDegree := by
      obtain ⟨_,gm,am,bm,cm,dm,tk'⟩ := tk
      rw [eq] at gm;rw [ha] at am;rw [hb] at bm;rw [hc'] at cm;rw [hd'] at dm
      refine ⟨G,a',b',c',d',⟨nn,mulCap47 en gm,mulCap47 en am,mulCap47 en bm,
        mulCap47 en cm,mulCap47 en dm,?_⟩,rfl⟩
      apply cog47 hq cb
      intro z hz
      obtain ⟨hz,zv⟩ := Finset.mem_filter.mp hz
      obtain ⟨m',hh⟩ := zv
      have rel := iden z hz
      rw [ha,hb,hc',hd',cubic47_scale,hh,mul_assoc,mul_left_comm (n z)] at rel
      have rel' := mul_left_cancel₀ en rel
      have g' : G=l z*m' := by
        apply mul_left_cancel₀ en
        rw [←eq,lg z hz,hh,mul_left_comm]
      have h' : (n z)*(cubic47 (zc47 q z) a' b' c' d' + G*cubic47 (zc47 q z) p r u v) =
          m'*(f.c z+h z*cubic47 (zc47 q z) p r u v) := by
        rw [mul_add,←rel',g',lh z hz]
        ring
      -- A cancellation against the complementary denominator below avoids shared pole factors.
      have f1 := dvd_mul_of_dvd_right (fit z hz) m'
      rw [←h'] at f1
      have f2 := tk' (zc47 q z)
      rw [eq,ha,hb,hc',hd',cubic47_scale,mul_assoc,←mul_add] at f2
      obtain ⟨i',j',cj⟩ := co z hz
      rw [hh] at cj
      have cp : IsCoprime (n z) e := ⟨i',j'*m',by rw [←cj];ring⟩
      obtain ⟨α,β,o⟩ := cp
      convert dvd_add (dvd_mul_of_dvd_right f1 α) (dvd_mul_of_dvd_right f2 β) using 1
      linear_combination -(cubic47 (zc47 q z) a' b' c' d'+G*cubic47 (zc47 q z) p r u v)*o
    have hl := Nat.find_min' ex mini
    have ed : 0< e.natDegree := Nat.pos_of_ne_zero (mt (unit47 en).mpr no)
    rw [eq,natDegree_mul en nn] at gd
    omega
  have nb := manyUnit47 gn m div few
  have cap := tk.2.1
  refine ⟨g,a,b,c,d,tk,_,Finset.filter_subset (fun z => IsUnit (m z)) J,by omega,?_⟩
  intro z hz
  obtain ⟨hz,hu⟩ := Finset.mem_filter.mp hz
  exact factor47 hu (by rw [lh z hz,lg z hz]; ring : n z * g=m z*h z) (iden z hz).symm

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthExactC47

-- Source unit FourthPack47.lean
section UnitOfFourthPack47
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
set_option maxHeartbeats 850000

namespace Family47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
structure Pack47 (lin : Prop) where
  R : K[X]
  T : K[X]
  U : K[X]
  V : K[X]
  W : K[X]
  c₀ : K[X]
  c₁ : K[X]
  c₂ : K[X]
  c₃ : K[X]
  I₀ : Finset K
  sub : I₀⊆S
  card : S.card ≤ I₀.card+8000000
  low : lin → T=0 ∧ W=0
  high : ¬lin → V=0 ∧ rs47 R T U V W≠0
  active : ∀z∈I₀,ax47 (zc47 q z) R T≠0
  factor : ∀z∈I₀,∃h:K[X],f.a z=h*ax47 (zc47 q z) R T ∧ f.b z=h*bx47 (zc47 q z) U V W ∧
    f.c z=h*cubic47 (zc47 q z) c₀ c₁ c₂ c₃
  contact : ∀ z:K,f.H^3 ∣ cubic47 (zc47 q z) c₀ c₁ c₂ c₃+
    ax47 (zc47 q z) R T*(f.Y0+C (z^q)*f.Y1)^4+
    f.H*bx47 (zc47 q z) U V W*(f.Y0+C (z^q)*f.Y1)^2
  rd : R.natDegree≤308000
  td : T.natDegree≤308000
  ud : U.natDegree≤308000
  vd : V.natDegree≤308000
  wd : W.natDegree≤308000
  c0d : c₀.natDegree≤4502300
  c1d : c₁.natDegree≤4502300
  c2d : c₂.natDegree≤4502300
  c3d : c₃.natDegree≤4502300

theorem formCubic47 (x Y₀ Y₁ H R T U V W : K[X]) :
    ax47 (x^2) R T*(Y₀+x*Y₁)^4+H*bx47 (x^2) U V W*(Y₀+x*Y₁)^2 =
    cubic47 (x^2) (R*Y₀^4+H*U*Y₀^2) (T*Y₀^4+H*(U*Y₁^2+V*Y₀^2))
      (R*Y₁^4+H*(V*Y₁^2+W*Y₀^2)) (T*Y₁^4+H*W*Y₁^2) := by
  rw [show (Y₀+x*Y₁)^4=((Y₀+x*Y₁)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
  unfold ax47 bx47 cubic47
  ring

variable {f} {R T U V W : K[X]} {lin : Prop}

theorem Pair47.pack (s : Pair47 f lin R T U V W) (hq : q=1∨q=2) (hs : 100000000≤ S.card) :
    Nonempty (Pack47 f lin) := by
  obtain ⟨r,t,u,v,w,l,pr⟩ := primitive47 s (by omega)
  obtain ⟨J,sub,sz,hh⟩ := l.many hq hs pr
  choose! h ha hb using hh
  have hn (z:K) (hz:z∈J) : h z≠0 := by
    have e := f.an z (sub hz)
    rw [ha z hz] at e
    exact left_ne_zero_of_mul e
  have hd (z:K) (hz:z∈J) : (h z).natDegree≤308000 := by
    have e := f.ad z (sub hz)
    rw [ha z hz,mul_comm (h z)] at e
    exact mulCap47 (l.active z (sub hz)) e
  have fit (z:K) (hz:z∈J) :
      f.H^3 ∣ f.c z + h z*cubic47 (zc47 q z)
        (r*f.Y0^4+f.H*u*f.Y0^2) (t*f.Y0^4+f.H*(u*f.Y1^2+v*f.Y0^2))
        (r*f.Y1^4+f.H*(v*f.Y1^2+w*f.Y0^2)) (t*f.Y1^4+f.H*w*f.Y1^2) := by
    unfold zc47
    rw [←formCubic47]
    have e := f.fit z (sub hz)
    rw [ha z hz,hb z hz] at e
    unfold zc47 at e
    convert e using 1
    ring
  obtain ⟨g,a,b,c,d,tk,L,lj,ln,cp⟩ := exactCubic47 hq sub (by omega) hn hd fit
  have gn := tk.1
  have hs' : 4≤ L.card := by omega
  have factor : ∀z∈L,∃j:K[X],f.a z=j*ax47 (zc47 q z) (g*r) (g*t) ∧
      f.b z=j*bx47 (zc47 q z) (g*u) (g*v) (g*w) ∧ f.c z=j*cubic47 (zc47 q z) a b c d := by
    intro z hz
    obtain ⟨i,hi,ci⟩ := cp z hz
    refine ⟨i,?_,?_,ci⟩
    · rw [ha z (lj hz),hi];unfold ax47;ring
    · rw [hb z (lj hz),hi];unfold bx47;ring
  have dn (z:K) (hz:z∈L) :
      (cubic47 (zc47 q z) (g*r) (g*t) 0 0).natDegree ≤ 308000 ∧
      (cubic47 (zc47 q z) (g*u) (g*v) (g*w) 0).natDegree ≤ 308000 ∧
      (cubic47 (zc47 q z) a b c d).natDegree ≤ 4502300 := by
    obtain ⟨i,x,y,z'⟩ := factor z hz
    have m := sub (lj hz)
    have ihn := f.an z m
    have ia := f.ad z m
    have ib := f.bd z m
    have ic := f.cd z m
    rw [x] at ihn ia
    rw [y] at ib
    rw [z'] at ic
    have nn := left_ne_zero_of_mul ihn
    refine ⟨?_,?_,mulCap47 nn ic⟩
    · simpa only [cubic47,ax47,mul_zero,add_zero] using mulCap47 nn ia
    · simpa only [cubic47,bx47,mul_zero,add_zero] using mulCap47 nn ib
  obtain ⟨ra,ta,_⟩ := cubic47_deg hq hs' (fun z hz => (dn z hz).1)
  obtain ⟨ua,va,wa,_⟩ := cubic47_deg hq hs' (fun z hz => (dn z hz).2.1)
  obtain ⟨ad,bd,cd,dd⟩ := cubic47_deg hq hs' (fun z hz => (dn z hz).2.2)
  refine ⟨g*r,g*t,g*u,g*v,g*w,a,b,c,d,L,lj.trans sub,by omega,?_,?_,?_,factor,?_,
    ra,ta,ua,va,wa,ad,bd,cd,dd⟩
  · intro j;obtain ⟨e₁,e₂⟩ := l.low j
    rw [e₁,e₂,mul_zero];exact ⟨rfl,rfl⟩
  · intro j;obtain ⟨e₁,e₂⟩ := l.high j
    refine ⟨by rw [e₁,mul_zero],?_⟩
    have eq : rs47 (g*r) (g*t) (g*u) (g*v) (g*w)=g^3*rs47 r t u v w := by unfold rs47;ring
    rw [eq];exact mul_ne_zero (pow_ne_zero _ gn) e₂
  · intro z hz
    obtain ⟨j,e,_⟩ := factor z hz
    have n := f.an z (sub (lj hz))
    rw [e] at n
    exact right_ne_zero_of_mul n
  · intro z
    have m := tk.2.2.2.2.2.2 (C (z^q)^2)
    rw [←formCubic47] at m
    unfold zc47
    convert m using 1
    unfold ax47 bx47
    ring

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthPack47

-- Source unit FourthMatrixRank47.lean
section UnitOfFourthMatrixRank47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable def row (z : K) : Fin 4 → K[X] :=
  ![f.a z,C (z^q)^4*f.a z,f.b z,C (z^q)^2*f.b z]
private theorem update_eq (A : Matrix (Fin 4) (Fin 4) K[X]) (i : Fin 4) (r : Fin 4 → K[X]) :
    (A.updateRow i r).det = (A.transpose.adjugate i) ⬝ᵥ r := by
  rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
  rfl

theorem update_row (no : ¬f.Dependent) (A : Matrix (Fin 4) (Fin 4) K[X])
    (an : A.det≠0) (i : Fin 4) : ∃ z∈S, (A.updateRow i (f.row z)).det≠0 := by
  let L := A.transpose.adjugate i
  have hn : L 0≠0∨L 1≠0∨L 2≠0∨L 3≠0 := by
    by_contra! h
    apply an
    have e := update_eq A i (A i)
    rw [Matrix.updateRow_eq_self] at e
    rw [e]
    change L ⬝ᵥ A i=0
    simp [dotProduct,Fin.sum_univ_four,h]
  by_contra! h
  apply no
  refine ⟨L 0,L 1,L 2,L 3,hn,?_⟩
  intro z hz
  have e := h z hz
  rw [update_eq] at e
  change L ⬝ᵥ f.row z=0 at e
  simp [dotProduct,Fin.sum_univ_four,row,-map_pow] at e
  linear_combination e - f.b z*(L 2+C (z^q)^2*L 3)*CharTwo.two_eq_zero (R:=K[X])

theorem select_rows (no : ¬f.Dependent) :
    ∃ (A : Matrix (Fin 4) (Fin 4) K[X]), A.det≠0 ∧ ∀ i, ∃ z∈S, A i=f.row z := by
  have get (m : ℕ) (hm : m≤4) :
      ∃ (A : Matrix (Fin 4) (Fin 4) K[X]), A.det≠0 ∧
        ∀ i : Fin 4, i.val< m → ∃ z∈S, A i=f.row z := by
    induction m with
    | zero => exact ⟨1,by rw [Matrix.det_one]; exact one_ne_zero,fun i hi => by omega⟩
    | succ m ih =>
      obtain ⟨A,an,old⟩ := ih (by omega)
      let j : Fin 4 := ⟨m,hm⟩
      obtain ⟨z,hz,n⟩ := f.update_row no A an j
      refine ⟨_,n,?_⟩
      intro i hi
      by_cases h : i=j
      · subst i
        exact ⟨z,hz,Matrix.updateRow_self⟩
      · have lt : i.val< m := by
          have : i.val≠m := fun e => h (Fin.ext e)
          omega
        obtain ⟨y,hy,e⟩ := old i lt
        exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
  obtain ⟨A,n,e⟩ := get 4 le_rfl
  exact ⟨A,n,fun i => e i i.isLt⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixRank47

-- Source unit FourthMatrixSolve47.lean
section UnitOfFourthMatrixSolve47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem det_degree (A : Matrix (Fin 4) (Fin 4) K[X]) (k : Fin 4 → ℕ)
    (bounds : ∀ i j, (A i j).natDegree≤ k j) :
    A.det.natDegree≤∑ j, k j := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  have h : ((↑(↑(Equiv.Perm.sign σ) : ℤ)) : K[X]).natDegree=0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [h,zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => bounds (σ i) i)

theorem cramer_degree (A : Matrix (Fin 4) (Fin 4) K[X]) (B : Fin 4 → K[X])
    (bounds : ∀ i j, (A i j).natDegree≤308000)
    (rhs : ∀ i, (B i).natDegree≤4502300) :
    A.det.natDegree≤1232000 ∧ ∀ j, (A.cramer B j).natDegree≤5426300 := by
  constructor
  · exact (det_degree A (fun _ => 308000) bounds).trans (by decide)
  intro j
  rw [Matrix.cramer_apply]
  apply (det_degree _ (fun i => if i=j then 4502300 else 308000) ?_).trans
  · fin_cases j <;> decide
  intro i l
  by_cases e : l=j
  · subst l
    rw [ite_eq_left rfl,Matrix.updateCol_self]
    exact rhs i
  rw [ite_eq_right e,Matrix.updateCol_ne e]
  exact bounds i l

theorem row_degree (z : K) (hz : z∈S) (i : Fin 4) :
    (f.row z i).natDegree≤308000 := by
  have aux (n : ℕ) {p : K[X]} (d : p.natDegree≤308000) :
      (C (z^q)^n*p).natDegree≤308000 := by
    apply natDegree_mul_le.trans
    rw [←map_pow,natDegree_C,zero_add]
    exact d
  fin_cases i
  · exact f.ad z hz
  · exact aux 4 (f.ad z hz)
  · exact f.bd z hz
  · exact aux 2 (f.bd z hz)

noncomputable def target : Fin 4 → K[X] := ![f.Y0^4,f.Y1^4,f.H*f.Y0^2,f.H*f.Y1^2]
theorem row_fit (z : K) (hz : z∈S) :
    f.H^3∣f.c z + f.row z ⬝ᵥ f.target := by
  have e := f.fit z hz
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
  convert e using 1
  simp [row,target,dotProduct,Fin.sum_univ_four]
  ring

theorem cramer_fit (A : Matrix (Fin 4) (Fin 4) K[X]) (B : Fin 4 → K[X])
    (h : ∀ i, f.H^3∣B i+A i ⬝ᵥ f.target) :
    ∀ j, f.H^3∣A.cramer B j+A.det*f.target j := by
  have h' : A.cramer B + A.det • f.target = A.adjugate *ᵥ (B+A *ᵥ f.target) := by
    rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
        Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  intro j
  change f.H^3 ∣ (A.cramer B + A.det • f.target) j
  rw [h']
  change f.H^3∣∑ i, A.adjugate j i * (B i+A i ⬝ᵥ f.target)
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (h i) _

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixSolve47

-- Source unit FourthMatrixSpan47.lean
section UnitOfFourthMatrixSpan47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable def recv : Fin 2 → K[X] := ![f.Y0,f.Y1]
structure Span47 where
  D : K[X]
  dn : D≠0
  dd : D.natDegree≤1232000
  U : Fin 2 → K[X]
  V : Fin 2 → K[X]
  u : Fin 2 → K[X]
  v : Fin 2 → K[X]
  ud : ∀ i, (U i).natDegree≤3338298
  vd : ∀ i, (V i).natDegree≤5426300
  ui : ∀ i, U i=D*(f.recv i)^2+f.H^2*u i
  vi : ∀ i, V i=D*(f.recv i)^4+f.H^3*v i
private theorem v_aux (p D y : K[X]) (h : f.H^3∣p+D*y^4) :
    ∃ v, p=D*y^4+f.H^3*v := by
  obtain ⟨v,e⟩ := h
  exact ⟨v, by rw [←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]⟩
private theorem u_aux (p D y : K[X]) (h : f.H^3∣p+D*(f.H*y^2))
    (d : p.natDegree≤5426300) :
    ∃ U u, U=D*y^2+f.H^2*u ∧ U.natDegree≤3338298 := by
  obtain ⟨u,e⟩ := h
  let U := D*y^2+f.H^2*u
  refine ⟨U,u,rfl,?_⟩
  have E : f.H*U=p := by
    unfold U
    linear_combination -e + D*f.H*y^2*CharTwo.two_eq_zero (R:=K[X])
  by_cases n : U=0
  · simp [n]
  have b := f.hd
  rw [←E,natDegree_mul f.hn n] at d
  omega
theorem span47 (no : ¬f.Dependent) : Nonempty f.Span47 := by
  obtain ⟨A,an,rows⟩ := f.select_rows no
  choose z hz e using rows
  let B : Fin 4 → K[X] := fun i => f.c (z i)
  have bd : ∀ i j, (A i j).natDegree≤308000 := by
    intro i j
    rw [e i]
    exact f.row_degree _ (hz i) _
  have fit : ∀ i, f.H^3∣B i+A i ⬝ᵥ f.target := by
    intro i
    rw [e i]
    exact f.row_fit _ (hz i)
  have cap := cramer_degree A B bd (fun i => f.cd _ (hz i))
  have sol := f.cramer_fit A B fit
  obtain ⟨v0,vh0⟩ := f.v_aux _ _ f.Y0 (sol 0)
  obtain ⟨v1,vh1⟩ := f.v_aux _ _ f.Y1 (sol 1)
  obtain ⟨U0,u0,uh0,ud0⟩ := f.u_aux _ _ f.Y0 (sol 2) (cap.2 2)
  obtain ⟨U1,u1,uh1,ud1⟩ := f.u_aux _ _ f.Y1 (sol 3) (cap.2 3)
  refine ⟨A.det,an,cap.1,![U0,U1],![A.cramer B 0,A.cramer B 1],![u0,u1],![v0,v1],?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact ud0
    · exact ud1
  · intro i; fin_cases i
    · exact cap.2 0
    · exact cap.2 1
  · intro i; fin_cases i
    · exact uh0
    · exact uh1
  · intro i; fin_cases i
    · exact vh0
    · exact vh1

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixSpan47

-- Source unit FourthMatrixRow47.lean
section UnitOfFourthMatrixRow47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

def part (A : Fin 2 → K[X]) (t : K[X]) := A 0+t*A 1
theorem part_deg {A : Fin 2 → K[X]} {n : ℕ} (d : ∀ i, (A i).natDegree≤ n)
    (z : K) (k : ℕ) : (part A (C z^k)).natDegree≤ n := by
  refine (natDegree_add_le _ _).trans (max_le (d 0) (natDegree_mul_le.trans ?_))
  rw [←map_pow,natDegree_C,zero_add]
  exact d 1

theorem u_part (x : K[X]) :
    part s.U (x^2)=s.D*(f.Y0+x*f.Y1)^2+f.H^2*part s.u (x^2) := by
  rw [part,s.ui,s.ui,add_pow_char _ _ 2]
  simp [recv,part]
  ring

theorem v_part (x : K[X]) :
    part s.V (x^4)=s.D*(f.Y0+x*f.Y1)^4+f.H^3*part s.v (x^4) := by
  rw [part,s.vi,s.vi,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  simp [recv,part]
  ring

theorem eq_row (z : K) (hz : z∈S) :
    f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)=s.D*f.c z ∧
    s.D∣f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2) := by
  obtain ⟨J,fit⟩ := f.fit z hz
  let R := f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
  let r := f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
  have e : R+s.D*f.c z=f.H^3*(r+s.D*J) := by
    unfold R r
    rw [s.u_part,s.v_part]
    linear_combination s.D*fit
  have E : r+s.D*J=0 := by
    by_contra n
    have d := congrArg natDegree e
    rw [natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
    have d1 := ((natDegree_add_le _ _).trans (max_le_max
        (natDegree_mul_le.trans (Nat.add_le_add (f.ad _ hz) (part_deg s.vd (z^q) 4)))
        (natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_mul_le.trans (Nat.add_le_add f.hu (f.bd _ hz))) (part_deg s.ud (z^q) 2)))))
    have d2 := (natDegree_add_le R (s.D*f.c z)).trans (max_le_max d1
        (natDegree_mul_le.trans (Nat.add_le_add s.dd (f.cd z hz))))
    have := f.hd
    omega
  rw [E,mul_zero] at e
  constructor
  · change R=s.D*f.c z
    linear_combination e - s.D*f.c z*CharTwo.two_eq_zero (R:=K[X])
  · change s.D∣r
    exact ⟨J, by linear_combination E - s.D*J*CharTwo.two_eq_zero (R:=K[X])⟩

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixRow47

-- Source unit FourthMatrixJets47.lean
section UnitOfFourthMatrixJets47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

def W (i : Fin 2) := f.H*(s.u i)^2+s.D*s.v i
def T (i : Fin 2) := (s.D*s.u i).derivative
theorem W_eq (i : Fin 2) :
    f.H^3*s.W i=(s.U i)^2+s.D*s.V i := by
  rw [W,s.ui,s.vi,add_pow_char _ _ 2]
  linear_combination -s.D^2*(f.recv i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem T_eq (i : Fin 2) :
    f.H^2*s.T i=(s.D*s.U i).derivative := by
  rw [s.ui,show s.D*(s.D*(f.recv i)^2+f.H^2*s.u i)=
      (s.D*f.recv i)^2+f.H^2*(s.D*s.u i) by ring,derivative_add,derivative_square,
      derivative_mul,derivative_square,zero_mul,zero_add,zero_add]
  rfl
theorem T_flat (i : Fin 2) : (s.T i).derivative=0 := derivative_twice_zero _
theorem W_deg (i : Fin 2) : (s.W i).natDegree≤412590 := by
  by_cases n : s.W i=0
  · simp [n]
  have d := congrArg natDegree (s.W_eq i)
  rw [natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
  have b := natDegree_add_le ((s.U i)^2) (s.D*s.V i)
  rw [natDegree_pow] at b
  have b1 := s.ud i
  have b2 := natDegree_mul_le.trans (Nat.add_le_add s.dd (s.vd i))
  have := f.hd
  omega
theorem T_deg (i : Fin 2) (n : s.T i≠0) :
    (s.T i).natDegree+837706≤ s.D.natDegree := by
  have d := congrArg natDegree (s.T_eq i)
  rw [natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
  have b := natDegree_derivative_le (s.D*s.U i)
  have b2 := natDegree_mul_le.trans (Nat.add_le_add (le_refl s.D.natDegree) (s.ud i))
  have := f.hd
  omega
theorem W_pair (i j : Fin 2) :
    s.W i*(s.T j)^2=s.W j*(s.T i)^2 := by
  have dvd : s.D∣s.W i*(s.T j)^2+s.W j*(s.T i)^2 := by
    refine ⟨s.v i*(s.T j)^2+s.v j*(s.T i)^2+
      f.H*s.D*((s.u i)^2*(s.u j).derivative^2+(s.u j)^2*(s.u i).derivative^2),?_⟩
    unfold W T
    rw [derivative_mul,derivative_mul,add_pow_char _ _ 2,add_pow_char _ _ 2]
    linear_combination f.H*(s.u i)^2*(s.u j)^2*s.D.derivative^2*CharTwo.two_eq_zero (R:=K[X])
  have less (x y : Fin 2) :
      (s.W x*(s.T y)^2).natDegree< s.D.natDegree ∨ s.W x*(s.T y)^2=0 := by
    by_cases h : s.T y=0
    · right; simp [h]
    left
    have d := natDegree_mul_le (p:=s.W x) (q:=(s.T y)^2)
    rw [natDegree_pow] at d
    have := s.W_deg x
    have := s.T_deg y h
    have := s.dd
    omega
  by_cases h : s.T i=0 ∧ s.T j=0
  · simp [h]
  have pos : 0< s.D.natDegree := by
    by_cases n : s.T i=0
    · have := s.T_deg j (fun e => h ⟨n,e⟩)
      omega
    have := s.T_deg i n
    omega
  have e : s.W i*(s.T j)^2+s.W j*(s.T i)^2=0 := by
    by_contra n
    have u (x y : Fin 2) : (s.W x*(s.T y)^2).natDegree< s.D.natDegree := by
      rcases less x y with h|h
      · exact h
      · rw [h,natDegree_zero];exact pos
    exact (not_lt.mpr (natDegree_le_of_dvd dvd n))
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (u i j) (u j i)))
  linear_combination e - s.W j*(s.T i)^2*CharTwo.two_eq_zero (R:=K[X])

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixJets47
