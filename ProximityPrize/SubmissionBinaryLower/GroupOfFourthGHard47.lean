import ProximityPrize.SubmissionBinaryLower.G48NMid
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.FourthAb47

-- Source unit FourthGMiddle47.lean
section UnitOfFourthGMiddle47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 42000000

theorem g_mid_cap47 (unpaid : GInput47 s) : 2097152+286000≤(D.gj 1).natDegree := by
  obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width gate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨core,ar⟩:=core_leading48 input zero short39 tight42 no
  have d:=core.Mid ar
  simp only [terminalCoordinates] at d
  have cap : (286000:ℤ) ≤ ((D.gj 1).natDegree:ℤ)-2097152 := by
    apply (Int.cast_le (R:=ℚ)).mp
    push_cast at d ⊢
    exact d
  omega
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6407Table4Common
theorem GInput47.middle {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s) :
    2097152+286000 ≤ (D.gj 1).natDegree := AlphaTerminalLog6430.g_mid_cap47 h
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfFourthGMiddle47

-- Source unit FourthParam47.lean
section UnitOfFourthParam47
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
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

def Param47 (S : Finset K) (m : ℕ) (u : K→ K[X]) : Prop :=
  ∀ n : ℕ, ∃ p : K[X], p.natDegree≤ m ∧ ∀z∈S,(u z).coeff n=p.eval z

namespace Param47
variable {u v : K→ K[X]} {i j : ℕ}
theorem mono (hu : Param47 S i u) (k : i≤ j) : Param47 S j u := by
  intro n
  obtain ⟨p,h,e⟩ := hu n
  exact ⟨p,h.trans k,e⟩
theorem congr (hu : Param47 S i u) (k : ∀z∈S,u z=v z) : Param47 S i v := by
  intro n
  obtain ⟨p,h,e⟩ := hu n
  exact ⟨p,h,fun z hz => by rw [←k z hz,e z hz]⟩
theorem const (a : K[X]) : Param47 S 0 (fun _ => a) := by
  intro n
  exact ⟨C (a.coeff n),by simp,fun _ _ => (eval_C).symm⟩
theorem scalar (m : ℕ) : Param47 S m (fun z => C (z^m)) := by
  intro n
  by_cases e : n=0
  · exact ⟨X^m,by simp,fun z _ => by rw [coeff_C];simp [e]⟩
  exact ⟨0,by simp,fun z _ => by rw [coeff_C];simp [e]⟩
theorem add (hu : Param47 S i u) (hv : Param47 S j v) :
    Param47 S (max i j) (fun z => u z+v z) := by
  intro n
  obtain ⟨p,h,e⟩ := hu n
  obtain ⟨r,h',e'⟩ := hv n
  refine ⟨p+r,(natDegree_add_le _ _).trans (max_le_max h h'),?_⟩
  intro z hz
  simp only [coeff_add,eval_add,e z hz,e' z hz]
theorem mul (hu : Param47 S i u) (hv : Param47 S j v) :
    Param47 S (i+j) (fun z => u z*v z) := by
  intro n
  choose p h e using hu
  choose r h' e' using hv
  refine ⟨∑ a∈_root_.Finset.HasAntidiagonal.antidiagonal n,p a.1*r a.2,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun a _ => natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))
  · intro z hz
    simp only [coeff_mul,eval_finsetSum,eval_mul,e _ z hz,e' _ z hz]
theorem deriv (hu : Param47 S i u) : Param47 S i (fun z => (u z).derivative) := by
  intro n
  obtain ⟨p,h,e⟩ := hu (n+1)
  refine ⟨p*C ((n+1:ℕ):K),natDegree_mul_le.trans (by simpa using h),?_⟩
  intro z hz
  simp [coeff_derivative,e z hz,mul_comm]
theorem pow (hu : Param47 S i u) (m : ℕ) : Param47 S (m*i) (fun z => (u z)^m) := by
  induction m with
  | zero => simpa only [zero_mul,pow_zero] using (const (S:=S) 1)
  | succ m ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hu

theorem interpolate (hu : Param47 S i u) {T : Finset K} (sub : T⊆S) (many : i< T.card)
    (t : K) (ht : t∈S) :
    u t = ∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z) := by
  apply Polynomial.ext
  intro n
  obtain ⟨p,pd,pe⟩ := hu n
  have intp := Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt many))
  have h := congrArg (fun p:K[X] => p.eval t) intp
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
  simp only [finsetSum_coeff,coeff_C_mul,pe t ht]
  rw [h]
  exact Finset.sum_congr rfl fun z hz => by rw [pe z (sub hz),mul_comm]
end Param47

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthParam47

-- Source unit FourthMatrixRoot47.lean
section UnitOfFourthMatrixRoot47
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

open Span47
private theorem root_degree {a b c H n t p : K[X]}
    (an : a≠0) (ad : a.natDegree+2*t.natDegree≤308000)
    (bd : b.natDegree≤308000) (cd : c.natDegree≤4502300) (hd : H.natDegree≤2097152)
    (pd : p.natDegree≤1048575) (e : a*n^4+H*b*n^2+c*t^2=0) :
    (a*(t*p+n)).natDegree<1469831 := by
  have cap : a.natDegree+n.natDegree<1469831 := by
    by_cases nn : n=0
    · rw [nn,natDegree_zero];omega
    have d : a*n^4= -(H*b*n^2+c*t^2) := by linear_combination e
    have m := congrArg natDegree d
    rw [natDegree_mul an (pow_ne_zero _ nn),natDegree_pow,natDegree_neg] at m
    have b1 := natDegree_add_le (H*b*n^2) (c*t^2)
    have b2 := natDegree_mul_le (p:=H*b) (q:=n^2)
    have b3 := natDegree_mul_le (p:=H) (q:=b)
    have b4 := natDegree_mul_le (p:=c) (q:=t^2)
    rw [natDegree_pow] at b2 b4
    omega
  have h1 := natDegree_mul_le (p:=a) (q:=t*p+n)
  have h2 := natDegree_add_le (t*p) n
  have h3 := natDegree_mul_le (p:=t) (q:=p)
  omega

theorem no_root47 {a b c H J p : K[X]} (an : a≠0)
    (ad : a.natDegree≤308000) (bd : b.natDegree≤308000) (cd : c.natDegree≤4502300)
    (hd : H.natDegree≤2097152) (hs : Squarefree H) (pd : p.natDegree≤1048575)
    (jd : 1469831≤ J.natDegree) (jh : J∣H)
    (fp : J^3∣a*p^4+H*b*p^2+c) (fn : a*p^4+H*b*p^2+c≠0)
    (N T : K[X]) (tn : T≠0) (eq : a*N^4+H*b*T^2*N^2+c*T^4=0) : False := by
  obtain ⟨g,n,t,gn,cop,e,e'⟩ := split_pair (A:=N) (B:=T) (Or.inr tn)
  have t0 : t≠0 := by intro h;rw [e',h,mul_zero] at tn; exact tn rfl
  have r : a*n^4+H*b*t^2*n^2+c*t^4=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 gn)
    rw [e,e'] at eq
    linear_combination eq
  have dv : t^2∣a*n^4 := ⟨-(H*b*n^2+c*t^2),by linear_combination r⟩
  obtain ⟨A,hA⟩ := (cop.symm.pow).dvd_of_dvd_mul_right dv
  have A0 : A≠0 := by intro h;rw [hA,h,mul_zero] at an;exact an rfl
  have eA : A*n^4+H*b*n^2+c*t^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 t0)
    rw [hA] at r
    linear_combination r
  have dA : A.natDegree+2*t.natDegree≤308000 := by
    rw [hA,natDegree_mul (pow_ne_zero _ t0) A0,natDegree_pow] at ad
    omega
  let W := t*p+n
  have E : t^2*(a*p^4+H*b*p^2+c)=A*W^4+H*b*W^2 := by
    unfold W
    rw [hA,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    linear_combination -eA+c*t^2*CharTwo.two_eq_zero (R:=K[X])
  have wn : W≠0 := by
    intro h
    apply (mul_ne_zero (pow_ne_zero 2 t0) fn)
    rw [E,h];ring
  have dJ : J∣A*W^4 := by
    have eJ : J∣A*W^4+H*b*W^2 := E ▸ dvd_mul_of_dvd_right
      ((dvd_pow_self J (by decide : 3≠0)).trans fp) (t^2)
    have h := dvd_sub eJ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left jh b) (W^2))
    rw [show A*W^4+H*b*W^2-H*b*W^2=A*W^4 by ring] at h
    exact h
  have y : J∣(A*W)^4 := dJ.trans ⟨A^3,by ring⟩
  have z := ((hs.squarefree_of_dvd jh).dvd_pow_iff_dvd (by decide : 4≠0)).mp y
  exact not_lt_of_ge (jd.trans (natDegree_le_of_dvd z (mul_ne_zero A0 wn)))
      (root_degree A0 dA bd cd hd pd eA)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixRoot47

-- Source unit FourthMatrixPack47.lean
section UnitOfFourthMatrixPack47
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

theorem jet_pack47 (D : KerD45Data) (A : Finset I) (Yp : K[X])
   (high : A=nativeHighSites D) (fit : ∀i∈A, Yp.eval (BinaryIRSProfile.domain i)=D.y i) :
    loc A∣D.gj 1 ∧
    loc A^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
    loc A^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
    loc A^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
        ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative := by
  have h (i : I) (hi : i∈A) : 2≤ D.k i := (Finset.mem_filter.mp (high ▸ hi : i∈nativeHighSites D)).2
  have jet (i : I) (hi : i∈A) := jet_at47 D i (h i hi) Yp (fit i hi)
  refine ⟨?_,loc_dvd_pow _ _ (fun i hi => (jet i hi).1),
    loc_dvd_pow _ _ (fun i hi => (jet i hi).2.1),loc_dvd_pow _ _ (fun i hi => (jet i hi).2.2)⟩
  rw [←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  exact dvd_iff_isRoot.mpr (native_middle_root_of_high_site i (h i hi))

theorem jet_agree47 (D : KerD45Data) (A : Finset I) (Yp : K[X]) (hd : 2088002≤ A.card)
   (high : A=nativeHighSites D) (fit : ∀i∈A, Yp.eval (BinaryIRSProfile.domain i)=D.y i) :
   let J := loc (A∩D.Az)
   1469831≤ J.natDegree ∧ J∣loc A ∧ J∣D.P+Yp ∧ J^3∣D.f1.eval D.P := by
  intro J
  have sites (i : I) (hi : i∈A∩D.Az) : i∈nativeHighSites D :=
    high ▸ (Finset.mem_inter.mp hi).1
  refine ⟨?_,?_,?_,?_⟩
  · have u := Finset.card_union_add_card_inter A D.Az
    have m : (A∪D.Az).card≤2097152 :=
      (Finset.card_le_univ _).trans (by rw [BinaryLargeGap.index_card];decide)
    have k : 1478981≤ D.Az.card := D.hAz_card
    unfold J;rw [loc_deg];omega
  · rw [←pow_one J]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact loc_factor i A (Finset.mem_inter.mp hi).1
  · rw [←pow_one J]
    apply loc_dvd_pow
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
    rw [pow_one,dvd_iff_isRoot,IsRoot,eval_add,fit i ha,D.hagree i hb,CharTwo.add_self_eq_zero]
  · apply loc_dvd_pow
    intro i hi
    have h : 2≤ D.k i := (Finset.mem_filter.mp (sites i hi)).2
    exact (pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans
        (D.pow_dvd_f1_eval_P i (Finset.mem_inter.mp hi).2)

theorem jet_degrees47 (D : KerD45Data) (A : Finset I) (b : K[X]) (hb : D.gj 1=loc A*b)
    (high : A=nativeHighSites D) (cap : cost D + (D.n0+D.n1)≤308000) :
    (D.gj 2).natDegree≤308000 ∧ b.natDegree≤308000 ∧ (D.gj 0).natDegree≤4502300 ∧
    (Mi D 0).natDegree≤5550874 ∧ (Mi D 1).natDegree≤3453724 ∧ (Mi D 2).natDegree≤1356574 := by
  obtain ⟨a,d,c⟩ := degABC D
  have h : b.natDegree≤308000 := by
    by_cases bn : b=0
    · simp [bn]
    have s := D.n_sum_eq_N
    rw [hb,natDegree_mul (loc_nonzero _) bn,loc_deg,high,nativeHighSites_card] at d
    norm_num [wY,N] at s d
    omega
  have d0 := D.two_mul_natDegree_Pj_le 0
  have d1 := D.two_mul_natDegree_Pj_le 1
  have d2 := D.two_mul_natDegree_Pj_le 2
  unfold cost at *
  norm_num [Mi,natDegree_comp_X_sq,wY] at a c cap d0 d1 d2 ⊢
  omega

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixPack47

-- Source unit FourthGMake47.lean
section UnitOfFourthGMake47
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

theorem makeG47 (S : Finset K) (q : ℕ) (D : K→ KerD45Data) (A : Finset I)
    (Y0 Y1 : K[X]) (hd : 2088002≤ A.card)
    (high : ∀z∈S,A=nativeHighSites (D z))
    (fit : ∀z∈S,∀i∈A,(Y0+C (z^q)*Y1).eval (BinaryIRSProfile.domain i)=(D z).y i)
    (cap : ∀z∈S,cost (D z)+((D z).n0+(D z).n1)≤308000) :
    ∃ f : Family47 S q, ∃ r : f.Rich, f.H=loc A ∧
      (∀z∈S,r.M0 z=Mi (D z) 0 ∧ r.M1 z=Mi (D z) 1 ∧ r.M2 z=Mi (D z) 2 ∧ r.P z=(D z).P) ∧
      ∀z∈S,f.a z=(D z).gj 2 ∧ f.H*f.b z=(D z).gj 1 ∧ f.c z=(D z).gj 0 := by
  classical
  let b := fun z => (D z).gj 1 / loc A
  let Yz := fun z => Y0+C (z^q)*Y1
  let J := fun z => loc (A∩(D z).Az)
  have pack (z : K) (hz : z∈S) := jet_pack47 (D z) A (Yz z) (high z hz) (fit z hz)
  have agree (z : K) (hz : z∈S) := jet_agree47 (D z) A (Yz z) hd (high z hz) (fit z hz)
  have hb (z : K) (hz : z∈S) : (D z).gj 1=loc A*b z :=
    (EuclideanDomain.mul_div_cancel' (loc_nonzero _) (pack z hz).1).symm
  have deg (z : K) (hz : z∈S) := jet_degrees47 (D z) A (b z) (hb z hz) (high z hz) (cap z hz)
  have ub : (loc A).natDegree≤2097152 := by
    rw [loc_deg]
    exact (Finset.card_le_univ A).trans (by rw [BinaryLargeGap.index_card];decide)
  have fp (z : K) (hz : z∈S) :
      J z^3∣(D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0 := by
    rw [←hb z hz,←fp_eq]
    exact (agree z hz).2.2.2
  have fn (z : K) (hz : z∈S) :
      (D z).gj 2*(D z).P^4+loc A*b z*(D z).P^2+(D z).gj 0≠0 := by
    rw [←hb z hz,←fp_eq]
    exact (D z).f1_eval_P_ne_zero
  let f : Family47 S q :=
    ⟨fun z => (D z).gj 2,b,fun z => (D z).gj 0,loc A,Y0,Y1,loc_nonzero _,
     by rw [loc_deg];exact hd,ub,loc_squarefree47 _,fun z _ => (D z).g2_ne_zero,
     fun z hz => (deg z hz).1,fun z hz => (deg z hz).2.1,fun z hz => (deg z hz).2.2.1,
     fun z hz => by rw [←hb z hz];exact (pack z hz).2.1,
     fun z hz => no_root47 (D z).g2_ne_zero (deg z hz).1 (deg z hz).2.1 (deg z hz).2.2.1
       ub (loc_squarefree47 _) (D z).hPdeg (agree z hz).1 (agree z hz).2.1
       (fp z hz) (fn z hz)⟩
  have strong (z : K) (_hz : z∈S) : f.H.natDegree≤(J z).natDegree+618171 := by
    have u := Finset.card_union_add_card_inter A (D z).Az
    have m : (A∪(D z).Az).card≤2097152 :=
      (Finset.card_le_univ _).trans (by rw [BinaryLargeGap.index_card];decide)
    have k : 1478981≤(D z).Az.card := (D z).hAz_card
    change (loc A).natDegree≤(loc (A∩(D z).Az)).natDegree+618171
    rw [loc_deg,loc_deg]
    omega
  let r : f.Rich :=
    ⟨loc (Finset.univ \ A),?_,?_,fun z => (D z).P,J,
    fun z _ => (D z).hPdeg,strong,
    fun z hz => (agree z hz).2.1,fun z hz => (agree z hz).2.2.1,fp,fn,
    fun z => Mi (D z) 0,fun z => Mi (D z) 1,fun z => Mi (D z) 2,
    fun z hz => (deg z hz).2.2.2.1,fun z hz => (deg z hz).2.2.2.2.1,
    fun z hz => (deg z hz).2.2.2.2.2,
    fun z _ => derivative_comp_square _,fun z _ => derivative_comp_square _,
    fun z _ => derivative_comp_square _,?_,?_⟩
  · exact ⟨f,r,rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun z hz => ⟨rfl,(hb z hz).symm,rfl⟩⟩
  · rw [show Ndom=loc Finset.univ by unfold Ndom; rfl]
    change loc A*loc (Finset.univ \ A)=loc Finset.univ
    unfold loc
    rw [←Finset.prod_union (Finset.disjoint_left.mpr fun i hi hu => (Finset.mem_sdiff.mp hu).2 hi),Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  · rw [loc_deg,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,
       BinaryLargeGap.index_card]
    unfold N
    omega
  · intro z hz
    change loc A^2∣Mi (D z) 1+(loc A*b z*Yz z).derivative
    rw [←hb z hz]
    exact (pack z hz).2.2.1
  · intro z hz
    change loc A^4∣Mi (D z) 0+Mi (D z) 1*Yz z^2+Mi (D z) 2*Yz z^4+
        (((D z).gj 2*Yz z^4+loc A*b z*Yz z^2+(D z).gj 0)*Yz z).derivative
    rw [←hb z hz]
    exact (pack z hz).2.2.2

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGMake47

-- Source unit FourthAbHard47.lean
section UnitOfFourthAbHard47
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

open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6401ListAndMCA (evalZBiPoly)
def AbHard47 : Prop :=
  Span47.Param47 S 84 f.a ∧ Span47.Param47 S 84 (fun z => f.H*f.b z) ∧
  ∃ r : f.Rich, ∃ wt : ℕ, ∀z∈S,∃D : KerD45Data,∃s : KerD45Syzygy D,
    AbInput47 s ∧ D.W_F=wt ∧ f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧
      r.M1 z=Mi D 1 ∧ r.l.natDegree=D.n0+D.n1 ∧
      r.M0 z=Mi D 0 ∧ r.M2 z=Mi D 2 ∧ r.P z=D.P ∧ f.H=loc (nativeHighSites D)
theorem AbHard47.restrict {f : Family47 S q} (h : f.AbHard47) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).AbHard47 := by
  obtain ⟨pa,pb,r,wt,h⟩ := h
  refine ⟨?_,?_,r.restrict sub,wt,fun z hz => h z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pa n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pb n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩


private theorem leadingAb47 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z) := by
  have even : n.D.f1.coeff 4=n.D.gj 2 := by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

private theorem middleAb47 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z) := by
  have even : n.D.f1.coeff 2=n.D.gj 1 := by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem nativeHardAb47 {u₀ u₁ : I→ K} {g : Model u₀ u₁ q} {P : K→ K[X]} {Az : K→ Finset I}
    (hq : q=1∨q=2) (height : mixed q g.F≤42*q) (hs : S.Nonempty)
    (route : KerD45Data → Prop)
    (native : ∀z∈S, ∃ d:NativeAt g z (P z) (Az z), ∃ s:KerD45Syzygy d.D,
      AbInput47 s ∧ route d.D) :
    ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ f.AbHard47 ∧ ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      route d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
  classical
  obtain ⟨z,hz⟩ := hs
  choose w s giv keep using native
  have cap (x : K) (h : x∈S) :
      cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤308000 := by
    have e := (giv x h).bound
    have d := e.1
    have n := e.2.1
    unfold cost wY
    omega
  have stronger (x : K) (h : x∈S) :
      100*cost (w x h).D+161*((w x h).D.n0+(w x h).D.n1)≤30953600 := by
    have v:=(giv x h).narrow.2.2.1
    have n:=(giv x h).narrow.2.1
    obtain ⟨_,_,_,_,short,_⟩:=giv x h
    omega
  have small := fun x h => (giv x h).bound.2.1
  have big := fun x h => (giv x h).bound.2.2.2
  have mid := fun x h => (giv x h).nonzero
  let d := w z hz
  let D := fun x => if h : x∈S then (w x h).D else d.D
  have ed (x : K) (h : x∈S) : D x=(w x h).D := dite_eq_left h
  have same (x : K) (h : x∈S) : (D x).k=d.D.k := by rw [ed _ h,(w x h).orders,d.orders]
  let A := nativeHighSites d.D
  have hd : 2088002≤ A.card := by
    have m : d.D.n0+d.D.n1≤9150 := small z hz
    have := d.D.n_sum_eq_N
    unfold A
    rw [nativeHighSites_card]
    unfold N at *
    omega
  have high (x : K) (h : x∈S) : A=nativeHighSites (D x) := by
    unfold A nativeHighSites
    rw [same _ h]
  let Y0 := Lagrange.interpolate A BinaryIRSProfile.domain u₀
  let Y1 := Lagrange.interpolate A BinaryIRSProfile.domain u₁
  have fit (x : K) (h : x∈S) (i : I) (hi : i∈A) :
      (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i := by
    have e0 : Y0.eval (BinaryIRSProfile.domain i)=u₀ i :=
      Lagrange.eval_interpolate_at_node u₀ BinaryIRSProfile.domain.injective.injOn hi
    have e1 : Y1.eval (BinaryIRSProfile.domain i)=u₁ i :=
      Lagrange.eval_interpolate_at_node u₁ BinaryIRSProfile.domain.injective.injOn hi
    rw [eval_add,eval_mul,eval_C,e0,e1,ed _ h,(w x h).received]
  have bd (x : K) (h : x∈S) : cost (D x)+((D x).n0+(D x).n1)≤308000 := by
    rw [ed _ h];exact cap x h
  obtain ⟨f,r,hA,Mc,rp⟩ := makeG47 S q D A Y0 Y1 hd high fit bd
  have wide : f.Wider := by
    intro x h
    rw [(rp x h).1,ed _ h]
    exact big x h
  have pa : Span47.Param47 S 84 f.a := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 4).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (42*q) g.F).mp height 1 4 k zero
      omega
    · intro x h
      rw [(rp x h).1,ed _ h,leadingAb47 (w x h),Polynomial.coeff_map]
      rfl
  have pb : Span47.Param47 S 84 (fun z => f.H*f.b z) := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 2).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (42*q) g.F).mp height 1 2 k zero
      omega
    · intro x h
      dsimp only
      rw [(rp x h).2.1,ed _ h,middleAb47 (w x h),Polynomial.coeff_map]
      rfl
  refine ⟨f,⟨fun x h => le_trans (by decide : 250000≤273000) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,g.WF,?_⟩,r,?_⟩
  · intro T sub many B all x h
    rw [pa.interpolate sub (by omega) x h]
    exact Finset.dvd_sum fun y hy => dvd_mul_of_dvd_right (all y hy) _
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw [hA,l],⟨cap x h,stronger x h⟩,small x h,b.1,b.2.1,b.2.2.1⟩
    intro n
    exact mid x h (by rw [←a.2.1,n,mul_zero])


  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨(w x h).D,s x h,giv x h,(w x h).weight,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2.1,b.2.2.2,by rw [hA,l]⟩
    have e := congrArg natDegree r.hl
    have ln : r.l≠0 := by intro hl;exact ndomN (by rw [←r.hl,hl,mul_zero])
    rw [natDegree_mul f.hn ln,locator_degree,hA,loc_deg,l,nativeHighSites_card] at e
    have s := (w x h).D.n_sum_eq_N
    unfold N at s
    omega
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw [hA,l]⟩
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbHard47

-- Source unit FourthGHard47.lean
section UnitOfFourthGHard47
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

open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6401ListAndMCA (evalZBiPoly)
def GHard47 : Prop :=
  Span47.Param47 S 84 f.a ∧ Span47.Param47 S 84 (fun z => f.H*f.b z) ∧
  ∃ r : f.Rich, ∀z∈S,∃D : KerD45Data,∃s : KerD45Syzygy D,
    GInput47 s ∧ f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧
      r.M1 z=Mi D 1 ∧ r.l.natDegree=D.n0+D.n1 ∧
      r.M0 z=Mi D 0 ∧ r.M2 z=Mi D 2 ∧ r.P z=D.P
theorem GHard47.restrict {f : Family47 S q} (h : f.GHard47) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).GHard47 := by
  obtain ⟨pa,pb,r,h⟩ := h
  refine ⟨?_,?_,r.restrict sub,fun z hz => h z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pa n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩
  · intro n
    obtain ⟨p,d,e⟩ := pb n
    exact ⟨p,d,fun z hz => e z (sub hz)⟩


private theorem leadingG47 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z) := by
  have even : n.D.f1.coeff 4=n.D.gj 2 := by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

private theorem middleG47 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z) := by
  have even : n.D.f1.coeff 2=n.D.gj 1 := by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem nativeHardG47 {u₀ u₁ : I→ K} {g : Model u₀ u₁ q} {P : K→ K[X]} {Az : K→ Finset I}
    (hq : q=1∨q=2) (height : mixed q g.F≤42*q) (hs : S.Nonempty)
    (route : KerD45Data → Prop)
    (native : ∀z∈S, ∃ d:NativeAt g z (P z) (Az z), ∃ s:KerD45Syzygy d.D,
      GInput47 s ∧ route d.D) :
    ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ f.GHard47 ∧ ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      route d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
  classical
  obtain ⟨z,hz⟩ := hs
  choose w s giv keep using native
  have cap (x : K) (h : x∈S) :
      cost (w x h).D+((w x h).D.n0+(w x h).D.n1)≤308000 := by
    have e := (giv x h).bound
    have d := e.1
    have n := e.2.1
    unfold cost wY
    omega
  have stronger (x : K) (h : x∈S) :
      100*cost (w x h).D+161*((w x h).D.n0+(w x h).D.n1)≤30953600 := by
    have bound := (giv x h).boundStrong
    have n := bound.2.1
    have v := bound.2.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=giv x h
    unfold cost wY
    omega
  have small := fun x h => (giv x h).bound.2.1
  have big := fun x h => (giv x h).bound.2.2.2
  have mid := fun x h => (giv x h).nonzero
  let d := w z hz
  let D := fun x => if h : x∈S then (w x h).D else d.D
  have ed (x : K) (h : x∈S) : D x=(w x h).D := dite_eq_left h
  have same (x : K) (h : x∈S) : (D x).k=d.D.k := by rw [ed _ h,(w x h).orders,d.orders]
  let A := nativeHighSites d.D
  have hd : 2088002≤ A.card := by
    have m : d.D.n0+d.D.n1≤9150 := small z hz
    have := d.D.n_sum_eq_N
    unfold A
    rw [nativeHighSites_card]
    unfold N at *
    omega
  have high (x : K) (h : x∈S) : A=nativeHighSites (D x) := by
    unfold A nativeHighSites
    rw [same _ h]
  let Y0 := Lagrange.interpolate A BinaryIRSProfile.domain u₀
  let Y1 := Lagrange.interpolate A BinaryIRSProfile.domain u₁
  have fit (x : K) (h : x∈S) (i : I) (hi : i∈A) :
      (Y0+C (x^q)*Y1).eval (BinaryIRSProfile.domain i)=(D x).y i := by
    have e0 : Y0.eval (BinaryIRSProfile.domain i)=u₀ i :=
      Lagrange.eval_interpolate_at_node u₀ BinaryIRSProfile.domain.injective.injOn hi
    have e1 : Y1.eval (BinaryIRSProfile.domain i)=u₁ i :=
      Lagrange.eval_interpolate_at_node u₁ BinaryIRSProfile.domain.injective.injOn hi
    rw [eval_add,eval_mul,eval_C,e0,e1,ed _ h,(w x h).received]
  have bd (x : K) (h : x∈S) : cost (D x)+((D x).n0+(D x).n1)≤308000 := by
    rw [ed _ h];exact cap x h
  obtain ⟨f,r,hA,Mc,rp⟩ := makeG47 S q D A Y0 Y1 hd high fit bd
  have wide : f.Wider := by
    intro x h
    rw [(rp x h).1,ed _ h]
    have := big x h
    omega
  have pa : Span47.Param47 S 84 f.a := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 4).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 4).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (42*q) g.F).mp height 1 4 k zero
      omega
    · intro x h
      rw [(rp x h).1,ed _ h,leadingG47 (w x h),Polynomial.coeff_map]
      rfl
  have pb : Span47.Param47 S 84 (fun z => f.H*f.b z) := by
    intro k
    refine ⟨((g.F.coeff 1).coeff 2).coeff k,?_,?_⟩
    · by_cases zero : ((g.F.coeff 1).coeff 2).coeff k=0
      · rw [zero,natDegree_zero];omega
      have u := (mixed_le_iff q (42*q) g.F).mp height 1 2 k zero
      omega
    · intro x h
      dsimp only
      rw [(rp x h).2.1,ed _ h,middleG47 (w x h),Polynomial.coeff_map]
      rfl
  refine ⟨f,⟨fun x h => le_trans (by decide : 250000≤273000) (wide x h),?_,r,?_⟩,wide,⟨pa,pb,r,?_⟩,r,?_⟩
  · intro T sub many B all x h
    rw [pa.interpolate sub (by omega) x h]
    exact Finset.dvd_sum fun y hy => dvd_mul_of_dvd_right (all y hy) _
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨?_,(w x h).D,s x h,a.1,a.2.1,a.2.2,by rw [hA,l],⟨cap x h,stronger x h⟩,small x h,b.1,b.2.1,b.2.2.1⟩
    intro n
    exact mid x h (by rw [←a.2.1,n,mul_zero])


  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    refine ⟨(w x h).D,s x h,giv x h,a.1,a.2.1,a.2.2,b.2.1,?_,b.1,b.2.2⟩
    have e := congrArg natDegree r.hl
    have ln : r.l≠0 := by intro hl;exact ndomN (by rw [←r.hl,hl,mul_zero])
    rw [natDegree_mul f.hn ln,locator_degree,hA,loc_deg,l,nativeHighSites_card] at e
    have s := (w x h).D.n_sum_eq_N
    unfold N at s
    omega
  · intro x h
    have a := rp x h
    have b := Mc x h
    have l := high x h
    rw [ed _ h] at a b l
    exact ⟨w x h,keep x h,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,by rw [hA,l]⟩
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGHard47
