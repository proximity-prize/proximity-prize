import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGQuot47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47

-- Source unit FourthParamCross47.lean
section UnitOfFourthParamCross47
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
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
open AlphaTerminalLog6430
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

theorem ord_cell47 {a b : K[X]} {x : L₀}
    (eq : rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)) :
    ord x (AlphaTerminalLog6430.lift47 a)=ord x (AlphaTerminalLog6430.lift47 b) := by
  rw [lift47_ord,lift47_ord,eq]

theorem cross47 {P Q : K → K[X]} {G : K[X]}
    (hs : 10000000000≤ S.card) (gd : G.natDegree≤625149)
    (pn : ∀z∈S,P z≠0) (qn : ∀z∈S,Q z≠0)
    (par : Param47 S 344 P) (qar : Param47 S 344 Q)
    (pr : ∀z∈S,Profit47 G (AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z))) :
    ∃ U⊆S, 9000000000≤ U.card ∧ ∀z∈U,∀w∈U,P z*Q w=P w*Q z := by
  by_cases n : ∃z∈S,P z+Q z≠0
  swap
  · push Not at n
    refine ⟨S,Finset.Subset.rfl,by omega,?_⟩
    intro z hz w hw
    have e (x : K) (h : x∈S) : P x=Q x := add_right_cancel ((n x h).trans (CharTwo.add_self_eq_zero _).symm)
    rw [e z hz,e w hw,mul_comm]
  have sum : Param47 S 344 (fun z=>P z+Q z) := par.add qar
  obtain ⟨A,asub,ad,an⟩ := sum.select_nonzero (T:=S) Finset.Subset.rfl n
  obtain ⟨B,ba,bd,be⟩ := par.select_degree asub (Finset.card_pos.mp (by omega))
  have bs := ba.trans asub
  obtain ⟨D,db,dd,de⟩ := qar.select_degree bs (Finset.card_pos.mp (by omega))
  have ds := db.trans bs
  obtain ⟨E,ed,eh,ep⟩ := par.select_roots ds (Finset.card_pos.mp (by omega)) (fun z h=>pn z (ds h)) G
  have es := ed.trans ds
  obtain ⟨F,fe,fh,fq⟩ := qar.select_roots es (Finset.card_pos.mp (by omega)) (fun z h=>qn z (es h)) G
  have fa := fe.trans (ed.trans (db.trans ba))
  obtain ⟨U,uf,uh,us⟩ := sum.select_roots (fa.trans asub) (Finset.card_pos.mp (by omega))
    (fun z h=>an z (fa h)) G
  have ua := uf.trans fa
  have sub := ua.trans asub
  have ue := uf.trans fe
  have ud := ue.trans ed
  have ub := ud.trans db
  refine ⟨U,sub,by omega,?_⟩
  have plus (z : K) (hz : z∈U) : AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z)+1=AlphaTerminalLog6430.lift47 (P z+Q z)/AlphaTerminalLog6430.lift47 (Q z) := by
    rw [map_add,add_div,div_self (lift47_ne (qn z (sub hz)))]
  have non (z : K) (hz : z∈U) : AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z)+1≠0 := by
    rw [plus z hz]
    exact div_ne_zero (lift47_ne (an z (ua hz))) (lift47_ne (qn z (sub hz)))
  intro z hz w hw
  have pz := pn z (sub hz)
  have qz := qn z (sub hz)
  have pw := pn w (sub hw)
  have qw := qn w (sub hw)
  apply lift47_inj
  rw [map_mul,map_mul]
  apply (div_eq_div_iff (lift47_ne qz) (lift47_ne qw)).mp
  apply g_equal47 (pr z (sub hz)) (pr w (sub hw))
  · rw [spatialDegree_div (lift47_ne pz) (lift47_ne qz),
        spatialDegree_div (lift47_ne pw) (lift47_ne qw),lift47_degree _ pz,lift47_degree _ qz,
        lift47_degree _ pw,lift47_degree _ qw,be z (ub hz) w (ub hw),de z (ud hz) w (ud hw)]
  · exact iff_of_false (non z hz) (non w hw)
  · intro x nx
    change ord x (AlphaTerminalLog6430.lift47 G)≠0 at nx
    have rx : x∈roots47 G := by
      apply Multiset.mem_toFinset.mpr
      by_contra notin
      apply nx
      rw [lift47_ord,←count_roots,Multiset.count_eq_zero.mpr notin,Int.natCast_zero]
    rw [plus z hz,plus w hw,ord_div _ (lift47_ne pz) (lift47_ne qz),
        ord_div _ (lift47_ne pw) (lift47_ne qw),ord_div _ (lift47_ne (an z (ua hz))) (lift47_ne qz),
        ord_div _ (lift47_ne (an w (ua hw))) (lift47_ne qw),
        ord_cell47 (ep z (ue hz) w (ue hw) x rx),ord_cell47 (fq z (uf hz) w (uf hw) x rx),
        ord_cell47 (us z hz w hw x rx)]
    exact ⟨rfl,rfl⟩

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthParamCross47

-- Source unit FourthGFixed47.lean
section UnitOfFourthGFixed47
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

open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g : s.Square} {r : f.Rich} {l : g.Prepared r} (j : Frame l)
private theorem scaled_fourth47 {p q : K[X]} {v : RatK}
    (eq : planeMap p=v^4*planeMap q) :
    ∃a b : K[X], b≠0 ∧ p*b^4=a^4*q := by
  obtain ⟨a,b,n,vb⟩ := IsFractionRing.div_surjective K[X] v
  have bn := nonZeroDivisors.ne_zero n
  refine ⟨a,b,bn,?_⟩
  apply IsFractionRing.injective K[X] RatK
  change planeMap _=planeMap _
  change planeMap a/planeMap b=v at vb
  rw [map_mul,map_mul,map_pow,map_pow,eq,←vb,div_pow]
  field_simp [plane_ne bn]

private theorem weighted_ne47 {G e p q : K[X]} {v : RatK}
    (gn : G≠0) (en : e≠0) (qn : q≠0) (eq : planeMap p=v^4*planeMap q) :
    (G^4+Ndom*e^4)*p+Ndom*e^4*q≠0 := by
  obtain ⟨a,b,bn,f⟩ := scaled_fourth47 eq
  intro u
  have y : G^4*a^4+Ndom*e^4*(a^4+b^4)=0 := by
    apply mul_right_cancel₀ qn
    rw [zero_mul]
    linear_combination b^4*u-(G^4+Ndom*e^4)*f
  have d := congrArg derivative y
  simp only [derivative_add,derivative_mul,derivative_fourth,zero_mul,mul_zero,
    zero_add,add_zero,derivative_zero] at d
  have dn : Ndom.derivative≠0 := by
    rw [locator_structure.1];exact C_ne_zero.mpr locator_structure.2.1
  have h := (mul_eq_zero.mp d).resolve_left (mul_ne_zero dn (pow_ne_zero _ en))
  rw [h,mul_zero,add_zero] at y
  have a0 := (mul_eq_zero.mp y).resolve_left (pow_ne_zero 4 gn)
  rw [a0,zero_add] at h
  exact pow_ne_zero 4 bn h

def test (w : K) := j.ys*j.num w+Ndom*j.e^4*j.den w
def fixP (w : K) := j.test w*j.ys*Ndom*f.H*g.t^4

theorem test_ne (w : K) (hw : w∈S) : j.test w≠0 := by
  obtain ⟨qn,_,v,eq⟩ := j.weight w hw
  exact weighted_ne47 j.gn j.en qn eq

theorem fix_ne (w : K) (hw : w∈S) : j.fixP w≠0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (j.test_ne w hw) j.yn)
      ndomN) f.hn) (pow_ne_zero 4 g.tn)

theorem cross (h : f.GHard47) (hq : q=1∨q=2) (hs : 10000000000≤ S.card) :
    ∃ U⊆S, 9000000000≤ U.card ∧ ∀z∈U,∀w∈U,j.num z*j.den w=j.num w*j.den z := by
  have ed := j.ed (Finset.card_pos.mp (by omega))
  have gd := j.gd
  obtain ⟨pn,qn⟩ := j.param h hq
  exact cross47 hs (G:=j.G) (by omega) j.num_ne j.den_ne pn qn
    (fun z hz => (j.weight z hz).2.1)

end Square.Frame

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGFixed47

-- Source unit FourthGTestDiv47.lean
section UnitOfFourthGTestDiv47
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
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
open AlphaTerminalLog6430
theorem den47_expand (a b G e : K[X]) :
    den47 a b G e=Ndom*(G^4+Ndom*e^4)*(a*b).derivative+Ndom.derivative*G^4*a*b := by
  unfold den47
  rw [derivative_mul (f:=a*b)]
  ring

private theorem scale_den47 {a d A : K[X]} (f0 : d*A=a)
    (gd : d*A.derivative=a.derivative) (b G e : K[X]) :
    den47 a b G e=d*den47 A b G e := by
  rw [den47_expand,den47_expand,derivative_mul,derivative_mul]
  rw [←gd,←f0]
  ring

private theorem test_dvd47 (a b G e h t m : K[X]) {d A : K[X]}
    (f0 : d*A=a) (gd : d*A.derivative=a.derivative) :
    d^2*A∣(G^4+Ndom*e^4)*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t := by
  let y := G^4+Ndom*e^4
  let r := den47 a b G e
  have adj : y*(a*b).derivative*Ndom+r=Ndom.derivative*G^4*a*b := by
    have u : r=Ndom*y*(a*b).derivative+Ndom.derivative*G^4*a*b := den47_expand a b G e
    rw [u,←add_assoc,show y*(a*b).derivative*Ndom=Ndom*y*(a*b).derivative by ring,
      CharTwo.add_self_eq_zero,zero_add]
  let m0 := (C (Ndom.coeff 1))^2*G^8*h^4*m^4
  have fact : y*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t=
      e^4*(y*a^4*m0+r*Ndom*t^4*(Ndom.derivative*G^4*a*b)) := by
    rw [←adj]
    unfold r m0 qnum47 qden47
    ring
  change d^2*A∣y*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t
  rw [fact]
  have rd : r=d*den47 A b G e := scale_den47 f0 gd _ _ _
  rw [rd,←f0]
  exact ⟨e^4*(y*d^2*A^3*m0+den47 A b G e*Ndom*t^4*(Ndom.derivative*G^4*b)),by ring⟩

private theorem test_transfer47 (a b G e h t m p q : K[X]) {d A : K[X]}
    (dn : d≠0) (f0 : d*A=a) (gd : d*A.derivative=a.derivative)
    (eq : qnum47 a b G e h t m*q=p*qden47 a b G e t) :
    A∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*den47 A b G e^2*t^4 := by
  obtain ⟨k,ke⟩ := test_dvd47 a b G e h t m f0 gd
  have factor : qden47 a b G e t=d^2*den47 A b G e^2*t^4 := by
    rw [qden47,scale_den47 f0 gd,mul_pow]
  refine ⟨k*q,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 dn)
  rw [factor] at eq ke
  linear_combination q*ke-(G^4+Ndom*e^4)*eq

theorem deflate47 {F : Type*} [Field F] [CharP F 2] (a : F[X]) (an : a≠0) :
    ∃d : F[X], d≠0 ∧ d*denominator a=a ∧ d*(denominator a).derivative=a.derivative := by
  let d := EuclideanDomain.gcd a a.derivative
  have da : d∣a := EuclideanDomain.gcd_dvd_left _ _
  have dn := ne_zero_of_dvd_ne_zero an da
  have f0 : d*denominator a=a := EuclideanDomain.mul_div_cancel' dn da
  obtain ⟨an0,rel⟩ := denominator_nonzero_and_relation a an
  refine ⟨d,dn,f0,?_⟩
  apply mul_left_cancel₀ an0
  calc
    _ = (denominator a).derivative*(d*denominator a) := by ring
    _ = _ := by rw [f0,rel]

private theorem test_last47 (A b G e t u : K[X]) (cp : IsCoprime A A.derivative)
    (tr : A∣u*den47 A b G e^2*t^4) :
    A∣u*(G^4+Ndom*e^4)*Ndom*t^2*b := by
  have sq : Squarefree A := (show A.Separable from cp).squarefree
  let y := G^4+Ndom*e^4
  have dv : A∣u*t^2*den47 A b G e := by
    apply (sq.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [show (u*t^2*den47 A b G e)^2=u*den47 A b G e^2*t^4*u by ring]
    exact dvd_mul_of_dvd_left tr _
  rw [den47_expand,derivative_mul] at dv
  apply cp.dvd_of_dvd_mul_right
  change A∣u*y*Ndom*t^2*b*A.derivative
  have tmp : A∣u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b) :=
    ⟨u*t^2*(Ndom*y*b.derivative+Ndom.derivative*G^4*b),by ring⟩
  have d0 := dvd_sub dv tmp
  rw [show u*t^2*(Ndom*(G^4+Ndom*e^4)*(A.derivative*b+A*b.derivative)+Ndom.derivative*G^4*A*b)-
          u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b)=u*y*Ndom*t^2*b*A.derivative
      by unfold y;ring] at d0
  exact d0

theorem test_row47 (a b G e h t m p q : K[X]) (an : a≠0)
    (eq : qnum47 a b G e h t m*q=p*qden47 a b G e t) :
    denominator a∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*(G^4+Ndom*e^4)*Ndom*t^2*b := by
  obtain ⟨d,dn,f0,gd⟩ := deflate47 a an
  exact test_last47 _ b G e t _ (reduced_coprime _ an)
    (test_transfer47 a b G e h t m p q dn f0 gd eq)

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGTestDiv47

-- Source unit FourthParamGCD47.lean
section UnitOfFourthParamGCD47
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
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

set_option maxHeartbeats 260000 in
theorem eq_roots_dvd47 {p a b j : K[X]} (pn : p≠0) (an : a≠0) (jp : j∣p) (ja : j∣a)
    (same : ∀x∈roots47 p,rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)) :
    j∣b := by
  have jn : j≠0 := ne_zero_of_dvd_ne_zero pn jp
  let k := normalize j
  have km : k.Monic := monic_normalize jn
  have kp : k∣p := (normalize_dvd_iff).mpr jp
  have ka : k∣a := (normalize_dvd_iff).mpr ja
  have kma : k.map ι₀∣a.map ι₀ := by
    obtain ⟨d,h⟩ := ka
    exact ⟨d.map ι₀,by rw [h,Polynomial.map_mul]⟩
  have kmp : k.map ι₀∣p.map ι₀ := by
    obtain ⟨d,h⟩ := kp
    exact ⟨d.map ι₀,by rw [h,Polynomial.map_mul]⟩
  apply (normalize_dvd_iff).mp
  apply (Polynomial.map_dvd_map ι₀ (ι₀).injective km).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero km.ne_zero)
  apply Multiset.le_iff_count.mpr
  intro x
  rw [count_roots,count_roots]
  by_cases hx : x∈roots47 p
  · rw [←same x hx]
    exact rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero an)
      kma x
  · have z : rootMultiplicity x (p.map ι₀)=0 := by
      rw [←count_roots,Multiset.count_eq_zero]
      exact fun h => hx (Multiset.mem_toFinset.mpr h)
    have h : rootMultiplicity x (k.map ι₀)≤ rootMultiplicity x (p.map ι₀) :=
      rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero pn)
        kmp x
    exact h.trans (by rw [z];omega)

theorem Param47.select_gcd {u : K→ K[X]} {i : ℕ} {T : Finset K}
    (hu : Param47 S i u) (sub : T⊆S) (n : ∀z∈T,u z≠0) (p : K[X]) (pn : p≠0)
    (many : p.natDegree*i< T.card) :
    ∃ U⊆T, T.card≤ U.card+p.natDegree*i ∧ ∃A : K[X],A≠0 ∧ A∣p ∧
      ∀z∈U,A∣u z ∧ ∀b : K[X], b∣p → b∣u z → b∣A := by
  obtain ⟨U,us,cap,e⟩ := hu.select_roots sub (Finset.card_pos.mp (by omega)) n p
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0< U.card by omega)
  let A := gcd p (u w)
  have ap : A∣p := gcd_dvd_left _ _
  refine ⟨U,us,cap,A,ne_zero_of_dvd_ne_zero pn ap,ap,?_⟩
  intro z hz
  refine ⟨eq_roots_dvd47 pn (n w (us hw)) ap (gcd_dvd_right _ _) (e w hw z hz),?_⟩
  intro b bp bz
  exact dvd_gcd bp (eq_roots_dvd47 pn (n z (us hz)) bp bz (e z hz w hw))

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthParamGCD47

-- Source unit FourthGTrim47.lean
section UnitOfFourthGTrim47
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
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
private theorem times_gcd47 {a b d p : K[X]} (f0 : d∣p*a) (f1 : d∣p*b) :
    d∣p*gcd a b := (dvd_gcd f0 f1).trans (gcd_mul_left' _ _ _).dvd

def Trim47 (width:ℕ) (A a b c : K[X]) : Prop :=
  ∃u a0 b0 c0 : K[X], u≠0 ∧ a=A*u*a0 ∧ b=u*b0 ∧ c=u*c0 ∧
    a0.natDegree≤ min width (308000-A.natDegree) ∧ b0.natDegree≤308000

theorem trim47 {width:ℕ} {A p a b c : K[X]} (an : a≠0) (ad : a.natDegree≤308000)
    (bd : b.natDegree≤308000) (wide : a.natDegree≤(denominator a).natDegree+width)
    (ap : A∣p) (aa : A∣a) (core : ∀j : K[X], j∣p → j∣a → j∣A)
    (ab : denominator a∣p*b) (ac : denominator a∣p*c) :
    Trim47 width A a b c := by
  let d := denominator a
  obtain ⟨r,ar⟩ := aa
  let u := gcd r (gcd b c)
  have ug : u∣gcd b c := gcd_dvd_right _ _
  obtain ⟨a0,ra⟩ : u∣r := gcd_dvd_left _ _
  obtain ⟨b0,rb⟩ := ug.trans (gcd_dvd_left _ _)
  obtain ⟨c0,rc⟩ := ug.trans (gcd_dvd_right _ _)
  have ae : a=A*u*a0 := by rw [ar,ra,mul_assoc]
  have au : A*u≠0 := by intro n; exact an (by rw [ae,n,zero_mul])
  have un := right_ne_zero_of_mul au
  have a0n : a0≠0 := by intro n; exact an (by rw [ae,n,mul_zero])
  obtain ⟨h,_,he,_⟩ := deflate47 a an
  have da : d∣a := ⟨h,by rw [mul_comm];exact he.symm⟩
  have dr : d∣p*r := da.trans (by rw [ar];exact mul_dvd_mul_right ap _)
  have dp : d∣p*u := times_gcd47 dr (times_gcd47 ab ac)
  have d0 : gcd d p∣A := core _ (gcd_dvd_right _ _) ((gcd_dvd_left _ _).trans da)
  have d1 : d∣A*u := (dvd_gcd_mul_of_dvd_mul dp).trans (mul_dvd_mul_right d0 _)
  refine ⟨u,a0,b0,c0,un,ae,rb,rc,?_,?_⟩
  · have d2 := natDegree_le_of_dvd d1 au
    have eqd:=congrArg natDegree ae
    rw [natDegree_mul au a0n] at eqd
    unfold d at d2
    have de:=natDegree_mul (left_ne_zero_of_mul au) un
    omega
  · by_cases n : b0=0
    · simp [n]
    rw [rb,natDegree_mul un n] at bd
    omega

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGTrim47

-- Source unit FourthGFixDegree47.lean
section UnitOfFourthGFixDegree47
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

open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g : s.Square} {r : f.Rich} {l : g.Prepared r} (j : Frame l)
private def Bound47 (a : K[X]) (k : ℕ) := a.natDegree≤ k
namespace Bound47
variable {a b : K[X]} {i k : ℕ}
private theorem add (ha : Bound47 a i) (hb : Bound47 b k) : Bound47 (a+b) (max i k) :=
  (natDegree_add_le _ _).trans (max_le_max ha hb)
private theorem mul (ha : Bound47 a i) (hb : Bound47 b k) : Bound47 (a*b) (i+k) :=
  natDegree_mul_le.trans (Nat.add_le_add ha hb)
private theorem pow (ha : Bound47 a i) (d : ℕ) : Bound47 (a^d) (d*i) := by
  unfold Bound47
  rw [natDegree_pow]; exact Nat.mul_le_mul_left _ ha
private theorem deriv (ha : Bound47 a i) : Bound47 a.derivative i :=
  (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ha)
end Bound47

theorem fix_degree (w : K) (hw : w∈S) : (j.fixP w).natDegree≤40000000 := by
  have a : Bound47 (f.a w) 308000 := f.ad w hw
  have b : Bound47 (f.b w) 308000 := f.bd w hw
  have h : Bound47 f.H 2097152 := f.hu
  have t : Bound47 g.t 616000 := g.td
  have M : Bound47 Ndom 2097152 := locator_degree.le
  have μ : Bound47 (C (Ndom.coeff 1)) 0 := (natDegree_C _).le
  have y : Bound47 j.ys 113712 := j.ybound
  have e : Bound47 j.e 100861 := j.ed ⟨w,hw⟩
  have m : Bound47 (j.mz w) 100861 := j.mz_deg w
  have G : Bound47 j.G 625149 := by
    have d := j.gd
    unfold Bound47 at *
    omega
  have u := a.mul (h.mul b)
  have d := (((e.pow 4).mul u.deriv).mul (M.pow 2)).add ((G.pow 4).mul (u.mul M).deriv)
  have z := (d.pow 2).mul (t.pow 4)
  have c := ((((μ.pow 2).mul (a.pow 4)).mul (G.pow 8)).mul (h.pow 4)).mul (m.pow 4)
  have p := (e.pow 4).mul (c.add (((u.deriv.mul d).mul (M.pow 2)).mul (t.pow 4)))
  have test := (y.mul p).add ((M.mul (e.pow 4)).mul z)
  have f0 := (((test.mul y).mul M).mul h).mul (t.pow 4)
  unfold Bound47 at f0
  exact f0.trans (by decide)

end Square.Frame

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGFixDegree47

-- Source unit FourthGPick47.lean
section UnitOfFourthGPick47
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

open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g : s.Square} {r : f.Rich} {l : g.Prepared r} (j : Frame l)
theorem test_row (w z : K) (hz : z∈S) (eq : j.num z*j.den w=j.num w*j.den z) :
    denominator (f.a z)∣j.fixP w*f.b z ∧ denominator (f.a z)∣j.fixP w*f.c z := by
  let d := denominator (f.a z)
  let t := j.test w*j.ys*Ndom
  have b : d∣t*g.t^2*(f.H*f.b z) :=
    test_row47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z) (j.num w) (j.den w) (f.an z hz) eq
  have f0 : j.fixP w=t*g.t^2*f.H*g.t^2 := by change t*f.H*g.t^4=_;ring
  obtain ⟨k,_,ka,_⟩ := deflate47 (f.a z) (f.an z hz)
  have da : d∣f.a z := ⟨k,by rw [mul_comm];exact ka.symm⟩
  have row := (s.eq_row z hz).1
  rw [g.dn] at row
  rw [f0]
  constructor
  · rw [show t*g.t^2*f.H*g.t^2*f.b z=t*g.t^2*(f.H*f.b z)*g.t^2 by ring]
    exact dvd_mul_of_dvd_left b _
  · rw [show t*g.t^2*f.H*g.t^2*f.c z=f.H*(t*g.t^2*(g.t^2*f.c z)) by ring,←row,mul_add (t*g.t^2),
      ←mul_assoc (t*g.t^2) (f.H*f.b z)]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left da _) _) (dvd_mul_of_dvd_left b _)) _

include j in
theorem pick (h : f.GHard47) (hq : q=1∨q=2) (hs : 10000000000≤ S.card) (wide : f.Wider) :
    ∃ U⊆S, 500000000≤ U.card ∧ ∃A : K[X],A≠0 ∧ A.natDegree≤308000 ∧
       ∀z∈U,Trim47 (peak49 f) A (f.a z) (f.b z) (f.c z) := by
  obtain ⟨T,ts,tc,e⟩ := j.cross h hq hs
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0< T.card by omega)
  have deg := j.fix_degree w (ts hw)
  obtain ⟨U,ut,uc,A,an,ap,core⟩ :=
    h.1.select_gcd ts (fun z hz => f.an z (ts hz)) _ (j.fix_ne w (ts hw)) (by omega)
  have us := ut.trans ts
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0< U.card by omega)
  have ad := (natDegree_le_of_dvd (core x hx).1 (f.an x (us hx))).trans (f.ad x (us hx))
  refine ⟨U,us,by omega,A,an,ad.trans (by decide),?_⟩
  intro z hz
  obtain ⟨b,c⟩ := j.test_row w z (us hz) (e z (ut hz) w hw)
  have gap : (f.a z).natDegree ≤ (denominator (f.a z)).natDegree + peak49 f := by
    have le : (f.a z).natDegree-(denominator (f.a z)).natDegree ≤ peak49 f :=
      Finset.le_sup (f:=fun y=>(f.a y).natDegree-(denominator (f.a y)).natDegree) (us hz)
    omega
  exact trim47 (f.an z (us hz)) ((f.ad z (us hz)).trans (by decide))
    ((f.bd z (us hz)).trans (by decide)) gap
    ap (core z hz).1 (core z hz).2 b c

end Square.Frame

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGPick47

-- Source unit FourthMatrixPrimitive47.lean
section UnitOfFourthMatrixPrimitive47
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

def Prim : Prop :=
  ∀ c : K[X], c∣s.D → (∀i,c∣s.u i) → (∀i,c∣s.v i) → IsUnit c
private theorem drop_deg {c g : K[X]} (cn : c≠0) : g.natDegree≤(c*g).natDegree := by
  by_cases n : g=0
  · simp [n]
  rw [natDegree_mul cn n]
  omega

theorem primitive (flat : ∀ i,s.T i=0) :
    ∃ r : f.Span47, (∀i,r.T i=0) ∧ r.Prim := by
  classical
  let pred (n : ℕ) := ∃ t : f.Span47,(∀i,t.T i=0) ∧ t.D.natDegree=n
  have someP : ∃n,pred n := ⟨_,s,flat,rfl⟩
  obtain ⟨t,tflat,te⟩ := Nat.find_spec someP
  refine ⟨t,tflat,?_⟩
  intro c cd cu cv
  obtain ⟨m,md⟩ := cd
  choose u ue using cu
  choose v ve using cv
  have cn : c≠0 := by intro h;apply t.dn;rw [md,h,zero_mul]
  have mn : m≠0 := by intro h;apply t.dn;rw [md,h,mul_zero]
  let U := fun i => m*(f.recv i)^2+f.H^2*u i
  let V := fun i => m*(f.recv i)^4+f.H^3*v i
  have eU (i : Fin 2) : t.U i=c*U i := by
    rw [t.ui,ue,md];unfold U;ring
  have eV (i : Fin 2) : t.V i=c*V i := by
    rw [t.vi,ve,md];unfold V;ring
  have mdg := t.dd
  rw [md,natDegree_mul cn mn] at mdg
  let r : f.Span47 := ⟨m,mn,by omega,U,V,u,v,fun i =>
    (drop_deg cn).trans (by rw [←eU];exact t.ud i),fun i =>
    (drop_deg cn).trans (by rw [←eV];exact t.vd i),fun _ => rfl,fun _ => rfl⟩
  have rf (i : Fin 2) : r.T i=0 := by
    have d := tflat i
    rw [T,md,ue,show c*m*(c*u i)=c^2*(m*u i) by ring,derivative_mul,
       derivative_square,zero_mul,zero_add] at d
    exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ cn)
  have bd : Nat.find someP ≤ m.natDegree := Nat.find_min' someP ⟨r,rf,rfl⟩
  rw [md,natDegree_mul cn mn] at te
  apply isUnit_iff_degree_eq_zero.mpr
  rw [degree_eq_natDegree cn,show c.natDegree=0 by omega]
  rfl

theorem flat_factor (flat : ∀ i,s.T i=0) :
    ∃ d k : K[X], d≠0 ∧ s.D=d*k^2 ∧ ∀ i,d∣s.u i := by
  let g := EuclideanDomain.gcd s.D s.D.derivative
  have gd : g ∣ s.D := EuclideanDomain.gcd_dvd_left _ _
  have ge : g ∣ s.D.derivative := EuclideanDomain.gcd_dvd_right _ _
  have gn : g≠0 := by intro h;rw [h] at gd;exact s.dn (zero_dvd_iff.mp gd)
  have gf : g.derivative=0 := by
    have eg := congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab s.D s.D.derivative)
    simp only [derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
    have dg : g∣g.derivative := by
      change g∣(EuclideanDomain.gcd s.D s.D.derivative).derivative
      rw [eg]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left ge _) (dvd_mul_of_dvd_left gd _))
        (dvd_mul_of_dvd_left ge _)
    by_cases h : g.natDegree=0
    · exact derivative_of_natDegree_zero h
    by_contra nz
    exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz)
  obtain ⟨k,ke⟩ := (derivative_eq_zero_iff_sq _).mp gf
  obtain ⟨d,de⟩ := gd
  refine ⟨d,k,fun h => s.dn (by rw [de,h,mul_zero]),by rw [de,ke,mul_comm],?_⟩
  intro i
  have u := flat i
  rw [T,derivative_mul] at u
  have sv : s.D∣s.D.derivative*s.u i := by
    rw [(eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)]
    exact dvd_mul_right _ _
  have e : s.D∣g*s.u i := by
    unfold g
    rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm s.D.derivative]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left sv _)
  rw [de] at e
  exact (mul_dvd_mul_iff_left gn).mp e

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixPrimitive47

-- Source unit FourthMatrixClean47.lean
section UnitOfFourthMatrixClean47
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
theorem generic_labels {D : K[X]} (dn : D≠0) (F : K → K[X]) (S : Finset K)
    (pair : ∀{z y : K}, z≠y → ∀{x : K[X]},x∣D → x∣F z → x∣F y → IsUnit x) :
    ∃ U⊆S, S.card≤ U.card+D.natDegree ∧ ∀ z∈U, IsCoprime D (F z) := by
  classical
  let G : K→ K[X] := fun z => EuclideanDomain.gcd D (F z)
  let E := S.filter fun z => ¬IsCoprime D (F z)
  have gD (z : K) : G z ∣ D := EuclideanDomain.gcd_dvd_left _ _
  have gF (z : K) : G z ∣ F z := EuclideanDomain.gcd_dvd_right _ _
  have nz (z : K) : G z≠0 := by
    intro e
    have := gD z
    rw [e] at this
    exact dn (zero_dvd_iff.mp this)
  have pos (z : K) (hz : z∈E) : 1≤(G z).natDegree := by
    by_contra! h
    apply (Finset.mem_filter.mp hz).2
    apply EuclideanDomain.gcd_isUnit_iff.mp
    change IsUnit (G z)
    apply isUnit_iff_degree_eq_zero.mpr
    rw [degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
    rfl
  have dvd : (∏ z∈E,G z) ∣ D := by
    apply Finset.prod_dvd_of_coprime _ (fun z _ => gD z)
    intro z _ y _ h
    apply EuclideanDomain.gcd_isUnit_iff.mp
    have l : EuclideanDomain.gcd (G z) (G y) ∣ G z := EuclideanDomain.gcd_dvd_left _ _
    have r : EuclideanDomain.gcd (G z) (G y) ∣ G y := EuclideanDomain.gcd_dvd_right _ _
    exact pair h (l.trans (gD z)) (l.trans (gF z)) (r.trans (gF y))
  have cap := natDegree_le_of_dvd dvd dn
  rw [natDegree_prod _ _ (fun z _ => nz z)] at cap
  have size := (Finset.sum_le_sum pos).trans cap
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at size
  refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
  · exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
  exact by_contra fun h => b (Finset.mem_filter.mpr ⟨a,h⟩)


theorem clean_rows (pr : s.Prim) (hq : q=1∨q=2)
    {d : K[X]} (dn : d≠0) (de : d∣s.D) (du : ∀ i,d∣s.u i) :
    ∃ U⊆S, S.card≤ U.card+d.natDegree ∧
      ∀ z∈U, d∣f.a z := by
  have pair {z y : K} (h : z≠y) {x : K[X]} (xd : x∣d) (xz : x∣s.vz z)
      (xy : x∣s.vz y) : IsUnit x := by
    have dif : IsUnit (zc47 q z^2-zc47 q y^2) := by
      have e : zc47 q z^2-zc47 q y^2=(zc47 q z-zc47 q y)^2 := by
        rw [sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
      rw [e]
      exact (zc47_unit hq h).pow _
    have xv : x∣s.v 1 := by
      have d0 := dvd_sub xz xy
      rw [vz,vz,part,part,show s.v 0+zc47 q z^2*s.v 1-(s.v 0+zc47 q y^2*s.v 1)=
        (zc47 q z^2-zc47 q y^2)*s.v 1 by ring] at d0
      obtain ⟨a,e⟩ := dif.exists_right_inv
      exact d0.trans ⟨a,by rw [mul_right_comm,e,one_mul]⟩
    refine pr x (xd.trans de) (fun i => xd.trans (du i)) ?_
    intro i
    fin_cases i
    · have h0 := dvd_sub xz (dvd_mul_of_dvd_right xv (zc47 q z^2))
      rw [vz,part,show s.v 0+zc47 q z^2*s.v 1-zc47 q z^2*s.v 1=s.v 0 by ring] at h0
      exact h0
    · exact xv
  obtain ⟨U,sub,large,good⟩ := generic_labels dn s.vz S pair
  refine ⟨U,sub,large,?_⟩
  intro z hz
  have dv := de.trans (s.vz_dvd z (sub hz))
  have uz : d∣s.uz z := dvd_add (du 0) (dvd_mul_of_dvd_right (du 1) _)
  apply (good z hz).dvd_of_dvd_mul_right
  simpa only [add_sub_cancel_right] using dvd_sub dv (dvd_mul_of_dvd_right uz (f.b z))

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixClean47

-- Source unit FourthMatrixFactors47.lean
section UnitOfFourthMatrixFactors47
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

theorem cramer_col (A : Matrix (Fin 4) (Fin 4) K[X]) (B : Fin 4 → K[X])
    (D : K[X]) (a : ∀ i,D∣A i 0) (b : ∀ i,D∣A i 1)
    (j : Fin 4) : D∣A.cramer B j := by
  rw [Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  by_cases e : j=0
  · have u : (1:Fin 4)≠j := by rw [e];decide
    have d : D∣A.updateCol j B (σ 1) 1 := by rw [Matrix.updateCol_ne u];exact b _
    exact d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have d : D∣A.updateCol j B (σ 0) 0 := by rw [Matrix.updateCol_ne (Ne.symm e)];exact a _
  exact d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))

theorem cramer_value (A : Matrix (Fin 4) (Fin 4) K[X]) (B V : Fin 4 → K[X])
    (D : K[X]) (h : ∀ i, A i ⬝ᵥ V=D*B i) (j : Fin 4) :
    A.det*V j=D*A.cramer B j := by
  have v : A *ᵥ V=D • B := funext h
  have w := congrArg (fun x => A.adjugate *ᵥ x) v
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_smul,←Matrix.cramer_eq_adjugate_mulVec] at w
  exact congrFun w j

theorem clear_denom (pr : s.Prim) {E : K[X]}
    (du : ∀i,s.D∣E*s.u i) (dv : ∀i,s.D∣E*s.v i) : s.D∣E := by
  obtain ⟨g,r,t,gn,cop,e,e'⟩ := split_pair (A:=s.D) (B:=E) (Or.inl s.dn)
  have reduce {x : K[X]} (h : s.D∣E*x) : r∣x := by
    rw [e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
    exact cop.dvd_of_dvd_mul_left h
  have ru := pr r (by rw [e]; exact dvd_mul_left _ _)
      (fun i => reduce (du i)) (fun i => reduce (dv i))
  rw [e,e']
  exact mul_dvd_mul_left _ ru.dvd

theorem clear_denom_times (pr : s.Prim) {E d : K[X]}
    (de : d∣s.D) (sd : ∀i,d∣s.u i)
    (du : ∀i,s.D∣E*s.u i) (dv : ∀i,s.D*d∣E*s.v i) : s.D*d∣E := by
  obtain ⟨t,te⟩ := s.clear_denom pr du (fun i => (dvd_mul_right _ _).trans (dv i))
  have tv (i : Fin 2) : d∣t*s.v i := by
    have h := dv i
    rw [te,mul_assoc,mul_dvd_mul_iff_left s.dn] at h
    exact h
  obtain ⟨g,r,w,gn,cop,e,e'⟩ := split_pair (A:=d) (B:=t)
    (Or.inl (fun h => s.dn (zero_dvd_iff.mp (h ▸ de))))
  have rd : r∣d := by rw [e];exact dvd_mul_left _ _
  have ru := pr r (rd.trans de) (fun i => rd.trans (sd i)) (fun i => by
    have h := tv i
    rw [e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
    exact cop.dvd_of_dvd_mul_left h)
  rw [te,e,e']
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ ru.dvd)

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixFactors47

-- Source unit FourthMatrixMul47.lean
section UnitOfFourthMatrixMul47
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

def localV : Fin 4 → K[X] := ![s.v 0,s.v 1,s.u 0,s.u 1]
def mainV : Fin 4 → K[X] := ![s.V 0,s.V 1,f.H*s.U 0,f.H*s.U 1]

theorem local_dvd (z : K) (hz : z∈S) : s.D∣f.row z ⬝ᵥ s.localV := by
  convert (s.eq_row z hz).2 using 1
  simp [row,localV,part,dotProduct,Fin.sum_univ_four]
  ring
theorem main_eq (z : K) (hz : z∈S) :
    f.row z ⬝ᵥ s.mainV=s.D*f.c z := by
  rw [←(s.eq_row z hz).1]
  simp [row,mainV,part,dotProduct,Fin.sum_univ_four]
  ring

theorem det_cover (pr : s.Prim) {d : K[X]} (de : d∣s.D) (du : ∀i,d∣s.u i)
    (A : Matrix (Fin 4) (Fin 4) K[X])
    (rows : ∀i,∃z∈S,A i=f.row z ∧ d∣f.a z) : s.D*d∣A.det := by
  choose z hz e using rows
  have d0 (i : Fin 4) : d∣A i 0 := by rw [(e i).1];exact (e i).2
  have d1 (i : Fin 4) : d∣A i 1 := by rw [(e i).1];exact dvd_mul_of_dvd_right (e i).2 (C ((z i)^q)^4)
  have ex (i : Fin 4) : s.D∣A i ⬝ᵥ s.localV := by rw [(e i).1];exact s.local_dvd _ (hz i)
  choose B sol using ex
  have dv (j : Fin 4) : s.D*d∣A.det*s.localV j := by
    rw [cramer_value A B s.localV s.D sol j]
    exact mul_dvd_mul_left _ (cramer_col A B d d0 d1 j)
  apply s.clear_denom_times pr de du
  · intro i; fin_cases i
    · exact (dvd_mul_right _ _).trans (dv 2)
    · exact (dvd_mul_right _ _).trans (dv 3)
  · intro i; fin_cases i
    · exact dv 0
    · exact dv 1

theorem det_bounds {d : K[X]} (A : Matrix (Fin 4) (Fin 4) K[X])
    (an : A.det≠0) (rows : ∀i,∃z∈S,A i=f.row z) (div : s.D*d∣A.det) :
    (s.D*d).natDegree≤1232000 ∧
    (∀ i,(d*s.U i).natDegree≤3338298) ∧ (∀ i,(d*s.V i).natDegree≤5426300) := by
  choose z hz e using rows
  let B : Fin 4 → K[X] := fun i => f.c (z i)
  have m (i : Fin 4) : A i ⬝ᵥ s.mainV=s.D*B i := by rw [e];exact s.main_eq _ (hz i)
  have u := cramer_degree A B
    (fun i j => by rw [e i];exact f.row_degree _ (hz i) _)
    (fun i => f.cd _ (hz i))
  refine ⟨(natDegree_le_of_dvd div an).trans u.1,?_⟩
  obtain ⟨r,re⟩ := div
  have rn : r≠0 := by intro h;rw [re,h,mul_zero] at an;exact an rfl
  have deg (j : Fin 4) : (d*s.mainV j).natDegree≤5426300 := by
    have g := cramer_value A B s.mainV s.D m j
    rw [re,mul_assoc s.D,mul_assoc s.D] at g
    have g := mul_left_cancel₀ s.dn g
    have dg := u.2 j
    rw [←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
    by_cases h : d*s.mainV j=0
    · simp [h]
    rw [natDegree_mul rn h] at dg
    omega
  have low (p : K[X]) (h : (d*(f.H*p)).natDegree≤5426300) :
       (d*p).natDegree≤3338298 := by
    by_cases n : d*p=0
    · simp [n]
    rw [mul_left_comm,natDegree_mul f.hn n] at h
    have := f.hd
    omega
  constructor
  · intro i;fin_cases i
    · exact low _ (deg 2)
    · exact low _ (deg 3)
  · intro i;fin_cases i
    · exact deg 0
    · exact deg 1

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixMul47

-- Source unit FourthMatrixNormalize47.lean
section UnitOfFourthMatrixNormalize47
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

theorem normalizeSquare (hq : q=1∨q=2) (hs : 1000000000≤ S.card)
    (flat : ∀i,s.T i=0) :
    (∃U:Finset K,∃sub:U⊆S,600000000≤ U.card ∧ (f.restrict sub).Dependent) ∨
    ∃s':f.Span47,∃T:K[X],s'.D=T^2 ∧ (∀i,s'.T i=0) := by
  obtain ⟨r,rf,rp⟩ := s.primitive flat
  obtain ⟨d,k,dn,eq,du⟩ := r.flat_factor rf
  have de : d∣r.D := ⟨_,eq⟩
  obtain ⟨U,sub,large,da⟩ := r.clean_rows rp hq dn de du
  by_cases e : (f.restrict sub).Dependent
  · have := (natDegree_le_of_dvd de r.dn).trans r.dd
    exact Or.inl ⟨U,sub,by omega,e⟩
  right
  obtain ⟨A,an,rows⟩ := (f.restrict sub).select_rows e
  have full (i : Fin 4) : ∃z∈S,A i=f.row z ∧ d∣f.a z := by
    obtain ⟨z,hz,g⟩ := rows i
    exact ⟨z,sub hz,g,da z hz⟩
  have dv := r.det_cover rp de du A full
  have bd := r.det_bounds A an (fun i => by
    obtain ⟨z,hz,g,_⟩ := full i
    exact ⟨z,hz,g⟩) dv
  let t : f.Span47 :=
    ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i => d*r.U i,fun i => d*r.V i,
     fun i => d*r.u i,fun i => d*r.v i,bd.2.1,bd.2.2,
     fun i => by rw [r.ui];ring,fun i => by rw [r.vi];ring⟩
  refine ⟨t,d*k,?_,?_⟩
  · change r.D*d=(d*k)^2
    rw [eq];ring
  intro i
  change (r.D*d*(d*r.u i)).derivative=0
  have h : (r.D*r.u i).derivative=0 := rf i
  rw [show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
       derivative_square,h,zero_mul,mul_zero,zero_add]

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixNormalize47

-- Source unit FourthGCramer47.lean
section UnitOfFourthGCramer47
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
theorem trimmed_cramer47 {U : Finset K} (sub : U⊆S) (nd : ¬(f.restrict sub).Dependent)
    {width:ℕ} (A : K[X]) (cut : ∀z∈U,Trim47 width A (f.a z) (f.b z) (f.c z)) :
    ∃D : K[X], D≠0 ∧ D.natDegree≤616000+2*min width (308000-A.natDegree) ∧
       (∀ i,s.D∣D*(A*s.V i)) ∧ (∀i,s.D∣D*(f.H*s.U i)) := by
  obtain ⟨M,mn,row0⟩ := (f.restrict sub).select_rows nd
  change ∀i,∃z∈U,M i=f.row z at row0
  choose z hz e using row0
  have tr (i : Fin 4) := cut _ (hz i)
  unfold Trim47 at tr
  choose u a b c un ae be ce ad bd using tr
  let t (i : Fin 4) := C ((z i)^q)
  let B : Matrix (Fin 4) (Fin 4) K[X] := Matrix.of fun i =>
    ![a i,t i^4*a i,b i,t i^2*b i]
  let d : Fin 4 → K[X] := ![A,A,1,1]
  have mat : M=diagonal u*B*diagonal d := by
    ext i j : 2
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,e i]
    fin_cases j <;> simp [row,d,B,t,ae i,be i] <;> ring
  have bn : B.det≠0 := by
    intro n
    exact mn (by rw [mat,Matrix.det_mul,Matrix.det_mul,n,mul_zero,zero_mul])
  have dg : B.det.natDegree≤616000+2*min width (308000-A.natDegree) := by
    let r := min width (308000-A.natDegree)
    apply (det_degree B ![r,r,308000,308000] ?_).trans (by simp [Fin.sum_univ_four,r];omega)
    intro i j
    have low (m : ℕ) (p : K[X]) (k : ℕ) (pd : p.natDegree≤ k) :
        (t i^m*p).natDegree≤ k := by
      apply natDegree_mul_le.trans
      unfold t
      rw [←map_pow,natDegree_C,zero_add];exact pd
    fin_cases j
    · exact ad i
    · exact low 4 _ _ (ad i)
    · exact bd i
    · exact low 2 _ _ (bd i)
  let V : Fin 4 → K[X] := ![A*s.V 0,A*s.V 1,f.H*s.U 0,f.H*s.U 1]
  have eq (i : Fin 4) : B i ⬝ᵥ V=s.D*c i := by
    have r := (s.eq_row (z i) (sub (hz i))).1
    rw [ae i,be i,ce i] at r
    simp only [part] at r
    simp [B,V,t,dotProduct,Fin.sum_univ_four,-map_pow]
    apply mul_left_cancel₀ (un i)
    linear_combination r
  have dv (j : Fin 4) : s.D∣B.det*V j := ⟨_,cramer_value B c V s.D eq j⟩
  refine ⟨B.det,bn,dg,?_,?_⟩
  · intro i;fin_cases i
    · exact dv 0
    · exact dv 1
  · intro i;fin_cases i
    · exact dv 2
    · exact dv 3

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGCramer47

-- Source unit FourthGClose47.lean
section UnitOfFourthGClose47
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

open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g : s.Square} {r : f.Rich} {l : g.Prepared r} (j : Frame l)
private theorem cutFactor {H l G e B m d : K[X]} (sq : Squarefree H) (hl : H*l=Ndom)
    (h : d∣B*m^8*H^5) (g : d∣G^8*m^8) :
    d∣B*m^8*(G^4+Ndom*e^4)^5 := by
  let c := gcd H (G^8)
  have hc : c∣H := gcd_dvd_left _ _
  have cs := Squarefree.squarefree_of_dvd hc sq
  have cg : c∣G := (cs.dvd_pow_iff_dvd (by decide : 8≠0)).mp (gcd_dvd_right _ _)
  have cy : c∣G^4+Ndom*e^4 :=
    dvd_add (cg.trans (dvd_pow_self _ (by decide : 4≠0)))
      (dvd_mul_of_dvd_left (hc.trans ⟨l,hl.symm⟩) _)
  have g' : d∣B*m^8*G^8 := g.trans ⟨B,by ring⟩
  have b : d∣B*m^8*gcd (H^5) (G^8) := (dvd_gcd h g').trans (gcd_mul_left' _ _ _).dvd
  exact b.trans (mul_dvd_mul_left _
     (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd cy 5)))

private theorem pay_w (z : K) (D A : K[X])
    (dv : ∀ i,s.D∣D*(A*s.V i)) (du : ∀i,s.D∣D*(f.H*s.U i)) :
    s.D^2∣D^2*A*f.H^5*s.wz z := by
  have w (i : Fin 2) : s.D^2∣D^2*A*f.H^5*s.W i := by
    obtain ⟨v,ve⟩ := dv i
    obtain ⟨u,ue⟩ := du i
    refine ⟨A*u^2+D*f.H^2*v,?_⟩
    calc
      _ = D^2*A*f.H^2*(f.H^3*s.W i) := by ring
      _ = A*(D*(f.H*s.U i))^2+D*f.H^2*s.D*(D*(A*s.V i)) := by rw [s.W_eq];ring
      _ = _ := by rw [ue,ve];ring
  unfold wz part
  rw [mul_add,mul_left_comm _ (zc47 q z^2)]
  exact dvd_add (w 0) (dvd_mul_of_dvd_right (w 1) _)

theorem final_bound (z : K) (D A : K[X])
    (dv : ∀ i,s.D∣D*(A*s.V i)) (du : ∀i,s.D∣D*(f.H*s.U i)) :
    g.t^4∣D^2*A*j.ys^6*(j.mz z)^8 := by
  have w0 := pay_w z D A dv du
  rw [g.dn,←pow_mul] at w0
  have w : g.t^4∣D^2*A*j.ys*(j.mz z)^8*f.H^5 := by
    refine w0.trans ⟨r.l*(j.mz z)^4,?_⟩
    have e := j.mw z
    linear_combination -D^2*A*f.H^5*(j.mz z)^4*e
  have u := l.p.aadv g z
  rw [j.az] at u
  have a := pow_dvd_pow_of_dvd u 4
  rw [←pow_mul,mul_pow] at a
  have y := cutFactor (e:=j.e) f.hs r.hl w (G:=j.G) a
  change g.t^4∣D^2*A*j.ys*(j.mz z)^8*j.ys^5 at y
  convert y using 1
  ring

include j in
theorem close (D A : K[X]) (dn : D≠0) (an : A≠0) (dd : D.natDegree≤616000+2*min (peak49 f) (308000-A.natDegree))
    (ad : A.natDegree≤308000) (dv : ∀ i,s.D∣D*(A*s.V i)) (du : ∀i,s.D∣D*(f.H*s.U i)) :
    False := by
  obtain ⟨z,hz,_,b⟩ := j.volume
  have n := j.mz_ne z hz
  have d2 := pow_ne_zero 2 dn
  have da := mul_ne_zero d2 an
  have y6 := pow_ne_zero 6 (show j.ys≠0 from j.yn)
  have d := natDegree_le_of_dvd (j.final_bound z D A dv du)
    (mul_ne_zero (mul_ne_zero da y6) (pow_ne_zero 8 n))
  rw [natDegree_mul (mul_ne_zero da y6) (pow_ne_zero 8 n),
      natDegree_mul da y6,natDegree_mul d2 an,natDegree_pow,natDegree_pow,
      natDegree_pow,natDegree_pow] at d
  have td : g.t.natDegree≤616000 := g.td.trans (by decide)
  change 3*peak49 f+6*j.ys.natDegree+4194304+8*(j.mz z).natDegree≤175000+8*g.t.natDegree at b
  omega

end Square.Frame

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGClose47
