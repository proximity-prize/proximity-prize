import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option Elab.async false

set_option linter.all false

section UnitBlendPatch60
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix B6407Prefix.Jet49 FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem jetVar {A h f J:BiPoly L} {y:Fr} (s:ℕ) (c:L) (ah:h=C X*A+J)
  (yy:high 0 y) (hit:high 1 (y+φ (C c)))
  (ord:high (s+1) (V(y) h)) (res:high (s+2) (V(y) J))
  (slope:V(y) h*d.d1 y=V(y) f):
  high (3*s+4) (V(y) h^3*d.d2 y+V(y) (modQ A f h c)):=by
  have two:=(regular12 N yy).2
  have t:=markTaylor N c hit
  have he:V(y) h=φ X*V(y) A+V(y) J:=by
   simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
  have hi:high s (V(y) A):=by
   apply peel
   have ee:φ X*V(y) A=V(y) h+V(y) J:=by
    rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[ee];exact ord.add (res.down (by omega))
  have rs:=high.mul (high.pow res 2) two
  have hs:=high.mul (high.pow hi 2) t
  have z:=high.mul ord (high.add (high.down rs (show s*2+3≤(s+2)*2+0 by omega)) hs)
  rw[show s+1+(s*2+3)=3*s+4 by omega] at z
  convert z using 1
  rw[modQ,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[←slope,he]
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y J*
   (φ X*eval₂ φ y A+eval₂ φ y J)*d.d2 y)*CharTwo.two_eq_zero (R:=Fr)
variable {h f B g:BiPoly L} {a b c:L[X]} {α:L} {m e:ℕ}
theorem peak3 [Fintype I] (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4)
 (b0:X∣b) (tag:I→ Prop) (y:I→ Fr) (r:I→ℕ)
 (hy:∀i,tag i→ high 0 (y i)∧high 1 (y i+φ (C α)))
 (ord:∀i,tag i→ high (r i) (V(y i) h)) (pos:∀i,tag i→ 3≤r i)
 (i:I) (hi:tag i) (exact3:¬high 4 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree≤4∧h=C X*A+J∧∀j,tag j→ high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=valSum src 1 (hy i hi).2 ((ord i hi).down (by have:=pos i hi;omega))
  rw[scalarVal src] at t
  simpa only [pow_one] using unpoly t
 have m3:X^2∣b→ ¬X^4∣h.eval (C α):=by
  intro b2 z
  apply exact3
  have p1:=(hpoly b2).mul ((hy i hi).2.pow 2)
  have p2:=(high.basic a).mul ((hy i hi).2.pow 4)
  have p:=(p1.down (show 4≤_ by decide)).add (p2.down (by decide))
  rw[crossSum src,scalarVal src] at p
  have w:=p.add (hpoly z)
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at w
 obtain ⟨T,te,peak⟩:=valPeak src b0 m3 tag y r hy ord
 obtain ⟨A,ad,eq⟩:=liftRestCore src hd b0 h0 te
 refine ⟨A,_,ad,eq,?_⟩
 intro j hj
 have q:=(high.basic a).mul (peak j hj)
 rw[zero_add] at q
 simpa only [liftRest,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
theorem peak1 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4)
 (tag:I→ Prop) (y:I→ Fr) (r:I→ℕ)
 (hy:∀i,tag i→ high 0 (y i)∧high 1 (y i+φ (C α)))
 (ord:∀i,tag i→ high (r i) (V(y i) h)) (pos:∀i,tag i→ 1≤r i)
 (i:I) (hi:tag i) (exact1:¬high 2 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree≤4∧h=C X*A+J∧∀j,tag j→ high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=valSum src 1 (hy i hi).2 ((ord i hi).down (pos i hi))
  rw[scalarVal src] at t
  simpa only [pow_one] using unpoly t
 have t:h.map (evalRingHom 0)=(C (a.eval 0))*(X+C α)^4+C (b.eval 0)*(X+C α)^2:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow] at h0
  have e:c.eval 0=a.eval 0*α^4+b.eval 0*α^2:=by
   rw[add_comm,←CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
  rw[src]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    coe_evalRingHom,e]
  have sq (p q:L[X]):(p+q)^2=p^2+q^2:=by
   linear_combination (p*q)*CharTwo.two_eq_zero (R:=L[X])
  rw[show (X+C α)^4=((X+C α)^2)^2 by ring,sq,sq,map_add,map_mul,map_mul,map_pow,map_pow];ring
 obtain ⟨A,ad,eq⟩:=splitH_fact hd
 refine ⟨A,_,ad,eq,?_⟩
 intro j hj
 have lo:r j≤1:=by
  by_contra! z
  apply exact1
  have v:high 1 (y i+y j):=by
   have k:=(hy i hi).2.add (hy j hj).2
   rwa [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at k
  have u:=((high.basic b).mul (v.pow 2)).add (((high.basic a).mul (v.pow 4)).down (by decide))
  rw[crossSum src] at u
  have k:=u.add ((ord j hj).down (by omega))
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at k
 rw[splitH,←Polynomial.map_map,t]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
   map_mul,map_pow,map_add,coe_eval₂RingHom,eval₂_X,eval₂_C]
 exact (((high.basic (C (a.eval 0))).mul ((hy j hj).2.pow 4)).down (by omega)).add
       (((high.basic (C (b.eval 0))).mul ((hy j hj).2.pow 2)).down (by omega))
end Blend
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitBlendPatch60

section UnitBlendPlace60
section
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix B6407Prefix.Jet49 FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f B g:BiPoly L} {a b c:L[X]} {m e:ℕ}
include N in
theorem markPaid [Fintype I] (α:L) (P Q:I→ L[X]) (y:I→ Fr) (r:I→ℕ) (w:ℕ)
 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4) (fd:f.natDegree≤5)
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (val:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0∨w=2∨w=4∧X∣b)
 (win:∀i,(P i).eval 0=α*(Q i).eval 0→ w≤r i+1):
 ∃J:BiPoly L,J.natDegree≤13∧∀i,(P i).eval 0=α*(Q i).eval 0→
  high (2*r i+w) (V(y i) h^3*d.d2 (y i)+V(y i) J):=by
 let tag:=fun i=>(P i).eval 0=α*(Q i).eval 0
 have hy (i:I) (hi:tag i):high 0 (y i)∧high 1 (y i+φ (C α)):=finiteHit (Or.inr (qn i)) hi (rep i)
 by_cases ex:∃i,tag i∧r i<w
 case neg=>
  refine ⟨0,by simp,fun i hi=>?_⟩
  have h:w≤r i:=le_of_not_gt (fun t=>ex ⟨i,hi,t⟩)
  rw[map_zero,add_zero]
  exact (((val i).pow 3).mul (regular12 N (hy i hi).1).2).down (by omega)
 obtain ⟨i,hi,lt⟩:=ex
 have u:=win i hi
 have patch:∃A J:BiPoly L,A.natDegree≤4∧h=C X*A+J∧∀j,tag j→ high (r j+1) (V(y j) J):=by
  rcases wd with rfl|rfl|⟨rfl,b0⟩
  ·omega
  ·exact peak1 src hd tag y r hy (fun j _=>val j) (fun j ht=>by have:=win j ht;omega) i hi
    (by simpa only [show r i+1=2 by omega] using top i)
  ·exact peak3 src hd b0 tag y r hy (fun j _=>val j) (fun j ht=>by have:=win j ht;omega) i hi
    (by simpa only [show r i+1=4 by omega] using top i)
 obtain ⟨A,J,ad,eq,res⟩:=patch
 refine ⟨_,modQ_degree α ad fd hd,?_⟩
 intro j hj
 have z:=win j hj
 have lo:2≤w:=by rcases wd with h|h|h<;>omega
 exact (jetVar N (r j-1) α eq (hy j hj).1 (hy j hj).2 ((val j).down (by omega))
    ((res j hj).down (by omega)) (slo j)).down (by omega)
include N in
theorem corr [Fintype I] (α:L) (P Q:I→ L[X]) (y:I→ Fr) (r k:I→ℕ) (w:ℕ)
 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4) (fd:f.natDegree≤5)
 (gd:g.natDegree≤m) (bd:B.natDegree≤e) (room:2*m+14≤e)
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (recov:∀i,V(y i) B=V(y i) g^2*(V(y i) h^3*d.d2 (y i)))
 (val:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0∨w=2∨w=4∧X∣b)
 (win:∀i,(P i).eval 0=α*(Q i).eval 0→ w≤r i+1)
 (ke:∀i,k i=2*r i+(if (P i).eval 0=α*(Q i).eval 0 then w else 0)):
 Corrections g B m e P Q (fun i=>rootMultiplicity 0 (form g m (P i) (Q i))) k:=by
 obtain ⟨J,jd,bill⟩:=markPaid N α P Q y r w src hd fd qn rep slo val top wd win
 have hn (i:I):Q i≠0:=by intro z;exact qn i (by rw[z,eval_zero])
 have dv (i:I):X^(rootMultiplicity 0 (form g m (P i) (Q i)))∣form g m (P i) (Q i):=by
  simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd (form g m (P i) (Q i)) 0
 intro i
 by_cases hit:(P i).eval 0=α*(Q i).eval 0
 ·obtain ⟨sz,dv1,be⟩:=patchSize gd bd room jd
  refine ⟨_,sz,dv1,be,?_⟩
  intro j cr
  have h:=sameHit (Or.inr (qn i)) hit cr
  rw[ke,ite_eq_left h]
  exact chargeBound gd bd room jd (hn j) (rep j) (recov j) (dv j) (bill _ h)
 have zd:(0:BiPoly L).natDegree≤13:=by simp
 obtain ⟨sz,dv1,be⟩:=patchSize gd bd room zd
 refine ⟨_,sz,dv1,be,?_⟩
 intro j cr
 have h:(P j).eval 0≠α*(Q j).eval 0:=by
  intro u
  refine hit (sameHit (Or.inr (qn j)) u ?_)
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢
  rw[mul_comm,←cr,mul_comm]
 have h0:high 0 (y j):=by apply divreg (qn j);rw[rep];exact high.basic _
 rw[ke,ite_eq_right h,add_zero]
 apply chargeBound gd bd room zd (hn j) (rep j) (recov j) (dv j)
 rw[map_zero,add_zero]
 exact (((val j).pow 3).mul (regular12 N h0).2).down (by omega)
end Blend
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
def bill60 (D:KerD45Data) (P Q:K[X]) (v:L):ℕ:=
  2*r51 D P Q v+(if (μ P).eval v=centre60 D v*(μ Q).eval v then feeAt60 D v else 0)
theorem image60 (D:KerD45Data) (P Q:K[X]) (qn:Q≠0):
 Push.form (h D) 4 (μ P) (μ Q)=μ (liftH D P Q):=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr qn
 have b:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ q
 have k:Push.form D.f1 4 P Q=liftH D P Q:=by
  apply IsFractionRing.injective K[X] EK
  rw[frmRat _ _ D.f1_natDegree_eq.le qn b,(hom51 D _ _ _ b.symm).1]
 rw[←k,Push.form_map]
theorem quotient60 (P Q:K[X]):
 liftRat K L (φ P/φ Q)=ψ (μ P)/ψ (μ Q):=by
 rw[map_div₀,liftRat_map,liftRat_map]
theorem order60 (D:KerD45Data) (P Q:K[X]) (v:L) (qn:(μ Q).eval v≠0)
 (nn:liftH D P Q≠0) (hd:(h D).natDegree≤4):
 let y:=move v (ψ (μ P)/ψ (μ Q))
 let z:=V(y) ((h D).map (shifted v))
 high (r51 D P Q v) z∧¬high (r51 D P Q v+1) z:=by
 intro y z
 have n:μ Q≠0:=fun e=>qn (by rw[e,eval_zero])
 have b:Q≠0:=fun e=>n (by rw[e,map_zero])
 have nv:μ (liftH D P Q)≠0:=Graph47.mapped nn
 have a:=congrArg (move v) (formFrac (h D) (μ P) (μ Q) n hd)
 rw[image60 _ _ _ b,map_mul,map_pow,move_eval,move_map v (μ Q),←map_pow ψ] at a
 change move v (ψ (μ (liftH D P Q)))=ψ ((taylor v (μ Q))^4)*z at a
 constructor
 ·apply divreg (Q:=(taylor v (μ Q))^4) (by rw[eval_pow,taylor_eval,zero_add];exact pow_ne_zero _ qn)
  rw[←a,move_map]
  exact hpoly ((taylor_power_dvd _ _ _).mpr (pow_rootMultiplicity_dvd _ _))
 intro r
 have h₁:=high.mul (high.basic ((taylor v (μ Q))^4)) r
 rw[zero_add,←a] at h₁
 have ord:rootMultiplicity v (μ (liftH D P Q))+1≤rootMultiplicity v (μ (liftH D P Q)):=
  (le_rootMultiplicity_iff nv).mpr (high_power v h₁)
 omega
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
end UnitBlendPlace60

section UnitBlendFinite60
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
include NL in
theorem atFinite60 (ct:ChartNative47 D) (S:KerD45Syzygy D) (kcap:∀i,D.k i≤3)
 (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14≤e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (qn:∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0∧liftH D (P j) (Q j)≠0)
 (k:Option L→↥U→ℕ) (ke:∀i:↥U,k (some v) i=bill60 D (P i) (Q i) v):
 fixes w G J m e g A p₀ q₀ k (some v) ∧
 covers w G m g p₀ q₀ k (some v) (4*(rootMultiplicity v (resultant47 D):ℝ)+capAt60 D v):=by
 let z:=centre60 D v
 let r (i:K):=r51 D (P i) (Q i) v
 let B:=U.sup r
 obtain ⟨c,an,hp,rn,rs,cf,ch,sect⟩:=chart51 ct v z U P Q B qn sol (fun i hi=>Finset.le_sup (f:=r) hi)
 obtain ⟨grid,n,o,inp,fee,cap,wd,mx⟩:=stamp60 ct S kcap v c an hp rn (near51 cf) (near51 ch)
 choose s sr sy st sm using fun j:↥U=>sect j j.property
 let y (i:↥U):=move v (ψ (μ (P i))/ψ (μ (Q i)))
 let p:=up w p₀ q₀ (some v)
 let q:=dn q₀ (some v)
 have qq (i:↥U):(q i).eval 0≠0:=by
  change (taylor v (μ (Q i))).eval 0≠0
  rw[taylor_eval,zero_add];exact qn i i.property
 have rep (i:↥U):ψ (q i)*y i=ψ (p i):=by
  have b:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  have t:=congrArg (move v) (mul_div_cancel₀ (ψ (μ (P i))) b)
  rw[map_mul,move_map,move_map] at t
  exact t
 have hit (i:↥U):(p i).eval 0=z*(q i).eval 0↔(μ (P i)).eval v=z*(μ (Q i)).eval v:=by
  change (taylor v (μ (P i))).eval 0=z*(taylor v (μ (Q i))).eval 0↔_
  rw[taylor_eval,taylor_eval,zero_add]
 have ex (i:↥U):high (r i) (V(y i) ((h D).map (shifted v)))∧
    ¬high (r i+1) (V(y i) ((h D).map (shifted v))):=
  order60 D _ _ v (qn i i.property) (sol i i.property).2 ct.hc.le
 constructor
 ·refine Blend.corr (f:=(f D).map (shifted v)) (g:=g.map (shifted v)) (B:=A.map (shifted v)) NL z p q y (fun i=>r i) (k (some v)) (feeAt60 D v) (tr_src60 D v)
    (natDegree_map_le.trans ct.hc.le) (natDegree_map_le.trans ct.fc)
    (natDegree_map_le.trans sh.gd) (natDegree_map_le.trans sh.bd) room qq rep ?_ ?_
    (fun i=>(ex i).1) (fun i=>(ex i).2) wd ?_ ?_
  ·intro i
   have h₁:=congrArg (move v) (eq i).1
   rw[map_mul,move_eval,move_eval,(move_d12 NL v _).1] at h₁
   exact h₁.symm
  ·intro i
   have h₁:=congrArg (move v) (eq i).2
   rw[map_mul,map_mul,map_pow,map_pow,move_eval,move_eval,move_eval,(move_d12 NL v _).2,
    mul_assoc] at h₁
   exact h₁
  ·intro i hi
   by_cases pos:0<feeAt60 D v
   ·have eq:=(inp.2.2.2 (mx pos).1).1.first (s i) ((st i).mpr ((hit i).mp hi))
    have t:=(s i).step 0
    rw[(s i).zero,eq,zero_add] at t
    have a:=(s i).leR (0+1)
    have b:(s i).r=r i:=sr i
    have k:=(mx pos).2
    omega
   omega
  ·intro i
   rw[ke,bill60,if_congr (hit i) rfl rfl]
 refine Blend.span inp s p q y (C z) qq rep ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have a:=sy i
  rw[quotient60] at a
  exact a
 ·intro i
  rw[ke,bill60,fee,sr,if_congr (st i) rfl rfl]
  rfl
 ·intro i;exact Nat.le_add_left _ _
 rw[rs]
 exact add_le_add le_rfl (by exact_mod_cast cap)
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
end UnitBlendFinite60
