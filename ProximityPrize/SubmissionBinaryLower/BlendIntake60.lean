import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option linter.all false
set_option Elab.async false
section
section UnitBlendPatch60
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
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
  have two:=(usU N yy).2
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
 obtain ⟨A,ad,eq⟩:=uA22 src hd b0 h0 te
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
 obtain ⟨A,ad,eq⟩:=uBOF hd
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
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end UnitBlendPatch60

section UnitBlendPlace60
section
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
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
  exact (((val i).pow 3).mul (usU N (hy i hi).1).2).down (by omega)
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
 refine ⟨_,uAiW α ad fd hd,?_⟩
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
 exact (((val j).pow 3).mul (usU N h0).2).down (by omega)
end Blend
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
def bill60 (D:ubN) (P Q:K[X]) (v:L):ℕ:=
  2*r51 D P Q v+(if (μ P).eval v=u3w D v*(μ Q).eval v then uvq D v else 0)
theorem uAFt (D:ubN) (P Q:K[X]) (qn:Q≠0):
 Push.form (h D) 4 (μ P) (μ Q)=μ (liftH D P Q):=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr qn
 have b:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ q
 have k:Push.form D.f1 4 P Q=liftH D P Q:=by
  apply IsFractionRing.injective K[X] EK
  rw[frmRat _ _ D.uhq.le qn b,(hom51 D _ _ _ b.symm).1]
 rw[←k,Push.form_map]
theorem uDBL (P Q:K[X]):
 liftRat K L (φ P/φ Q)=ψ (μ P)/ψ (μ Q):=by
 rw[map_div₀,unS,unS]
theorem uAjJ (D:ubN) (P Q:K[X]) (v:L) (qn:(μ Q).eval v≠0)
 (nn:liftH D P Q≠0) (hd:(h D).natDegree≤4):
 let y:=move v (ψ (μ P)/ψ (μ Q))
 let z:=V(y) ((h D).map (shifted v))
 high (r51 D P Q v) z∧¬high (r51 D P Q v+1) z:=by
 intro y z
 have n:μ Q≠0:=fun e=>qn (by rw[e,eval_zero])
 have b:Q≠0:=fun e=>n (by rw[e,map_zero])
 have nv:μ (liftH D P Q)≠0:=udI.mapped nn
 have a:=congrArg (move v) (formFrac (h D) (μ P) (μ Q) n hd)
 rw[uAFt _ _ _ b,map_mul,map_pow,move_eval,move_map v (μ Q),←map_pow ψ] at a
 change move v (ψ (μ (liftH D P Q)))=ψ ((taylor v (μ Q))^4)*z at a
 constructor
 ·apply divreg (Q:=(taylor v (μ Q))^4) (by rw[eval_pow,taylor_eval,zero_add];exact pow_ne_zero _ qn)
  rw[←a,move_map]
  exact hpoly ((uqU _ _ _).mpr (pow_rootMultiplicity_dvd _ _))
 intro r
 have h₁:=high.mul (high.basic ((taylor v (μ Q))^4)) r
 rw[zero_add,←a] at h₁
 have ord:rootMultiplicity v (μ (liftH D P Q))+1≤rootMultiplicity v (μ (liftH D P Q)):=
  (le_rootMultiplicity_iff nv).mpr (high_power v h₁)
 omega
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendPlace60

section UnitBlendFinite60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
include NL in
theorem uBT7 (ct:ChartNative47 D) (S:ubh D) (kcap:∀i,D.k i≤3)
 (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14≤e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (qn:∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0∧liftH D (P j) (Q j)≠0)
 (k:Option L→↥U→ℕ) (ke:∀i:↥U,k (some v) i=bill60 D (P i) (Q i) v):
 fixes w G J m e g A p₀ q₀ k (some v) ∧
 covers w G m g p₀ q₀ k (some v) (4*(rootMultiplicity v (uho D):ℝ)+ur3 D v):=by
 let z:=u3w D v
 let r (i:K):=r51 D (P i) (Q i) v
 let B:=U.sup r
 obtain ⟨c,an,hp,rn,rs,cf,ch,sect⟩:=uArd ct v z U P Q B qn sol (fun i hi=>Finset.le_sup (f:=r) hi)
 obtain ⟨grid,n,o,inp,fee,cap,wd,mx⟩:=uDd7 ct S kcap v c an hp rn (near51 cf) (near51 ch)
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
  uAjJ D _ _ v (qn i i.property) (sol i i.property).2 ct.hc.le
 constructor
 ·refine Blend.corr (f:=(f D).map (shifted v)) (g:=g.map (shifted v)) (B:=A.map (shifted v)) NL z p q y (fun i=>r i) (k (some v)) (uvq D v) (uBPT D v)
    (natDegree_map_le.trans ct.hc.le) (natDegree_map_le.trans ct.fc)
    (natDegree_map_le.trans sh.gd) (natDegree_map_le.trans sh.bd) room qq rep ?_ ?_
    (fun i=>(ex i).1) (fun i=>(ex i).2) wd ?_ ?_
  ·intro i
   have h₁:=congrArg (move v) (eq i).1
   rw[map_mul,move_eval,move_eval,(u4s NL v _).1] at h₁
   exact h₁.symm
  ·intro i
   have h₁:=congrArg (move v) (eq i).2
   rw[map_mul,map_mul,map_pow,map_pow,move_eval,move_eval,move_eval,(u4s NL v _).2,
    mul_assoc] at h₁
   exact h₁
  ·intro i hi
   by_cases pos:0<uvq D v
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
  rw[uDBL] at a
  exact a
 ·intro i
  rw[ke,bill60,fee,sr,if_congr (st i) rfl rfl]
  rfl
 ·intro i;exact Nat.le_add_left _ _
 rw[rs]
 exact add_le_add le_rfl (by exact_mod_cast cap)
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendFinite60
end
section
section
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
namespace Sheet
variable {w G J m e H:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
  (v:Sheet w G J m e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree≤4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem uDQC (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w≤ J+2)
  (bn:form B e (P i) (Q i)≠0):
  (form B e (P i) (Q i)).natDegree+2*(G+m*(Q i).natDegree)+3*(H+4*(Q i).natDegree) ≤
   J+e*(Q i).natDegree+2*(form g m (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.cleared N hd eq i
 have nz:=mul_ne_zero bn (pow_ne_zero (2*m+15) (v.qn i))
 rw[r] at nz
 have nz':=left_ne_zero_of_mul nz
 have nz'':=left_ne_zero_of_mul nz'
 have d0:=congrArg natDegree r
 rw[natDegree_mul bn (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz' (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz'' (right_ne_zero_of_mul nz'),
  natDegree_mul (left_ne_zero_of_mul nz'') (right_ne_zero_of_mul nz''),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at d0
 have f:=form_deg (d:=4) hc (v.pd i)
 have f2:=uBDb _ _ (right_ne_zero_of_mul nz')
 have f3:=v.pd i
 omega
include v N hd eq in
theorem uDQE (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w≤ J+2) (hn:form h 4 (P i) (Q i)≠0):
  X^(3*valueG w H 4 h P Q none i+2*valueG w G m g P Q none i)∣
  form (chart w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[valueG,valueG,up,dn,form_place e v.bc (v.pd i),
  form_place m v.gc (v.pd i),form_place 4 hc (v.pd i)]
 simp only[uni]
 by_cases bn:form B e (P i) (Q i)=0
 ·simp[bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=uni_ne bn (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[←sub_zero (X:L[X]),←C_0 (R:=L)]
 apply (le_rootMultiplicity_iff (a:=0) n).mp
 have a:=form_deg (d:=m) v.gc (v.pd i)
 have b:=form_deg (d:=4) hc (v.pd i)
 rw[uuo _ _ (v.fn i) a,uuo _ _ hn b,
  uuo _ _ bn (form_deg v.bc (v.pd i))]
 have de:=v.uDQC N hd eq i hc bj bn
 omega
include v N hd eq in
theorem uDQD (hc:WeightedCap w H h) (bj:2*G+3*H+w≤ J+2)
  (hn:∀i,form h 4 (P i) (Q i)≠0) {k:Option L→ I→ℕ}
  (small:∀i,k none i≤3*valueG w H 4 h P Q none i):
  fixes w G J m e g B P Q k none:=by
 intro i
 refine ⟨chart w J B none,(uuZ _ _ _).trans v.bd,by simp,fun _=>rfl,?_⟩
 intro j _
 exact (pow_dvd_pow _ (show 2*valueG w G m g P Q none j+k none j≤
   3*valueG w H 4 h P Q none j+2*valueG w G m g P Q none j by have:=small j;omega)).trans
   (v.uDQE N hd eq j hc bj (hn j))
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
variable {U:Finset K} {w H G J m e:ℕ} {h f g A:BiPoly L} {P Q:K→ L[X]}
local notation "p₀" => (fun i:↥U=>P i)
local notation "q₀" => (fun i:↥U=>Q i)
def uAB5 (H:ℕ) (h:BiPoly L) (P Q:L[X]):ℕ:=H+4*Q.natDegree-(Push.form h 4 P Q).natDegree
include NL in
theorem uBT9 (v:Curve L) (prim:v.Prim) (an:v.a≠0) (rn:resultant v.f v.h 5 4≠0)
 (view:View w H h f v.h v.f)
 (sh:Sheet w G J m e g A p₀ q₀) (hd:h.natDegree≤4)
 (eq:∀i:↥U,let y:=ψ (P i)/ψ (Q i)
    V(y) f=V(y) h*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) h)^3*dL.d2 y)
 (hn:∀i:↥U,Push.form h 4 (P i) (Q i)≠0)
 (bj:2*G+3*H+w≤J+2)
 (k:Option L→↥U→ℕ) (ke:∀i:↥U,k none i=2*uAB5 H h (P i) (Q i)):
 fixes w G J m e g A p₀ q₀ k none ∧
 covers w G m g p₀ q₀ k none (4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)):=by
 constructor
 ·apply sh.uDQD NL hd (fun i=>(eq i).2) view.hc bj hn
  intro i
  rw[ke,valueG,up,dn,form_place 4 view.hc (sh.pd i)]
  simp only[uni]
  rw[uuo _ _ (hn i) (form_deg (d:=4) view.hc (sh.pd i))]
  unfold uAB5
  omega
 let y (i:K):=ψ (P i)/ψ (Q i)
 let z (i:K):=revTag w (y i)
 let r (i:K):=uAB5 H h (P i) (Q i)
 let B:=U.sup r
 have rep (i:↥U):ψ (P i)=ψ (Q i)*y i:=by
  have q:ψ (Q i)≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  exact (mul_div_cancel₀ _ q).symm
 have reg (i:K) (hi:i∈U):high 0 (z i):=uBPo (rep ⟨i,hi⟩) (sh.qn _) (sh.pd _)
 have graph (i:K) (hi:i∈U):V(z i) v.f=V(z i) v.h*dL.d1 (z i):=view.dir NL (y i) (eq ⟨i,hi⟩).1
 have ex (i:K) (hi:i∈U):high (r i) (V(z i) v.h)∧¬high (r i+1) (V(z i) v.h):=by
  let j:↥U:=⟨i,hi⟩
  exact (uAuY (formFrac h (P i) (Q i) (sh.qn j) hd) (sh.qn j) (hn j) (view.hEq (y i))
   ((reg i hi).ev v.h)).2
 obtain ⟨u,ua,up',un,mul,_,_,a⟩:=uBDh NL v prim an rn U z r B reg graph
  (fun i hi=>(ex i hi).1) (fun i hi=>(ex i hi).2) (fun i hi=>Finset.le_sup (f:=r) hi)
 choose s sr sy using fun i:↥U=>a i i.property
 have inp:Scene.inputs u false 0 false:=⟨ua,up',un,by intro h;contradiction⟩
 refine Blend.span inp s _ _ (fun i:↥U=>z i) 0 (fun i=>atZero _ (sh.qn i)) ?_ ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have t:=turn44 (m:=1) (by rw[pow_one];exact rep i:ψ (P i)=ψ (Q i)^1*y i) w
  rw[pow_one,one_mul,revMap] at t
  change ψ (reflect (Q i).natDegree (Q i))*revTag w (y i)=ψ (reflect (w+(Q i).natDegree) (P i))
  rw[invRefl _ (sh.pd i)]
  exact t
 ·intro i;rw[zero_add];exact sy i
 ·intro i
  rw[ke,sr]
  simp[fee0,r]
 ·intro i;exact Nat.le_add_left _ _
 ·rw[mul];simp[allowance]
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end
section
section UnitBlendBill60
section EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49 ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
variable (P Q:I→ L[X]) (M:I→ℕ)
/-- A shared initial jet can be charged at every level up to its
multiplicity. The other levels still have nonnegative energy. -/
theorem uBiV (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
 (j:ℕ) (mj:∀i,j≤M i) (det:∀i k,X^j∣P i*Q k-Q i*P k):
 Cover (kernel P Q M) (fun _=>(11:ℝ)*j) (121*j):=by
 intro c
 let b:=j+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 have paid:(j:ℝ)*(∑i,c i)^2≤∑n∈Finset.range b,fee (tie P Q M n) c Finset.univ:=by
  have core (n:ℕ) (nn:n∈Finset.range j):
     fee (tie P Q M n) c Finset.univ=(∑i,c i)^2:=by
   have h:∀i k,tie P Q M n i k:=by
    intro i k
    have u:=Finset.mem_range.mp nn
    exact ⟨lt_of_lt_of_le u (mj i),lt_of_lt_of_le u (mj k),
      (pow_dvd_pow X u).trans (det i k)⟩
   simp only[fee,row,h,ite_true,←Finset.sum_mul,sq]
  have inc:Finset.range j⊆Finset.range b:=Finset.range_mono (by unfold b;omega)
  have part:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n=>fee (tie P Q M n) c Finset.univ)
   inc (fun n _ _=>nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq) _ (fun _ _ _ _=>Finset.mem_univ _))
  rw[Finset.sum_congr rfl core,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at part
  exact part
 rw[←Finset.sum_mul]
 unfold fee at paid
 linarith only[paid,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ((∑i,c i)+11))]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
namespace Sheet
variable {w G J m e:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
variable (v:Sheet w G J m e g B P Q)
include N v in
theorem uBVQ (hd:h.natDegree≤4) (room:2*m+14≤e)
 (eq:∀i,let y:=φ (P i)/φ (Q i); V(y) B=V(y) g^2*V(y) h^3*d.d2 y)
 (x:L) (j:ℕ) (q:∀i,(Q i).rootMultiplicity x≤j)
 (vh:∀i,4*j≤(form h 4 (P i) (Q i)).rootMultiplicity x)
 (det:∀i k,(X-C x)^j∣P i*Q k-Q i*P k)
 (k:Option L→I→ℕ) (ke:∀i,k (some x) i=11*j):
 fixes w G J m e g B P Q k (some x) ∧ covers w G m g P Q k (some x) (121*j):=by
 constructor
 ·intro i
  refine ⟨_,natDegree_map_le.trans v.bd,by simp[chart],fun _=>rfl,?_⟩
  intro u _
  have sec:=form_place e v.bc (v.pd u) (some x)
  simp only[chart] at sec
  rw[ke,valueG,up,dn,form_place _ v.gc (v.pd u),sec,orderSome (v.fn u)]
  by_cases bn:form B e (P u) (Q u)=0
  ·rw[bn,uni,map_zero];exact dvd_zero _
  rw[←sub_zero (X:L[X]),←C_0,←le_rootMultiplicity_iff (uni_ne bn _ _),orderSome bn]
  have r:=v.cleared N hd eq u
  have nz:=mul_ne_zero bn (pow_ne_zero (2*m+15) (v.qn u))
  rw[r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg (rootMultiplicity x) r
  have hn:=fun a:L[X]=>show a^3≠0→ a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero bn (pow_ne_zero _ (v.qn u))),
   rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
   u4t x (v.qn u),u4t x (v.qn u),u4t x (v.fn u),
   u4t x (hn _ (right_ne_zero_of_mul nz''))] at d0
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q u)) room
  rw[add_mul] at b d0
  have:=q u
  have:=vh u
  omega
 have hk:(fun i=>(k (some x) i:ℝ))=fun _=>(11:ℝ)*j:=by
  funext i;rw[ke,Nat.cast_mul,Nat.cast_ofNat]
 rw[covers,hk]
 apply uBiV _ _ _ (v.local_pair _) j
 ·intro i;rw[capM,ke];omega
 intro i l
 change X^j∣shifted x (P i)*shifted x (Q l)-shifted x (Q i)*shifted x (P l)
 rw[←map_mul,←map_mul,←map_sub]
 exact (uqU _ _ _).mpr (det i l)
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof

section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
open ube
def uAA2 (D:ubN) (H:ℕ) (W:Finset L) (P Q:K[X]):ℕ:=
 2*uAB5 H (h D) (μ P) (μ Q)+∑v∈W,bill60 D P Q v
private theorem uBB2 {W V:Finset L} (ws:W⊆V)
 (R:L[X]) (inc:R.roots.toFinset⊆V) (a:Option L→ℝ) (b:L→ℝ) (p:ℝ)
 (e:∀v,a (some v)=(if v∈W then b v else 0)+p*R.rootMultiplicity v):
 (∑x∈places V,a x)=a none+∑v∈W,b v+p*R.natDegree:=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→Option L) from fun _ _ h=>Option.some.inj h).injOn]
 simp_rw[e]
 rw[Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,sumRoot V R inc,
   ←Finset.sum_filter,show V.filter (·∈W)=W by ext v;simp;exact fun h=>ws h,add_assoc]
include NL in
private theorem void60 (ct:ChartNative47 D) (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14≤e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (k:Option L→↥U→ℕ) (ke:∀i:↥U,k (some v) i=0):
 fixes w G J m e g A p₀ q₀ k (some v)∧covers w G m g p₀ q₀ k (some v) 0:=by
 constructor
 ·have yes (i:↥U):ψ (μ (Q i))*(ψ (μ (P i))/ψ (μ (Q i)))=ψ (μ (P i)):=by
   have n:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
   exact mul_div_cancel₀ _ n
  exact finiteCorr NL v 0 0 p₀ q₀ _ ct.hc.le ct.fc sh.gd sh.bd room sh.qn (fun i=>sh.pq i v)
   (fun i=>ψ (μ (P i))/ψ (μ (Q i))) yes (fun i=>(eq i).1) (fun i=>(eq i).2)
   (Or.inl rfl) (fun i=>by rw[ke];split<;>rfl)
 rw[show (0:ℝ)=(↑(0:ℕ):ℝ)^2 by norm_num]
 apply uAsZ (sh.local_pair (some v)) (fun i=>Nat.le_add_left _ _) 0 0
 intro i;rw[ke];split<;>rfl
include NL in
theorem uBgJ (ct:ChartNative47 D) (S:ubh D) (kcap:∀i,D.k i≤3)
 (ix:ℕ) (sh:Sheet (1048575+ix) G J m e g A p₀ q₀) (room:2*m+14≤e)
 (bj:2*G+3*(4*(1048575+ix)+(cost D+2))+(1048575+ix)≤J+2)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (W:Finset L) (rebate:ℕ) (qn:∀v∈W,∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0∧liftH D (P j) (Q j)≠0)
 (sp:(∑v∈W,rootMultiplicity v (uho D))+rebate≤D.ResY.natDegree)
 (R:L[X]) (zero:∀x∈W,R.rootMultiplicity x=0)
 (q:∀x,0<R.rootMultiplicity x→∀i:↥U,(μ (Q i)).rootMultiplicity x≤R.rootMultiplicity x)
 (vh:∀i:↥U,R^4∣form (h D) 4 (μ (P i)) (μ (Q i)))
 (det:∀i j:↥U,R∣μ (P i)*μ (Q j)-μ (Q i)*μ (P j)):
 ∃δ:ℕ,δ≤4*ix+2∧∀s:ℝ,
  let M:=∑i:↥U,((uAA2 D (4*1048575+cost D+δ) W (P i) (Q i)+11*R.natDegree:ℕ):ℝ)
  2*s*(4*massV G m q₀+M)≤
    8*((e:ℝ)*G+m*J-m*e*(1048575+(ix:ℝ)))+4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(rebate:ℝ))+
     ((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree)+s^2*(2*massV G m q₀+M+areaD (1048575+ix) q₀):=by
 obtain ⟨δ,v,de,an,prim,rn,res,view⟩:=uc3.ug1.uCXX D ct ix
 let H:=4*1048575+cost D+δ
 let V:=(W∪R.roots.toFinset) ∪ Finset.univ.biUnion fun i:↥U=>(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset
 have inc (i:↥U):(Push.form g m (μ (P i)) (μ (Q i))).roots.toFinset⊆V:=
  fun x hx=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
 have ws:W⊆V:=Finset.subset_union_left.trans Finset.subset_union_left
 have incR:R.roots.toFinset⊆V:=Finset.subset_union_right.trans Finset.subset_union_left
 let k:Option L→↥U→ℕ
  | none,i=>2*uAB5 H (h D) (μ (P i)) (μ (Q i))
  | some x,i=>(if x∈W then bill60 D (P i) (Q i) x else 0)+11*R.rootMultiplicity x
 let b:Option L→ℝ
  | none=>4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)
  | some x=>(if x∈W then 4*(rootMultiplicity x (uho D):ℝ)+ur3 D x else 0)+121*R.rootMultiplicity x
 have both (x:Option L):fixes (1048575+ix) G J m e g A p₀ q₀ k x ∧
    covers (1048575+ix) G m g p₀ q₀ k x (b x):=by
  cases x with
  | none=>
   refine uBT9 (P:=fun i=>μ (P i)) (Q:=fun i=>μ (Q i)) NL v prim an rn view sh ct.hc.le eq ?_
    (by omega) k (fun i=>rfl)
   intro i
   have n:Q i≠0:=fun h=>sh.qn i (by simp[h])
   rw[uAFt D _ _ n]
   exact udI.mapped (sol i i.property).2
  | some x=>
   by_cases hx:x∈W
   ·simp only[b,if_pos hx,zero x hx,Nat.cast_zero,mul_zero,add_zero]
    exact uBT7 NL ct S kcap sh room eq x (qn _ hx) sol k (fun i=>by simp[k,hx,zero x hx])
   simp only[b,if_neg hx,zero_add]
   rcases Nat.eq_zero_or_pos (R.rootMultiplicity x) with z|pos
   ·rw[z,Nat.cast_zero,mul_zero]
    exact void60 NL ct sh room eq x k (fun i=>by simp[k,hx,z])
   refine sh.uBVQ NL ct.hc.le room (fun i=>(eq i).2) x _ (q x pos) ?_ ?_ k (fun i=>by simp[k,hx])
   ·intro i
    have ineq:form (h D) 4 (μ (P i)) (μ (Q i))≠0:=by
     have nz:Q i≠0:=by intro z;exact sh.qn i (by simp[z])
     rw[uAFt D _ _ nz]
     exact udI.mapped (sol i i.property).2
    apply (le_rootMultiplicity_iff ineq).mpr
    rw[mul_comm 4,pow_mul]
    exact (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd R x) 4).trans (vh i)
   intro i j
   exact (pow_rootMultiplicity_dvd R x).trans (det i j)
 have kb:massK V k=∑i:↥U,((uAA2 D H W (P i) (Q i)+11*R.natDegree:ℕ):ℝ):=by
  rw[massK,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw[uBB2 ws R incR _ (fun x=>(bill60 D (P i) (Q i) x:ℝ)) 11 (by intro x;simp[k])]
  simp[uAA2,k]
 have bb:(∑x∈places V,b x)≤4*(20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14-(rebate:ℝ))+((∑v∈W,(ur3 D v:ℝ))+121*R.natDegree):=by
  rw[uBB2 ws R incR b (fun x=>4*(rootMultiplicity x (uho D):ℝ)+ur3 D x) 121
   (fun _=>rfl),Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum]
  change 4*((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+(_+_)+_≤_
  rw[←add_assoc _ (∑v∈W,(ur3 D v:ℝ)) _]
  apply add_le_add_left
  rw[←add_assoc,←mul_add]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hsum:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
   ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(rebate:ℝ)≤20*1048575+9*(cost D:ℝ)-16*ix+9*δ+14:=by
   have h:((resultant v.f v.h 5 4).rootMultiplicity 0:ℝ)+
    ((∑x∈W,rootMultiplicity x (uho D):ℕ):ℝ)+(rebate:ℝ)+16*ix≤20*1048575+9*(cost D:ℝ)+9*δ+14:=by
    exact_mod_cast (show rootMultiplicity 0 (resultant v.f v.h 5 4)+
     (∑x∈W,rootMultiplicity x (uho D))+rebate+16*ix≤20*1048575+9*cost D+9*δ+14 by omega)
   linarith only[h]
  linarith only[hsum]
 refine ⟨δ,de,?_⟩
 intro s M
 have a:=sh.uCME V inc k b s (fun x _=>(both x).1) (fun x _=>(both x).2)
 rw[kb,Nat.cast_add,Nat.cast_ofNat] at a
 rw[add_assoc (8*_)]
 apply le_trans a
 exact add_le_add_left (add_le_add_right bb _) _
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendBill60

section UnitBlendIntake60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open ube
attribute [local irreducible] Ndom
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:udI D U P S r t u g ix loss)
/-- The agreement gap bounds the fee on the actual set of agreements. -/
theorem uAz5 (D:ubN) (A:Finset I) (many:1476980≤ A.card)
 (cap:∀i,D.k i≤3) (gap:udD.G_val D.W_F D.k A<80501) :
 4*1476980+cost D≤(∑i∈A,uma D i)+317141+2*D.n3:=by
 have each (i:I) (hi:i∈A):
   1+(if D.k i=1 then 1 else 0)+3*(if D.k i=2 then 1 else 0)+
    5*(if 3≤D.k i then 1 else 0) ≤ uma D i+2*(if 3≤D.k i then 1 else 0)+(if D.k i=0 then 1 else 0):=by
  have:=cap i
  unfold uma
  split_ifs<;>omega
 have h:=Finset.sum_le_sum each
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one] at h
 simp only [Finset.sum_boole, Nat.cast_id] at h
 have h3:(A.filter fun i=>3≤D.k i).card≤D.n3:=by
  unfold ubN.n3
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 unfold udD.G_val at gap
 have lo:=D.hWF_lo
 unfold ubQ.ub2.cost
 norm_num[wY] at lo gap ⊢
 omega


include a in
theorem uCPE {j:K} (hj:j∈U) (δ:ℕ) {credit fee:ℕ}
 (many:4*1476980+credit≤(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+ucL D t)+fee):
 2*(4*1048575+cost D)+4*1476980+credit+8*(S j*t).natDegree+2*δ ≤
    uAA2 D (4*1048575+cost D+δ) (udI.unJ D r t) (P j) (S j*t)+
    2*(4*r.natDegree+u.natDegree+5*t.natDegree)+4*(ℓ+ucL D t)+fee:=by
 let W:=udI.unJ D r t
 let F:=uff D (P j) (S j*t) t
 let B (v:L):=if (μ (P j)).eval v=u3w D v*(μ (S j*t)).eval v then uvq D v else 0
 have inc:F.image x⊆W:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  exact (a.u8u hj hi).1
 have p (i:I) (hi:i∈F):uma D i≤B (x i):=by
  have he:=(Finset.mem_filter.mp hi).2.2
  have hit:(μ (P j)).eval (x i)=u3w D (x i)*(μ (S j*t)).eval (x i):=by
   rw[u3w,x_inj.extend_apply]
   change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i))
   rw[eval_map_apply,eval_map_apply,he,map_mul]
  rw[show B (x i)=uma D i by unfold B;rw[ite_eq_left hit,uvq,x_inj.extend_apply]]
 have s₁:(∑i∈F,B (x i))≤∑v∈W,B v:=by
  rw[←Finset.sum_image x_inj.injOn]
  exact Finset.sum_le_sum_of_subset inc
 have p₁:=Finset.sum_le_sum p
 change 4*1476980+credit≤(∑i∈F,uma D i)+4*(ℓ+ucL D t)+fee at many
 have pay:4*1476980+credit≤(∑v∈W,B v)+4*(ℓ+ucL D t)+fee:=by omega
 have deg:=natDegree_le_of_dvd a.gt a.tn
 have db:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
    (liftH D (P j) (S j*t)).natDegree:=a.uBOb hj
 unfold uAA2 uAB5 bill60
 rw[uAFt D (P j) (S j*t) (a.qn hj),coe_mapRingHom,natDegree_map,natDegree_map,
     Finset.sum_add_distrib,←Finset.mul_sum]
 unfold W B at pay
 rw[coe_mapRingHom] at pay
 unfold W at db
 omega
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendIntake60
end
end
