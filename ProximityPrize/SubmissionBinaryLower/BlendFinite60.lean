import ProximityPrize.SubmissionBinaryLower.BlendStamp60
set_option Elab.async false
set_option linter.all false
section UnitBlendPatch60
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Ew Ew.afk Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace a2E
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
include N in
lemma i9i {A h f J:BiPoly L} {y:Fr} (s:ℕ) (c:L) (l:h=C X*A+J)
  (yy:high 0 y) (g:high 1 (y+φ (C c)))
  (b:high (s+1) (V(y) h)) (e:high (s+2) (V(y) J))
  (a:V(y) h*d.d1 y=V(y) f):
  high (3*s+4) (V(y) h^3*d.d2 y+V(y) (dgg A f h c)):=by
  have j:=(usU N yy).2
  have t:=dxM N c g
  have k:V(y) h=φ X*V(y) A+V(y) J:=by
   simpa only[map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) l
  have n:high s (V(y) A):=by
   apply peel
   have m:φ X*V(y) A=V(y) h+V(y) J:=by
    rw[k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[m];exact b.add (e.down (by omega))
  have p:=high.mul (high.pow e 2) j
  have o:=high.mul (high.pow n 2) t
  have z:=high.mul b (high.add (high.down p (show s*2+3<=(s+2)*2+0 by omega)) o)
  rw[show s+1+(s*2+3)=3*s+4 by omega] at z
  convert z using 1
  rw[dgg,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[<-a,k]
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y J*
   (φ X*eval₂ φ y A+eval₂ φ y J)*d.d2 y)*CharTwo.two_eq_zero (R:=Fr)
variable {h f B g:BiPoly L} {a b c:L[X]} {α:L} {m e:ℕ}
lemma jTc [Fintype I] (d:h=C a*X^4+C b*X^2+C c) (B:h.natDegree<=4)
 (o:X∣b) (e:I-> Prop) (y:I-> Fr) (r:I->ℕ)
 (m:∀i,e i-> high 0 (y i)/\high 1 (y i+φ (C α)))
 (k:∀i,e i-> high (r i) (V(y i) h)) (n:∀i,e i-> 3<=r i)
 (i:I) (g:e i) (f:¬high 4 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,e j-> high (r j+1) (V(y j) J):=by
 have x:X∣h.eval (C α):=by
  have t:=ekb d 1 (m i g).2 ((k i g).down (by have:=n i g;omega))
  rw[dtj d] at t
  simpa only[pow_one] using a1F t
 have E:X^2∣b-> ¬X^4∣h.eval (C α):=by
  intro u z
  apply f
  have G:=(aTm u).mul ((m i g).2.pow 2)
  have H:=(high.basic a).mul ((m i g).2.pow 4)
  have p:=(G.down (show 4<=_ by decide)).add (H.down (by decide))
  rw[cRD d,dtj d] at p
  have w:=p.add (aTm z)
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at w
 obtain⟨T,M,l⟩:=f4i d o E e y r m k
 obtain⟨A,s,v⟩:=hyU d B o x M
 refine⟨A,_,s,v,?_⟩
 intro j D
 have q:=(high.basic a).mul (l j D)
 rw[zero_add] at q
 simpa only[b0p,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
lemma jTb (d:h=C a*X^4+C b*X^2+C c) (E:h.natDegree<=4)
 (f:I-> Prop) (y:I-> Fr) (r:I->ℕ)
 (l:∀i,f i-> high 0 (y i)/\high 1 (y i+φ (C α)))
 (m:∀i,f i-> high (r i) (V(y i) h)) (w:∀i,f i-> 1<=r i)
 (i:I) (o:f i) (g:¬high 2 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,f j-> high (r j+1) (V(y j) J):=by
 have n:X∣h.eval (C α):=by
  have t:=ekb d 1 (l i o).2 ((m i o).down (w i o))
  rw[dtj d] at t
  simpa only[pow_one] using a1F t
 have t:h.map (evalRingHom 0)=(C (a.eval 0))*(X+C α)^4+C (b.eval 0)*(X+C α)^2:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,d] at n
  simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow] at n
  have e:c.eval 0=a.eval 0*α^4+b.eval 0*α^2:=by
   rw[add_comm,<-CharTwo.sub_eq_add] at n;exact sub_eq_zero.mp n
  rw[d]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    coe_evalRingHom,e]
  have x (p q:L[X]):(p+q)^2=p^2+q^2:=by
   linear_combination (p*q)*CharTwo.two_eq_zero (R:=L[X])
  rw[show (X+C α)^4=((X+C α)^2)^2 by ring,x,x,map_add,map_mul,map_mul,map_pow,map_pow];ring
 obtain⟨A,B,D⟩:=fzU E
 refine⟨A,_,B,D,?_⟩
 intro j s
 have G:r j<=1:=by
  by_contra! z
  apply g
  have v:high 1 (y i+y j):=by
   have k:=(l i o).2.add (l j s).2
   rwa [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at k
  have u:=((high.basic b).mul (v.pow 2)).add (((high.basic a).mul (v.pow 4)).down (by decide))
  rw[cRD d] at u
  have k:=u.add ((m j s).down (by omega))
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at k
 rw[aNv,<-Polynomial.map_map,t]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
   map_mul,map_pow,map_add,coe_eval₂RingHom,eval₂_X,eval₂_C]
 exact(((high.basic (C (a.eval 0))).mul ((l j s).2.pow 4)).down (by omega)).add
       (((high.basic (C (b.eval 0))).mul ((l j s).2.pow 2)).down (by omega))
end a2E
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end UnitBlendPatch60
section UnitBlendPlace60
section
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Ew Ew.afk Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace a2E
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f B g:BiPoly L} {a b c:L[X]} {m e:ℕ}
include N in
lemma iNu [Fintype I] (α:L) (P Q:I-> L[X]) (y:I-> Fr) (r:I->ℕ) (w:ℕ)
 (e:h=C a*X^4+C b*X^2+C c) (v:h.natDegree<=4) (S:f.natDegree<=5)
 (T:∀i,(Q i).eval 0≠0) (G:∀i,φ (Q i)*y i=φ (P i))
 (M:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (k:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (R:w=0\/w=2\/w=4/\X∣b\/w=6/\X∣a/\X∣b)
 (m:∀i,(P i).eval 0=α*(Q i).eval 0-> w<=r i+1/\(w=5->5<=r i)):
 ∃J:BiPoly L,J.natDegree<=13/\∀i,(P i).eval 0=α*(Q i).eval 0->
  high (2*r i+w) (V(y i) h^3*d.d2 (y i)+V(y i) J):=by
 let g:=fun i=>(P i).eval 0=α*(Q i).eval 0
 have o (i:I) (l:g i):high 0 (y i)/\high 1 (y i+φ (C α)):=bOG (Or.inr (T i)) l (G i)
 by_cases O:∃i,g i/\r i<w
 case neg=>
  refine⟨0,by simp,fun i l=>?_⟩
  have h:w<=r i:=le_of_not_gt (fun t=>O ⟨i,l,t⟩)
  rw[map_zero,add_zero]
  exact(((k i).pow 3).mul (usU N (o i l).1).2).down (by omega)
 obtain⟨i,l,W⟩:=O
 have u:=m i l
 have n:∃A J:BiPoly L,A.natDegree<=4/\h=C X*A+J/\∀j,g j-> high (r j+1) (V(y j) J):=by
  rcases R with rfl|rfl|⟨rfl,p⟩|⟨rfl,x,p⟩
  ·omega
  ·exact jTb e v g y r o (fun j _=>k j) (fun j E=>by have:=m j E;omega) i l
    (by simpa only[show r i+1=2 by omega] using top i)
  ·exact jTc e v p g y r o (fun j _=>k j) (fun j E=>by have:=m j E;omega) i l
    (by simpa only[show r i+1=4 by omega] using top i)
  ·have s:X∣h.eval (C α):=by
    have t:=ekb e 1 (o i l).2 ((k i).down (by omega))
    rw[dtj e] at t
    simpa only[pow_one] using a1F t
   rw[X_dvd_iff,coeff_zero_eq_eval_zero] at x p s
   rw[e] at s
   simp[x,p] at s
   obtain⟨A,B,D⟩:=fzU v
   refine⟨A,_,B,D,?_⟩
   intro j q
   have z:aNv h=0:=by
    simp[aNv,e,x,p,s]
   rw[z,map_zero]
   exact⟨0,1,by simp,by simp⟩
 obtain⟨A,J,B,D,H⟩:=n
 refine⟨_,ftX α B S v,?_⟩
 intro j q
 have z:=m j q
 have U:2<=w:=by rcases R with h|h|h|h<;>omega
 exact(i9i N (r j-1) α D (o j q).1 (o j q).2 ((k j).down (by omega))
    ((H j q).down (by omega)) (M j)).down (by omega)
include N in
lemma aWx [Fintype I] (α:L) (P Q:I-> L[X]) (y:I-> Fr) (r k:I->ℕ) (w:ℕ)
 (G:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree<=4) (W:f.natDegree<=5)
 (A:g.natDegree<=m) (bd:B.natDegree<=e) (l:2*m+14<=e)
 (t:∀i,(Q i).eval 0≠0) (o:∀i,φ (Q i)*y i=φ (P i))
 (E:∀i,V(y i) h*d.d1 (y i)=V(y i) f)
 (n:∀i,V(y i) B=V(y i) g^2*(V(y i) h^3*d.d2 (y i)))
 (v:∀i,high (r i) (V(y i) h)) (top:∀i,¬ high (r i+1) (V(y i) h))
 (wd:w=0\/w=2\/w=4/\X∣b\/w=6/\X∣a/\X∣b)
 (M:∀i,(P i).eval 0=α*(Q i).eval 0-> w<=r i+1/\(w=5->5<=r i))
 (T:∀i,k i=2*r i+(if (P i).eval 0=α*(Q i).eval 0 then w else 0)):
 dwU g B m e P Q (fun i=>rootMultiplicity 0 (form g m (P i) (Q i))) k:=by
 obtain⟨J,S,q⟩:=iNu N α P Q y r w G hd W t o E v top wd M
 have R (i:I):Q i≠0:=by intro z;exact t i (by rw[z,eval_zero])
 have O (i:I):X^(rootMultiplicity 0 (form g m (P i) (Q i)))∣form g m (P i) (Q i):=by
  simpa only[map_zero,sub_zero] using pow_rootMultiplicity_dvd (form g m (P i) (Q i)) 0
 intro i
 by_cases s:(P i).eval 0=α*(Q i).eval 0
 ·obtain⟨H,p,D⟩:=eq5 A bd l S
  refine⟨_,H,p,D,?_⟩
  intro j x
  have h:=dDE (Or.inr (t i)) s x
  rw[T,ite_eq_left h]
  exact eom A bd l S (R j) (o j) (n j) (O j) (q _ h)
 have U:(0:BiPoly L).natDegree<=13:=by simp
 obtain⟨H,p,D⟩:=eq5 A bd l U
 refine⟨_,H,p,D,?_⟩
 intro j x
 have h:(P j).eval 0≠α*(Q j).eval 0:=by
  intro u
  refine s (dDE (Or.inr (t j)) u ?_)
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at x ⊢
  rw[mul_comm,<-x,mul_comm]
 have F:high 0 (y j):=by apply aGk (t j);rw[o];exact high.basic _
 rw[T,ite_eq_right h,add_zero]
 apply eom A bd l U (R j) (o j) (n j) (O j)
 rw[map_zero,add_zero]
 exact(((v j).pow 3).mul (usU N F).2).down (by omega)
end a2E
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
def bQq (D:kA) (P Q:K[X]) (v:L):ℕ:=
 2*r51 D P Q v+(if (μ P).eval v=u3w D v*(μ Q).eval v then uvq D v else 0)
lemma diJ (D:kA) (P Q:K[X]) (a:Q≠0):
 Push.form (h D) 4 (μ P) (μ Q)=μ (acq D P Q):=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr a
 have b:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ q
 have k:Push.form D.f1 4 P Q=acq D P Q:=by
  apply IsFractionRing.injective K[X] EK
  rw[aUW _ _ D.uhq.le a b,(b4n D _ _ _ b.symm).1]
 rw[<-k,Push.aGb]
lemma mhs (P Q:K[X]):
 awl K L (φ P/φ Q)=ψ (μ P)/ψ (μ Q):=by
 rw[map_div₀,unS,unS]
lemma eiU (D:kA) (P Q:K[X]) (v:L) (d:(μ Q).eval v≠0)
 (g:acq D P Q≠0) (f:(h D).natDegree<=4):
 let y:=move v (ψ (μ P)/ψ (μ Q))
 let z:=V(y) ((h D).map (Xd v))
 high (r51 D P Q v) z/\¬high (r51 D P Q v+1) z:=by
 intro y z
 have n:μ Q≠0:=fun e=>d (by rw[e,eval_zero])
 have b:Q≠0:=fun e=>n (by rw[e,map_zero])
 have j:μ (acq D P Q)≠0:=ME.mapped g
 have a:=congrArg (move v) (cqj (h D) (μ P) (μ Q) n f)
 rw[diJ _ _ _ b,map_mul,map_pow,aSW,aWU v (μ Q),<-map_pow ψ] at a
 change move v (ψ (μ (acq D P Q)))=ψ ((taylor v (μ Q))^4)*z at a
 constructor
 ·apply aGk (Q:=(taylor v (μ Q))^4) (by rw[eval_pow,taylor_eval,zero_add];exact pow_ne_zero _ d)
  rw[<-a,aWU]
  exact aTm ((uqU _ _ _).mpr (pow_rootMultiplicity_dvd _ _))
 intro r
 have c:=high.mul (high.basic ((taylor v (μ Q))^4)) r
 rw[zero_add,<-a] at c
 have k:rootMultiplicity v (μ (acq D P Q))+1<=rootMultiplicity v (μ (acq D P Q)):=
  (le_rootMultiplicity_iff j).mpr (fN7 v c)
 omega
end ugI
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
end UnitBlendPlace60
section UnitBlendFinite60
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K-> K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
include NL in
lemma lg1 (l:adH D) (S:pX D) (E:∀i,D.k i<=3)
 (sh:aoV w G J m e g A p₀ q₀) (N:2*m+14<=e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (qn:∀j∈U,(μ (Q j)).eval v≠0)
 (R:∀j∈U,alz D (P j) (Q j)=0/\acq D (P j) (Q j)≠0)
 (k:Option L→↥U->ℕ) (ke:∀i:↥U,k (some v) i=bQq D (P i) (Q i) v):
 bWN w G J m e g A p₀ q₀ k (some v) /\
 bHH w G m g p₀ q₀ k (some v) (4*(rootMultiplicity v (uho D):ℝ)+ur3 D v):=by
 let z:=u3w D v
 let r (i:K):=r51 D (P i) (Q i) v
 let B:=U.sup r
 obtain⟨c,an,hp,rn,rs,cf,ch,O⟩:=hG3 l v z U P Q B qn R (fun i F=>Finset.le_sup (f:=r) F)
 obtain⟨wa,n,o,x,W,T,wd,mx⟩:=mGU l S E v c an hp rn (b2e cf) (b2e ch)
 choose s sr sy st sm using fun j:↥U=>O j j.property
 let y (i:↥U):=move v (ψ (μ (P i))/ψ (μ (Q i)))
 let p:=up w p₀ q₀ (some v)
 let q:=dn q₀ (some v)
 have qq (i:↥U):(q i).eval 0≠0:=by
  change (taylor v (μ (Q i))).eval 0≠0
  rw[taylor_eval,zero_add];exact qn i i.property
 have M (i:↥U):ψ (q i)*y i=ψ (p i):=by
  have b:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  have t:=congrArg (move v) (mul_div_cancel₀ (ψ (μ (P i))) b)
  rw[map_mul,aWU,aWU] at t
  exact t
 have u (i:↥U):(p i).eval 0=z*(q i).eval 0↔(μ (P i)).eval v=z*(μ (Q i)).eval v:=by
  change (taylor v (μ (P i))).eval 0=z*(taylor v (μ (Q i))).eval 0↔_
  rw[taylor_eval,taylor_eval,zero_add]
 have ex (i:↥U):high (r i) (V(y i) ((h D).map (Xd v)))/\
    ¬high (r i+1) (V(y i) ((h D).map (Xd v))):=
  eiU D _ _ v (qn i i.property) (R i i.property).2 l.hc.le
 constructor
 ·refine a2E.aWx (f:=(f D).map (Xd v)) (g:=g.map (Xd v)) (B:=A.map (Xd v)) NL z p q y (fun i=>r i) (k (some v)) (uvq D v) (fzV D v)
    (natDegree_map_le.trans l.hc.le) (natDegree_map_le.trans l.fc)
    (natDegree_map_le.trans sh.gd) (natDegree_map_le.trans sh.bd) N qq M ?_ ?_
    (fun i=>(ex i).1) (fun i=>(ex i).2) wd ?_ ?_
  ·intro i
   have d:=congrArg (move v) (eq i).1
   rw[map_mul,aSW,aSW,(u4s NL v _).1] at d
   exact d.symm
  ·intro i
   have d:=congrArg (move v) (eq i).2
   rw[map_mul,map_mul,map_pow,map_pow,aSW,aSW,aSW,(u4s NL v _).2,
    mul_assoc] at d
   exact d
  ·intro i F
   by_cases H:0<uvq D v
   ·have eq:=(x.2.2.2 (mx H).1).1.first (s i) ((st i).mpr ((u i).mp F))
    have t:=(s i).step 0
    rw[(s i).zero,eq,zero_add] at t
    have a:=(s i).leR (0+1)
    have b:(s i).r=r i:=sr i
    have k:=(mx H).2
    exact⟨by omega,fun e=>by have:=k.2 e;omega⟩
   exact⟨by omega,by omega⟩
  ·intro i
   rw[ke,bQq,if_congr (u i) rfl rfl]
 refine a2E.span x s p q y (C z) qq M ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have a:=sy i
  rw[mhs] at a
  exact a
 ·intro i
  rw[ke,bQq,W,sr,if_congr (st i) rfl rfl]
  rfl
 ·intro i;exact Nat.le_add_left _ _
 rw[rs]
 exact add_le_add le_rfl (by exact_mod_cast T)
