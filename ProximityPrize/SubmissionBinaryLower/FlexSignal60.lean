import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
set_option Elab.async false
set_option linter.all false
section UnitFlexOutside60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ ugW
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open uhr
variable {s:pX D} {r U:K[X]}
namespace aGI
variable {f:DF s} (m:aGI f T r U)
section
end
end aGI
namespace ah3
variable {b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
lemma hV6:
  (∑x∈(MA t.W).filter (fun x=>token D x=1),t.uk6 x)=
  ∑i∈ugY D,t.uk6 (some (DJ i)):=by
  rw[Finset.sum_filter,ugi.b1j t.inc _ (by simp[token])
   (fun x n=>by simp[token,bOJ D n]),<-Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (DJ i))=1)=ugY D:=by
   ext i
   simp only[token,a8Y,a6p,ugY,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
lemma l2D (clear:∀j:I,2<=D.k j-> T.eval (BinaryIRSProfile.domain j)≠0) (f:DF s):
  (∑x∈(MA t.W).filter (fun x=>token D x=1),t.uk6 x)<=
  aq5 t.tier.e*((ac7 D).card:ℝ)+DF.ais t.tier.e*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.tier.e=14 then 182/5 else 37)*D.n3:=by
  rw[t.hV6]
  have b:=Finset.sum_le_sum (s:=ugY D) fun i a=>t.fxS NL clear f i (Finset.mem_filter.mp a).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,dyH,<-Nat.cast_sum] at b
  have p:=fTf (ugY D) (ac7 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (u80 t.tier.high)) le_rfl) le_rfl)
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
def urT (e:ℕ) (B:BiPoly L):ℝ:=
 if e=14 then ((B.coeff 14).rootMultiplicity 0:ℝ)/(500/2317) else 0
lemma dia (e:ℕ) (B:BiPoly L):0<=urT e B:=by
 unfold urT
 split<;>positivity
def bF6 (a p:I->ℕ):I->ℕ:=
 if ∀i,p i=1->a i=0 then p else fun _=>0
namespace aG5
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I-> L[X]}
section
lemma nXH [Infinite L] (y:L) (d:h.natDegree=4):
 ∃w,KO h 4 P Q (fun i=>if (P i).eval 0=y*(Q i).eval 0 then 1 else 0) w:=by
 let f:=fun a:L=>C y+C a*X
 have c:Function.Injective f:=by
  intro a b e
  change C y+C a*X=C y+C b*X at e
  exact C_injective (mul_right_cancel₀ X_ne_zero (add_left_cancel e))
 have l:h≠0:=by intro e;simp[e] at d
 have g:∃a:L,h.eval (f a)≠0:=by
  by_contra! k
  apply Set.infinite_range_of_injective c
  exact h.roots.finite_toSet.subset (by rintro _ ⟨a,rfl⟩;exact(mem_roots l).mpr (k a))
 obtain⟨a,m⟩:=g
 have j:form h 4 (f a) 1≠0:=by rwa[bro _ _ _ d.le]
 exact⟨_,Or.inr ⟨f a,j,le_rfl,fun i=>by simp[f]⟩⟩
private lemma itx (y:L) (o:h.natDegree=4)
  (a b:I->ℕ) (s:∀i,form h 4 (P i) (Q i)≠0)
  (n:∀i,b i=(form h 4 (P i) (Q i)).rootMultiplicity 0)
  (le:∀i,b i<=a i)
  (v:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0):
  KO h 4 P Q (bF6 a (fun i=>if (P i).eval 0=y*(Q i).eval 0 then 1 else 0)) 0:=by
 unfold bF6
 split
 case isFalse=>exact Or.inl (fun _=>rfl)
 rename_i t
 by_cases e:∃i,(P i).eval 0=y*(Q i).eval 0
 case neg=>exact Or.inl fun i=>if_neg (fun p=>e ⟨i,p⟩)
 obtain⟨i,c⟩:=e
 have m:(Q i).eval 0≠0:=by
  intro q
  exact(v i).elim (fun k=>k (by rw[c,q,mul_zero])) (fun k=>k q)
 have f:=le i
 rw[t i (if_pos c),n i] at f
 have g:(evalRingHom (0:L)) (form h 4 (P i) (Q i))≠0:=
  fun j=>(Nat.not_lt_of_ge f) ((rootMultiplicity_pos (s i)).mpr j)
 have d:(h.map (evalRingHom (0:L))).natDegree<=4:=natDegree_map_le.trans o.le
 rw[aGb] at g
 change form (h.map (evalRingHom (0:L))) 4 ((P i).eval 0) ((Q i).eval 0)≠0 at g
 rw[a5s _ _ _ _ m d,c,mul_div_cancel_right₀ _ m] at g
 have l:(evalRingHom (0:L)) (form h 4 (C y) 1)≠0:=by
  rw[aGb,map_one,bro _ _ _ d,coe_evalRingHom,eval_C]
  exact right_ne_zero_of_mul g
 have u:form h 4 (C y) 1≠0:=fun j=>l (by rw[j,map_zero])
 have r:¬(form h 4 (C y) 1).IsRoot 0:=l
 exact Or.inr ⟨C y,u,(rootMultiplicity_eq_zero r).le,fun i=>by rw[eval_C]⟩
lemma l9u [Fintype I] [Infinite L] {z:ℝ} (F:0< Fintype.card I)
  (ee:e=13\/e=14) (y:L) (tt:t=0) (pv:0<v) (ze:z=UT e) (lo:13<=e) (hi:e<=15) (G:(C (X^c)*h).natDegree=4) (bd:B.natDegree<=e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (W:h.map (evalRingHom 0)≠0)
  (vp:0< v-> B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (S:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  let d:=bF6 a (fun i=>if (P i).eval 0=y*(Q i).eval 0 then (1:ℕ) else 0)
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then 23 else (160/3:ℝ))/n*(∑i,(d i:ℝ))<=(if e=13 then 27/2 else if e=14 then 15 else 27)*(c:ℝ)+19*t+urT e B:=by
  subst t z
  intro n a M d
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have E (i:I):a i=b i+c:=(charge h _ _ _ _ (S i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have u:=vp pv
  have A:resultant h B 4 e≠0:=by
   rw[resultant_C_mul_left] at rn
   exact right_ne_zero_of_mul rn
  have re:aCt h B e P Q b (fun _=>0) 0 V 0 0:=by
   refine⟨Or.inl (fun _=>rfl),?_,bd,A,Or.inl W,fun _=>⟨rfl,u⟩,
    qn,pq,fun i=>(charge _ _ _ _ _ (S i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at W;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at G
    exact G
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[E];unfold V;omega]
   exact g
  have l (i:I):3*b i+V+0*0<=M i:=by
   change _<=3*a i+2*v+2*0
   rw[E];unfold V;omega
  have r:aiO h B 4 e P Q b (azl b (fun _=>0) V 0) M:=by
   simpa only[pow_zero,C_1,one_mul] using re.inputs l
  have hs:aEi h B 4 e P Q b (azl b (fun _=>0) V 0):=by
   intro i
   refine⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+azl b (fun _=>0) V 0 j=3*b j+V by unfold azl;omega]
   exact re.raw j
  have hh:h.natDegree=4:=by
   rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero))
    (show h≠0 by intro e;rw[e,Polynomial.map_zero] at W;contradiction),natDegree_C,zero_add] at G
   exact G
  have tr:KO h 4 P Q d 0:=itx y hh a b
    (fun i=>(charge _ _ _ _ _ (S i)).1) (fun _=>rfl)
    (fun i=>by rw[E];omega) pq
  have k (i:I):d i<=1:=by
   unfold d bF6
   split
   · change (if (P i).eval 0=y*(Q i).eval 0 then (1:ℕ) else 0)<=1
     split
     ·exact le_rfl
     ·exact Nat.zero_le 1
   ·exact Nat.zero_le 1
  have O (i:I):d i<=M i:=by have:=l i;have:=k i;omega
  obtain⟨R,T,H,U,rp,_,_,_,hr,hw,_,uo,_,D,N⟩:=r.drU (fun i=>by have:=l i;omega)
    O tr (c:=0) (V:=V) (fun i=>by simp[azl]) ⟨u,hs⟩ 1 (by norm_num)
  rw[Nat.cast_zero] at hw
  have np:0<n:=by unfold n;exact_mod_cast F
  have q:=N (UT e/n) ((1:ℝ)/2*V)
  rw[show UT e/n*(Fintype.card I:ℝ)=UT e from div_mul_cancel₀ _ np.ne'] at q
  have p:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+c*e:=by
   rw[resultant_C_mul_left,<-pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*e) A
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[E,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw[p,te,mul_add,<-mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ np.ne']
  have o:0<=(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  have m:=dia e B
  have vg:(1:ℝ)<=v:=by exact_mod_cast pv
  have r2:=mul_le_mul_of_nonneg_right (show (2:ℝ)<=V by linarith only[ve,vg,Nat.cast_nonneg (α:=ℝ) c]) rp
  have w:(∑i,(d i:ℝ))<=n:=by
   simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show (d i:ℝ)<=1 by exact_mod_cast k i)
  have hm:1/n*(∑i,(d i:ℝ))<=1:=by field_simp;exact w
  have h0:0<=1/n*(∑i,(d i:ℝ)):=by positivity
  have J (x:ℝ):x/n=x*(1/n):=by ring
  rcases ee with rfl|rfl <;> norm_num[uhc,UT] at D q ⊢ <;>
   (first | rw[J (313/50)] at q ⊢ | rw[J (89/10)] at q ⊢) <;>
   (first | rw[J (23)] | rw[J (160/3)]) <;>
   linarith only[q,ve,mul_le_mul_of_nonneg_left D o,mul_nonneg o rp,
    Nat.cast_nonneg (α:=ℝ) c,vg,m,hr,hw,rp,r2,mul_le_mul_of_nonneg_left uo o,hm,h0]
lemma hNq [Fintype I] [Infinite L] {z:ℝ} (A:0< Fintype.card I)
  (S:e=13\/e=14) (tt:t=0) (pv:0<v) (ze:z=UT e) (lo:13<=e) (hi:e<=15) (G:(C (X^c)*h).natDegree=4) (bd:B.natDegree<=e)
  (O:resultant (C (X^c)*h) B 4 e ≠0) (J:h.map (evalRingHom 0)≠0)
  (vp:0< v-> B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (F:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (E:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then 10 else if e=14/\t=0 then 12 else 0)*(v:ℝ)<=(if e=13 then 19 else if e=14 then 68/5 else 27)*(c:ℝ)+19*t+urT e B:=by
  subst t z
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have w (i:I):a i=b i+c:=(charge h _ _ _ _ (E i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have o:=vp pv
  have p:resultant h B 4 e≠0:=by
   rw[resultant_C_mul_left] at O
   exact right_ne_zero_of_mul O
  have D:aCt h B e P Q b (fun _=>0) 0 V 0 0:=by
   refine⟨Or.inl (fun _=>rfl),?_,bd,p,Or.inl J,fun _=>⟨rfl,o⟩,
    qn,F,fun i=>(charge _ _ _ _ _ (E i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at J;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at G
    exact G
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[w];unfold V;omega]
   exact g
  have k (i:I):3*b i+V+0*0<=M i:=by
   change _<=3*a i+2*v+2*0
   rw[w];unfold V;omega
  have m:aiO h B 4 e P Q b (azl b (fun _=>0) V 0) M:=by
   simpa only[pow_zero,C_1,one_mul] using D.inputs k
  have W:aEi h B 4 e P Q b (azl b (fun _=>0) V 0):=by
   intro i
   refine⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+azl b (fun _=>0) V 0 j=3*b j+V by unfold azl;omega]
   exact D.raw j
  obtain⟨R,T,H,U,rp,_,_,_,_,_,_,_,_,r,u⟩:=m.drU (fun i=>by have:=k i;omega)
    (fun i=>Nat.zero_le _) D.aln (c:=0) (V:=V) (fun _=>rfl) ⟨o,W⟩ 0 (by norm_num)
  have N:0<n:=by unfold n;exact_mod_cast A
  have q:=u (UT e/n) ((if e=13 then 1/2 else 5/8)*V)
  rw[show UT e/n*(Fintype.card I:ℝ)=UT e from div_mul_cancel₀ _ N.ne'] at q
  have l:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+c*e:=by
   rw[resultant_C_mul_left,<-pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*e) p
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[w,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw[l,te,mul_add,<-mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ N.ne']
  have s:0<=(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  have d:=dia e B
  rcases S with rfl|rfl <;> norm_num[uhc,UT] at r q ⊢ <;>
   linarith only[q,ve,mul_le_mul_of_nonneg_left r s,mul_nonneg s rp,
     Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,d]
lemma ljf [Fintype I] [Infinite L] {z:ℝ} (g:0< Fintype.card I)
  (top:e=14->B.coeff 14≠0) (ze:z=UT e) (s:13<=e) (p:e<=15) (o:(C (X^c)*h).natDegree=4) (bd:B.natDegree<=e)
  (E:resultant (C (X^c)*h) B 4 e ≠0) (q:h.map (evalRingHom 0)≠0)
  (G:0< v-> B.map (evalRingHom 0)≠0) (D:∀i,Q i≠0)
  (A:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (l:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=aoi a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then (if t=0 then 10 else 8) else if e=14/\t=0 then 12 else 0)*(v:ℝ)<=(if e=13 then 19 else if e=14 then 68/5 else 27)*(c:ℝ)+19*t+urT e B:=by
  have w (he:e=14) (r:ℕ) (div:C (X^r)∣B):(r:ℝ)<=(500/2317)*urT e B:=by
   have u:r<=(B.coeff 14).rootMultiplicity 0:=by
    apply(le_rootMultiplicity_iff (a:=0) (top he)).mpr
    obtain⟨J,H⟩:=div
    rw[H,coeff_C_mul,C_0,sub_zero]
    exact dvd_mul_right _ _
   rw[urT,if_pos he,mul_div_cancel₀ _ (by norm_num)]
   exact_mod_cast u
  have b:=(hFi g (dia e B) (.inl ⟨.inr (.inl ⟨ze,rfl,w⟩),rfl⟩) s p o bd E q G D A l raw)
  by_cases m:e=13
  ·by_cases d:t=0
   ·rcases Nat.eq_zero_or_pos v with f|f
    ·norm_num[m,f,d] at b ⊢;exact b
    simpa only[if_pos d] using hNq g (.inl m) d f ze s p o bd E q G D A l raw
   norm_num[m,d] at b ⊢;linarith only[b,Nat.cast_nonneg (α:=ℝ) t]
  by_cases k:e=14
  ·by_cases d:t=0
   ·rcases Nat.eq_zero_or_pos v with f|f
    ·norm_num[k,f,d] at b ⊢;exact b
    simpa only[if_pos d] using hNq g (.inr k) d f ze s p o bd E q G D A l raw
   norm_num[k,d] at b ⊢;exact b
  simp only[m,k,if_false,false_and] at b ⊢;exact b
end
end aG5
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]} (f:Frame w G H J e g h B P Q)
include f
lemma meE [Fintype I] [Infinite L] {z:ℝ}
  (d:0< Fintype.card I) (ze:z=UT e)
  (top:e=14->B.coeff 14≠0) (s:13<=e) (r:e<=15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
   X^(2*api T x)*form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L-> I->ℕ) (A:p x=fun _=>0)
  (y:L) (o:e=13\/e=14) (M:api T x=0) (E:0<ald w G g x):
  ∃c:ℕ,(C (X^c):L[X][X])∣RG w H h x /\
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
   aSx w H J e h B x-3*(z/n)^2*(∑i,∑j,aDV w G H g h P Q p x i j)
    +(if e=13 then 23 else (160/3:ℝ))/n*(∑i,(bF6 (agb w H 4 h P Q x) (fun k=>if (up w P Q x k).eval 0=y*(dn Q x k).eval 0 then 1 else 0) i:ℝ))<=(if e=13 then 27/2 else if e=14 then 15 else 27)*(c:ℝ)+19*api T x+urT e (RG w J B x):=by
  have n:=aUL f.btC.gn w H x
  obtain⟨c,u,v,D⟩:=aSB n.1
  have bd:(RG w J B x).natDegree<=e:=by
   by_cases m:B=0
   ·subst B
    cases x
    ·exact(uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact(aUL m w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have l:=f.b0j x
  have fn (i:I):form (RG w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,aIo 4 f.hc (f.sheet.pd i)]
   exact ay3 (f.fn i) _ _
  refine⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at l
  unfold agb at raw
  rw[v] at fn raw
  unfold aDV agb aSx
  rw[A,v]
  have a:e=14->(RG w J B x).coeff 14≠0:=by
   intro q
   rw[bdf]
   exact ay3 (top q) _ _
  have b:=aG5.l9u (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=RG w J B x) (v:=ald w G g x) (t:=api T x) d o y M E ze s r hd bd l D (f.bPQ x)
   (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x) fn raw
  exact b
lemma m1b [Fintype I] [Infinite L] {z:ℝ}
  (d:0< Fintype.card I) (ze:z=UT e)
  (top:e=14->B.coeff 14≠0) (q:13<=e) (o:e<=15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*agb w H 4 h P Q x i+2*ald w G g x) ∣
   X^(2*api T x)*form (RG w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L-> I->ℕ) (r:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣RG w H h x /\
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(agb w H 4 h P Q x i:ℝ))+uhc e*ald w G g x-
   aSx w H J e h B x-3*(z/n)^2*(∑i,∑j,aDV w G H g h P Q p x i j)
    +(if e=13 then (if api T x=0 then 10 else 8) else if e=14/\api T x=0 then 12 else 0)*(ald w G g x:ℝ)<=(if e=13 then 19 else if e=14 then 68/5 else 27)*(c:ℝ)+19*api T x+urT e (RG w J B x):=by
  have n:=aUL f.btC.gn w H x
  obtain⟨c,u,v,s⟩:=aSB n.1
  have bd:(RG w J B x).natDegree<=e:=by
   by_cases l:B=0
   ·subst B
    cases x
    ·exact(uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact(aUL l w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have k:=f.b0j x
  have fn (i:I):form (RG w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,aIo 4 f.hc (f.sheet.pd i)]
   exact ay3 (f.fn i) _ _
  refine⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at k
  unfold agb at raw
  rw[v] at fn raw
  unfold aDV agb aSx
  rw[r,v]
  have a:e=14->(RG w J B x).coeff 14≠0:=by
   intro m
   rw[bdf]
   exact ay3 (top m) _ _
  have b:=aG5.ljf (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=RG w J B x) (v:=ald w G g x) (t:=api T x) d a ze q o hd bd k s (f.bPQ x)
   (fun i=>ay3 (f.sheet.qn i) _ _) (f.sheet.brn x) fn raw
  exact b
end Frame
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
def avo (x:Option L):ℝ:=
 t.uk6 x-urT t.tier.e (RG W₀ t.tier.J A x)
lemma u7b (x:Option L):t.avo x<=t.uk6 x:=
 sub_le_self _ (dia _ _)
lemma chg (a:t.tier.e=13) (x:Option L):t.avo x=t.uk6 x:=by
 simp[avo,urT,show t.tier.e≠14 by omega]
lemma cqr (a:t.tier.e=14):A.coeff 14≠0:=by
 have d:=t.tier.actual14 a
 have n:A≠0:=by intro z;rw[z,natDegree_zero] at d;omega
 simpa only[d] using (show A.coeff A.natDegree≠0 from leadingCoeff_ne_zero.mpr n)
lemma fxN (a:ℝ) (bound:(∑x∈MA t.W,t.avo x)<=a):
 (∑x∈MA t.W,t.uk6 x)<=a+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0):=by
 simp only[avo,Finset.sum_sub_distrib] at bound
 refine(sub_le_iff_le_add.mp bound).trans (add_le_add_right ?_ _)
 by_cases b:t.tier.e=14
 ·have d:=t.cqr b
  have c:=t.tier.bc 14 d
  have u:(A.coeff 14).natDegree<=t.tier.J-14*W₀:=by omega
  have m:=dzl t.W d u
  simp only[urT,if_pos b,bdf,<-Finset.sum_div,<-Nat.cast_sum]
  rw[<-show ((t.tier.J-14*W₀:ℕ):ℝ)=(t.tier.J:ℝ)-14*(W₀:ℕ) by
      rw[Nat.cast_sub (show 14*W₀<=t.tier.J by omega)];push_cast;rfl]
  exact div_le_div_of_nonneg_right (by exact_mod_cast m) (by norm_num)
 simp only[urT,if_neg b,Finset.sum_const_zero,le_refl]
include NL in
lemma leO (x:Option L) (h:¬token D x=1)
 (zero:∀y,x=some y-> arA D T y=0):
 ∃c:ℕ,(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ x/\t.avo x+(if t.tier.e=13 then (if api (μ T) x=0 then 10 else 8) else if t.tier.e=14/\api (μ T) x=0 then 12 else 0)*(ald W₀ t.tier.G a x:ℝ)<=(if t.tier.e=13 then 19 else if t.tier.e=14 then 68/5 else 27)*(c:ℝ)+19*api (μ T) x:=by
 have g:token D x=0:=by have:=dz6 D x;omega
 let p:=anH t.P t.Q (target D) (arA D T)
 have f:p x=fun _=>0:=by
  funext i
  cases x with
  | none=>rfl
  | some y=>simp only[p,anH,zero y rfl,ite_self]
 have n:0< Fintype.card (↥t.KT):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 obtain⟨c,d,b⟩:=t.frame.m1b n rfl t.cqr t.tier.low t.tier.high x (μ T) (t.raw NL x) p f
 refine⟨c,d,?_⟩
 unfold avo
 rw[sub_add_eq_add_sub]
 apply sub_le_iff_le_add.mpr
 unfold uk6
 simp only[<-show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,g,
  Nat.add_zero,f,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[aDV,f] at b
 exact b
include NL in
lemma dsI (x:Option L) (d:¬token D x=1)
 (zero:∀y,x=some y-> arA D T y=0):
 ∃c:ℕ,(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ x/\t.avo x<=(if t.tier.e=13 then 19 else if t.tier.e=14 then 68/5 else 27)*(c:ℝ)+19*api (μ T) x:=by
 obtain⟨c,a,b⟩:=t.leO NL x d zero
 refine⟨c,a,le_trans (le_add_of_nonneg_right (by split_ifs<;>positivity)) (b.trans ?_)⟩
 exact add_le_add (mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg c)) le_rfl
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexOutside60
section UnitFlexFinite60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open DF (ais)
set_option maxHeartbeats 2000000
include NL in
lemma hJ9
  {f:DF s} (m:aGI f T r U) (C:uh7 D T) (R:r≠0)
  (n:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
  (x:L) (o:¬token D (some x)=1)
  (c:ℝ) (z:c=0\/c=1/\(μ (D.gj 2)).eval x=0/\t.tier.e=13/\μ (D.gj 2)∣A.coeff 13/\∃j:I,DJ j=x/\D.k j=1/\T.eval (BinaryIRSProfile.domain j)≠0):
  t.avo (some x)+c<=(if x∈aA2 D then uiI t.tier.e else 0)+
   (40*(ordK(x,U):ℝ)+50*ordK(x,T)+23*ordK(x,r)+ais t.tier.e*ordK(x,m.q)):=by
  by_cases l:∃j:I,DJ j=x/\D.k j=1/\T.eval (BinaryIRSProfile.domain j)≠0
  ·obtain⟨j,rfl,B,E⟩:=l
   have v:DJ j∈aA2 D:=Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,B⟩,rfl⟩
   rw[if_pos v]
   obtain⟨d,g,u⟩:=t.hV5 NL j B E c (z.imp_right fun h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
   have b:=m.finite t.ct C n (DJ j) o g
   refine(add_le_add_left (t.u7b _) _).trans (u.trans ?_)
   have p:3*(d:ℝ)<=3*ordK(DJ j,U)+3*ordK(DJ j,T)+ordK(DJ j,m.q):=by exact_mod_cast b
   have M:0<=(ordK(DJ j,r):ℝ):=by positivity
   have N:0<=(ordK(DJ j,T):ℝ):=by positivity
   have O:0<=(ordK(DJ j,U):ℝ):=by positivity
   have Q:0<=(ordK(DJ j,m.q):ℝ):=by positivity
   unfold ais
   split_ifs<;>linarith only[p,M,N,O,Q,Nat.cast_nonneg (α:=ℝ) d]
  have G:c=0:=z.resolve_right (fun k=>l k.2.2.2.2)
  rw[G,add_zero]
  have zero:∀y,some x=some y->arA D T y=0:=by
   intro y J
   obtain rfl:=Option.some.inj J
   by_cases a:∃j:I,DJ j=x
   case neg=>exact u7v D T a
   obtain⟨j,rfl⟩:=a
   rw[u0n,bdc,if_neg]
   rintro(k|ll)
   ·apply o
    rw[token,a8Y,a6p,if_pos k]
   exact l ⟨j,rfl,ll⟩
  obtain⟨d,g,w⟩:=t.dsI NL (some x) o zero
  have b:=m.finite t.ct C n x o g
  have H:0<=(if x∈aA2 D then uiI t.tier.e else 0):=by
   unfold uiI;split_ifs<;>norm_num
  refine w.trans (le_trans ?_ (le_add_of_nonneg_left H))
  change (if t.tier.e=13 then 19 else if t.tier.e=14 then 68/5 else 27)*(d:ℝ)+19*ordK(x,T)<=_
  have p:3*(d:ℝ)<=3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast b
  unfold ais
  split_ifs<;>linarith only[p,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) (ordK(x,U)),
    Nat.cast_nonneg (α:=ℝ) (ordK(x,r)),Nat.cast_nonneg (α:=ℝ) (ordK(x,T))]
lemma hWh:
  (∑x∈(MA t.W).filter (fun x=>¬token D x=1),t.uk6 x)=
  t.uk6 none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.uk6 (some x):=by
  rw[Finset.sum_filter,MA,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L-> Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]
lemma hWi:
  (∑x∈(MA t.W).filter (fun x=>¬token D x=1),t.avo x)=
  t.avo none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.avo (some x):=by
  rw[Finset.sum_filter,MA,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L-> Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFinite60
section UnitFlexSignal60
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
lemma hRS (z η n w H G q p N A r a:ℝ)
  (zl:6<=z) (M:z<=46/5) (Q:1<= η) (s:70000000<=n) (U:0<=w) (m:0<=H)
  (o:H<=4596300) (l:0<=G) (R:0<=N) (nu:N<=2097152)
  (O:0<=A) (h:A<=1476421) (E:r<=11650)
  (B:0<=q) (f:q<=n*r) (u:n*A<=p)
  (c:6*(z/n)*(n*H+4*q)+6*(z/n)*η*p-
  3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))<=a):
  6*z*(H+4*r+η*A)-3*z^2*(w+2*r)<=a+70+G/100000:=by
 have d:0< n:=by linarith
 have g:0<=z:=by linarith
 have J:0<=z/n:=by positivity
 have T:z/n<=1/1000:=(div_le_iff₀ d).mpr (by linarith)
 have e:=mul_nonneg (mul_nonneg J
   (show 0<= η-z/n by linarith)) (sub_nonneg.mpr u)
 have ext:=mul_nonneg (sq_nonneg (z/n)) (show 0<=n*w+2*q by positivity)
 have v:=mul_nonneg (sq_nonneg (z/n)) (sub_nonneg.mpr f)
 have S:0<=r:=nonneg_of_mul_nonneg_right (B.trans f) d
 have C:=(div_le_iff₀ d).mpr (show q<=r*n by rwa [mul_comm])
 have b:6*(z/n)*(n*H+4*q)+6*(z/n)*η*(n*A)-
    3*(z/n)^2*(3*(n*H+4*(n*r))+2*n*G+2*(n*A)+n*N+n*(n*w+2*q))<=a:=by
  linarith only[c,e,ext,v]
 have t:6*z*(H+4*(q/n)+η*A)-3*z^2*(w+2*(q/n))<=
   a+3*z^2/n*(3*(H+4*r)+2*G+2*A+N):=by
  field_simp at b ⊢
  linarith only[b]
 have j:3*z^2/n<=254/70000000:=(div_le_iff₀ d).mpr (by
   linarith only[s,mul_self_le_mul_self g M])
 have k:=mul_le_mul_of_nonneg_right j (show 0<=3*(H+4*r)+2*G+2*A+N by positivity)
 have D:=mul_nonneg (mul_nonneg g (show 0<=z-4 by linarith)) (sub_nonneg.mpr C)
 linarith only[t,D,k,nu,h,o,E,l]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open DF (ais)
include t in
lemma lNh:
 let z:ℝ:=UT t.tier.e
 let n:ℝ:=Fintype.card (↥t.KT)
 let p:=anH t.P t.Q (target D) (arA D T)
 let η:ℝ:=ue3 t.tier.e
 let a:=2097152-(D.n0:ℝ)-D.n1
 6*(z/n)*aPq H₀ 4 t.Q+6*(z/n)*η*aHA t.W p+29*a-3*(η+3)^2*a+
 uhc t.tier.e*(t.tier.G:ℝ)-
 ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
 3*(z/n)^2*(3*aPq H₀ 4 t.Q+2*n*t.tier.G+2*aHA t.W p+n*a+bn3 W₀ t.Q) <=
  ∑x∈MA t.W,t.uk6 x:=by
 intro z n p η a
 simp only[uk6,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
  t.gbW,t.cVV,t.dx8]
 apply sub_le_sub
 ·exact sub_le_sub le_rfl t.dz7
 ·exact mul_le_mul_of_nonneg_left t.ein (by positivity)
lemma gah (d a:ℝ) (f:0<=d) (g:d<=1476421)
 (h:(Fintype.card (↥t.KT):ℝ)*d<=aHA t.W (anH t.P t.Q (target D) (arA D T)))
 (width:b+T.natDegree<=11650) (j:H₀<=4596300)
 (bound:(∑x∈MA t.W,t.uk6 x)<=a):
 let w:ℝ:=W₀
 let c:ℝ:=H₀
 let z:ℝ:=UT t.tier.e
 let η:ℝ:=ue3 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 6*z*(c+4*r+η*d)-3*z^2*(w+2*r)<=
  a-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*c+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 intro w c z η r
 have p:=(t.lNh).trans bound
 have m:70000000<=(Fintype.card (↥t.KT):ℝ):=by rw[Fintype.card_coe];exact_mod_cast t.n
 have l:0<=2097152-(D.n0:ℝ)-D.n1:=by
  have k:=D.asJ
  norm_num[N] at k
  have q:(D.n0:ℝ)+D.n1<=2097152:=by exact_mod_cast (by omega:D.n0+D.n1<=2097152)
  linarith
 have o:2097152-(D.n0:ℝ)-D.n1<=2097152:=by linarith
 apply hRS z η (Fintype.card (↥t.KT)) w c t.tier.G _
   (aHA t.W (anH t.P t.Q (target D) (arA D T))) _ d r _
   (by unfold z UT;split_ifs<;>norm_num) (by unfold z UT;split_ifs<;>norm_num)
   (by unfold η ue3;split_ifs<;>norm_num)
   m (by unfold w;positivity) (by unfold c;positivity) (by unfold c;exact_mod_cast j)
   (by positivity) l o f g (by unfold r;exact_mod_cast width) _ t.gbX h
 ·norm_num only[aPq,bn3,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w c z η
  norm_num only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end ah3
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
def aRi (D:kA) (T:K[X]) (ℓ:ℕ):ℝ:=1476421-(ℓ:ℝ)-Df D T
lemma hSp {ℓ:ℕ} {c p q:K[X]} {A B:K[X]}
  (v:p=c*A) (g:q*T=c*B) (e:IsCoprime q jF)
  (d:1476421<=(uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D T):
  aRi D T ℓ<=∑j:I,((if (μ A).eval (DJ j)=ι (D.y j)*(μ B).eval (DJ j)
      then bdc D T j else 0:ℕ):ℝ):=by
  let J:=uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)
  have u:(1476421:ℝ)<=(J.card:ℝ)+ℓ+Df D T:=by exact_mod_cast d
  refine le_trans (b:=(J.card:ℝ)) (by unfold aRi;linarith only[u]) ?_
  rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[<-Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i;exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
  refine Finset.sum_le_sum fun i _=>?_
  by_cases f:i∈J
  ·obtain⟨s,t⟩:=Finset.mem_sdiff.mp f
   obtain⟨m,l,a⟩:=Finset.mem_filter.mp s
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (usH e i) l
   rw[g,eval_mul] at n
   rw[v,g,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
   have o:(μ A).eval (DJ i)=ι (D.y i)*(μ B).eval (DJ i):=by
      change (A.map ι).eval _=_*(B.map ι).eval _
      rw[DJ,eval_map_apply,eval_map_apply,<-map_mul]
      exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
   have k:D.k i≠0:=fun h=>t (Finset.mem_filter.mpr ⟨m,h⟩)
   have r:2<=D.k i\/D.k i=1/\T.eval (BinaryIRSProfile.domain i)≠0:=by
    by_cases h:2<=D.k i
    ·exact .inl h
    exact .inr ⟨by omega,l⟩
   rw[ite_eq_left f,ite_eq_left o,bdc,ite_eq_left r];norm_num
  ·rw[ite_eq_right f];exact Nat.cast_nonneg _
structure aZq (D:kA) (T r U:K[X]) (ℓ:ℕ) (P Q:ι'-> L[X]):Prop where
 signal:∀i,aRi D T ℓ<=∑j:I,(anH P Q (target D) (arA D T) (some (DJ j)) i:ℝ)
 XA:∀i,IsCoprime (μ r) (Q i)
 det:∀i j,μ r∣P i*Q j-Q i*P j
 val:∀i,∃C₀ M:L[X],IsCoprime (μ r) C₀/\IsCoprime (μ r) M /\
  C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ r)^4*(μ U)*M
 rc:IsCoprime r jF
 detT:∀i j,μ T∣P i*Q j-Q i*P j
 uv68:U∣r
 valT:∃G:L[X],G∣μ T/\G∣μ (EuclideanDomain.gcd T (D.gj 0))/\
  C ((μ T)^4*G)∣(D.f1.map μ).scaleRoots (μ T)/\∀i,∃C₀ M:L[X],IsCoprime (μ T) C₀/\IsCoprime (μ T) M /\
  C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ T)^4*G*M
 bNB:∀i,μ T∣Q i
namespace ah3
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
lemma fvf (j:aZq D T r U ℓ t.P t.Q):
 (Fintype.card (↥t.KT):ℝ)*aRi D T ℓ<= aHA t.W (anH t.P t.Q (target D) (arA D T)):=by
 rw[aHA,Finset.sum_comm]
 have b (i:↥t.KT):aRi D T ℓ<=∑x∈MA t.W,(anH t.P t.Q (target D) (arA D T) x i:ℝ):=by
  rw[b1j t.inc _ (by rw[anH,Nat.cast_zero]) (fun x n=>by simp[anH,u7v D T n])]
  exact j.signal i
 have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
 rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
 exact m
