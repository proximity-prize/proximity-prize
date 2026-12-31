import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.CropPole
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
namespace Atlas71.Crop.Diag
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
noncomputable section
open Atlas71.Crop.Pole MvPolynomial Finset
open Koala6971.Order2 (grade2)
open scoped Classical Pointwise

/-- A term can only pick up contributions from terms above it in both
ordinary degree and derivative degree. -/
def above(d e:Exp):Prop:=
 grade2 e≤grade2 d∧e 1+e 2≤d 1+d 2

def top{R:Type*} [CommRing R](P:J R)(e:Exp):Prop:=
 ∀d∈P.support,above d e→wt d≤wt e

variable{R:Type*} [CommRing R]{P Q:J R}{d e:Exp}{a b:R}
def lower(d:Exp)(P:J R):Prop:=
 ∀e∈P.support,above d e∧wt e<wt d

def lead(d:Exp)(a:R)(P:J R):Prop:=
 ∃Q:J R,P=monomial d a+Q∧lower d Q

lemma lower_add(hp:lower d P)(hq:lower d Q):lower d (P+Q):=by
 intro e he
 rcases mem_union.mp (support_add he) with h | h
 · exact hp _ h
 · exact hq _ h

lemma lower_mul(hp:lower d P)(hq:lower e Q):lower (d+e) (P*Q):=by
 intro x hx
 obtain⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hx)
 have hm:=hp _ hu
 have hn:=hq _ hv
 simp only[above,grade2,wt,Finsupp.add_apply] at hm hn ⊢
 omega

lemma lower_monomial(hp:lower d P)(e:Exp)(b:R):
  lower (d+e) (P*monomial e b):=by
 intro x hx
 obtain⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hx)
 have he:v=e:=mem_singleton.mp (support_monomial_subset hv)
 subst v
 have hm:=hp _ hu
 simp only[above,grade2,wt,Finsupp.add_apply] at hm ⊢
 omega

lemma lead_mul(hp:lead d a P)(hq:lead e b Q):lead (d+e) (a*b) (P*Q):=by
 obtain⟨p,rfl,hp⟩:=hp
 obtain⟨q,rfl,hq⟩:=hq
 refine⟨p*monomial e b+q*monomial d a+p*q,?_,?_⟩
 · rw[←monomial_mul_monomial]
   ring
 · apply lower_add _ (lower_mul hp hq)
   apply lower_add (lower_monomial hp e b)
   rw[add_comm d]
   exact lower_monomial hq _ _

lemma lead_pow(h:lead d a P)(n:ℕ):lead (n•d) (a^n) (P^n):=by
 induction n with
 | zero=>
  rw[zero_smul,pow_zero,pow_zero]
  exact⟨0,by rw[add_zero];rfl,by simp[lower]⟩
 | succ n ih=>
  rw[succ_nsmul,pow_succ,pow_succ]
  exact lead_mul ih h

lemma lower_c(d:Exp)(b:R)(h:0<wt d):lower d (C b):=by
 intro x hx
 have he:x=0:=mem_singleton.mp (support_monomial_subset hx)
 subst x
 simp[above,grade2,wt] at h ⊢
 exact h

lemma lower_cx(d:Exp)(j:Fin 3)(b:R)
  (h:above d (Finsupp.single j 1))(h':wt (Finsupp.single j 1)<wt d):
  lower d (C b*MvPolynomial.X j):=by
 intro x hx
 rw[MvPolynomial.X,C_mul_monomial] at hx
 have he:x=Finsupp.single j 1:=mem_singleton.mp (support_monomial_subset hx)
 exact he.symm ▸ show above d (Finsupp.single j 1)∧wt (Finsupp.single j 1)<wt d from ⟨h,h'⟩

lemma transform_lead(H A B G D E:R)(i:Fin 3):
  lead (Finsupp.single i 1) H (transform H A B G D E i):=by
 have hX (j:Fin 3):C H*MvPolynomial.X j=monomial (Finsupp.single j 1) H:=by
  rw[MvPolynomial.X,C_mul_monomial,mul_one]
 fin_cases i
 · change lead (Finsupp.single 0 1) H (transform H A B G D E 0)
   refine⟨C G,?_,lower_c _ _ (by norm_num[wt,Finsupp.single_apply])⟩
   change C H*MvPolynomial.X 0+C G=_
   rw[hX]
 · change lead (Finsupp.single 1 1) H (transform H A B G D E 1)
   refine⟨C A*MvPolynomial.X 0+C D,?_,
    lower_add (lower_cx _ _ _ (by norm_num[above,grade2,Finsupp.single_apply]) (by norm_num[wt,Finsupp.single_apply])) (lower_c _ _ (by norm_num[wt,Finsupp.single_apply]))⟩
   change C H*MvPolynomial.X 1+C A*MvPolynomial.X 0+C D=_
   rw[hX,add_assoc]
 · change lead (Finsupp.single 2 1) H (transform H A B G D E 2)
   refine⟨C A*MvPolynomial.X 1+C B*MvPolynomial.X 0+C E,?_,
    lower_add (lower_add (lower_cx _ _ _ (by norm_num[above,grade2,Finsupp.single_apply]) (by norm_num[wt,Finsupp.single_apply]))
     (lower_cx _ _ _ (by norm_num[above,grade2,Finsupp.single_apply]) (by norm_num[wt,Finsupp.single_apply]))) (lower_c _ _ (by norm_num[wt,Finsupp.single_apply]))⟩
   change C H*MvPolynomial.X 2+C A*MvPolynomial.X 1+C B*MvPolynomial.X 0+C E=_
   simp only[hX,add_assoc]

lemma monomial_lead(H A B G D E:R)(d:Exp)(a:R):
  lead d (H^grade2 d*a) (fwd H A B G D E (monomial d a)):=by
 have hc:lead (0:Exp) a (C a):=⟨0,by rw[add_zero];rfl,by simp[lower]⟩
 have hp:=lead_mul (lead_mul (lead_mul hc (lead_pow (transform_lead H A B G D E 0) (d 0)))
  (lead_pow (transform_lead H A B G D E 1) (d 1))) (lead_pow (transform_lead H A B G D E 2) (d 2))
 have hd:0+d 0•(Finsupp.single (0:Fin 3) (1:ℕ)) +
   d 1•Finsupp.single 1 1+d 2•Finsupp.single 2 1=d:=by
  ext j
  fin_cases j<;>simp[Finsupp.single_apply]
 rw[hd,show a*H^d 0*H^d 1*H^d 2=H^grade2 d*a by simp only[grade2,pow_add];ring] at hp
 rw[mon_eq]
 simp only[fwd,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
 exact hp

lemma top_coeff(H A B G D E:R)(P:J R)(e:Exp)(he:e∈P.support)(ht:top P e):
  (fwd H A B G D E P).coeff e=H^grade2 e*P.coeff e:=by
 have hterm (d:Exp) (hd:d∈P.support):
   (fwd H A B G D E (monomial d (P.coeff d))).coeff e =
    if d=e then H^grade2 d*P.coeff d else 0:=by
  obtain⟨Q,hQ,hq⟩:=monomial_lead H A B G D E d (P.coeff d)
  have hn:e∉Q.support:=by
   intro h
   obtain⟨ha,hb⟩:=hq _ h
   exact(ht _ hd ha).not_gt hb
  rw[hQ,MvPolynomial.coeff_add,notMem_support_iff.mp hn,add_zero,coeff_monomial]
 conv_lhs=>rw[P.as_sum,map_sum,coeff_sum]
 rw[Finset.sum_congr rfl hterm]
 simp[he]

end
end Atlas71.Crop.Diag
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

namespace Atlas71.Crop.Diag
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 grade2)
open Koala7000.TriNodeRank Koala7000.Plucker Atlas71.Crop.Pole
open scoped Classical

def floorTop(n c:ℕ)(U:Submodule L Source2):Prop:=
 ∀F∈U, ∀e∈F.support,top F e→c*(n-grade2 e)≤(F.coeff e).natDegree

theorem one_top{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (i:Fin 2)(n g:ℕ){F:Source2}
  (hp:F∈singleBlockPoleSliceSpace Crt i n g)(e:Exp)
  (he:e∈F.support)(ht:top F e):
  liftBlock (Dpole.block i)^(n-grade2 e)∣embed (F.coeff e):=by
 have h:=(mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
 rw[Koala7054.Contact.hasse_id] at h
 let G:=singleLift i Crt
 let H:=liftBlock (Dpole.block i)
 change (MvPolynomial.C (H^n):RawSource2) ∣
  (forward2Gen (Dpole.block i) G).toRingHom F at h
 rw[forward_eq,RingHom.comp_apply] at h
 have hh:H≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hinj:Function.Injective embed:=
  Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
 have he':e∈(MvPolynomial.map embed F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_map]
  exact(map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
 have ht':top (MvPolynomial.map embed F) e:=by
  intro d hd ha
  apply ht _ _ ha
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hd
  exact MvPolynomial.mem_support_iff.mpr ((map_ne_zero_iff embed hinj).mp hd)
 obtain⟨Q,hQ⟩:=h
 have hc:=congrArg (fun T:RawSource2=>T.coeff e) hQ
 change (fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G)
   (MvPolynomial.map embed F)).coeff e=(MvPolynomial.C (H^n)*Q).coeff e at hc
 rw[top_coeff _ _ _ _ _ _ _ e he' ht',MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul] at hc
 by_cases hn:grade2 e≤n
 · refine⟨Q.coeff e,mul_left_cancel₀ (pow_ne_zero (grade2 e) hh) ?_⟩
   change H^grade2 e*embed (F.coeff e)=H^grade2 e*(H^(n-grade2 e)*Q.coeff e)
   rw[hc,←mul_assoc,←pow_add,Nat.add_sub_of_le hn]
 · rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
   exact one_dvd _

theorem both_top{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (D w g f A B k W:ℕ):
  floorTop (D+w) (2*h) (bothPoles Crt D w g f A B k W):=by
 intro F hF e he ht
 let H:=fun i:Fin 2=>liftBlock (Dpole.block i)
 have hm (i:Fin 2):H i≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hdeg (i:Fin 2):(H i).natDegree=h:=by
  unfold H liftBlock
  rw[Polynomial.natDegree_map,Dpole.degree]
 have hc:IsCoprime (H 0) (H 1):=
  Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
 have hd:H 0^(D+w-grade2 e)*H 1^(D+w-grade2 e)∣embed (F.coeff e):=
  (hc.pow (m:=D+w-grade2 e) (n:=D+w-grade2 e)).mul_dvd
   (one_top Crt 0 (D+w) g hF.1.2 e he ht)
   (one_top Crt 1 (D+w) f hF.2 e he ht)
 have hinj:Function.Injective embed:=
  Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
 have hnz:embed (F.coeff e)≠0:=
  (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
 have hbound:=Polynomial.natDegree_le_of_dvd hd hnz
 rw[Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
 have hle:(embed (F.coeff e)).natDegree≤(F.coeff e).natDegree:=
  Polynomial.natDegree_map_le
 linarith only[hbound,hle]

end
end Atlas71.Crop.Diag

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

private def factors(A B:ℕ):ℤ:=((A:ℤ)+1)*(B+1)
private def cost(A B w t k W q:ℕ):ℤ:=
 factors A B*((w:ℤ)-t+1)*((W:ℤ)+w-q*(k:ℤ))

/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade(D A B w P t k W q c:ℕ)
  (hq:q≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:floorTop (D+w) c U):
  ∃V:Submodule L Source2,V≤U ∧
  (Module.finrank L U:ℤ)≤Module.finrank L V+cost A B w t k W q ∧
  ∀F∈V, ∀e∈F.support,top F e→e 1+e 2=t→ grade2 e≠q:=by
 let shift:=c*(D+w-q)
 let card:=W+w-q*k
 let J:=Fin (A+1)×Fin (B+1)×Fin (w-t+1)×Fin card
 let exp (r:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
 let seed (i j:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![i,j]
 let Φ:U →ₗ[L] (J→ L):=
  { toFun:=fun F x=>coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
    map_add':=fun F G=>by
     funext x
     exact coeffAt2_add _ _ _ _ _
    map_smul':=fun c F=>by
     funext x
     exact coeffAt2_smul _ _ _ _ _ }
 let embed:LinearMap.ker Φ →ₗ[L] Source2:=U.subtype.comp (LinearMap.ker Φ).subtype
 have hinj:Function.Injective embed:=by
  intro x y h
  exact Subtype.ext (Subtype.ext h)
 refine⟨LinearMap.range embed, ?_, ?_, ?_⟩
 · rintro F ⟨x,rfl⟩
   exact x.1.2
 · have hnull:=Φ.finrank_range_add_finrank_ker
   have hrange:=(LinearMap.range Φ).finrank_le
   have heq:(Module.finrank L (J→ L):ℤ)=cost A B w t k W q:=by
    have hcard:(card:ℤ)=(W:ℤ)+w-q*(k:ℤ):=by
     have hqk:=Nat.mul_le_mul_right k hq
     unfold card
     rw[Nat.cast_sub (by omega)]
     push_cast
     ring
    simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
     Module.finrank_self,mul_one,J,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
     Nat.cast_add,Nat.cast_one,Nat.cast_sub ht,hcard,cost,factors]
    ring
   rw[LinearMap.finrank_range_of_inj hinj, ←heq]
   omega
 · rintro F ⟨x,rfl⟩ e he hm ht' hq'
   let F:=x.1.1
   have hF:F∈U:=x.1.2
   change e∈F.support at he
   let a:=(F.coeff e).natDegree
   have ha:shift≤a:=by
    have h:=hmin F hF e he hm
    rw[hq'] at h
    exact h
   have hlead:(F.coeff e).coeff a≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
   obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
   have hne:coeffAt2 F e a s≠0:=MvPolynomial.mem_support_iff.mp hs
   have hel:triWeightedEligible D w w (w/2) A B (k+c) (W+c*(D+w)) e a s:=by
    by_contra hn
    exact hne (hU hF e a s hn)
   obtain⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩:=hel
   rw[hq'] at hdeg
   unfold jetOrder2 at hdeg
   rw[Nat.mul_add] at hdeg
   have hf:shift+q*c=c*(D+w):=by
    unfold shift
    rw[mul_comm q c,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
   let j:J:=(⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card;omega⟩)
   have h0':=congrFun (LinearMap.mem_ker.mp x.2) j
   change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1))=0 at h0'
   have heq:exp (e 2)=e:=by
    unfold grade2 at hq'
    ext i
    fin_cases i<;>simp[exp]<;>omega
   have heq':seed (s 0) (s 1)=s:=by
    ext i
    fin_cases i<;>simp[seed]
   rw[heq,heq',Nat.add_sub_of_le ha] at h0'
   exact hne h0'

private theorem remove_strip(D A B w P t k W d m c:ℕ)
  (hd:d+m≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:floorTop (D+w) c U):
  ∃V:Submodule L Source2,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   factors A B*((w:ℤ)-t+1)*m*(2*((W:ℤ)+w)-k*(2*(d:ℤ)+m+1)) ∧
  ∀F∈V, ∀e∈F.support,top F e→e 1+e 2=t→ grade2 e≤d+m→ grade2 e≤d:=by
 induction m with
 | zero=>exact⟨U,le_rfl,by simp,fun _ _ _ _ _ _ h=>h⟩
 | succ m ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  obtain⟨V',hV',hstep',hkeep'⟩:=remove_grade D A B w P t k W (d+m+1) c
   (by omega) ht hP hW V (hV.trans hU) (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · unfold cost at hstep'
    push_cast at hstep' ⊢
    linarith only[hstep,hstep']
  · intro F hF e he hm htop hdeg
    have hne:=hkeep' F hF e he hm htop
    exact hkeep F (hV' hF) e he hm htop (by omega)

theorem remove_corner(D A B w P k W n c:ℕ)
  (hd:2*P≤D)(hw:P≤w)(hn:n≤P)(hW:D*k≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:floorTop (D+w) c U):
  ∃V:Submodule L Source2,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   ((A:ℤ)+1)*(B+1)*fee P (ambBase D w k W 0) (2*k) n ∧
  ∀F∈V, ∀e∈F.support,top F e→keep D w P n e:=by
 induction n with
 | zero=>exact⟨U,le_rfl,by simp[fee],fun _ _ _ _ _ _ _ _=>by omega⟩
 | succ n ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  let t:=w-P+n+1
  let d:=D-2*(n+1)
  obtain⟨V',hV',hstep',hkeep'⟩:=remove_strip D A B w P t k W d (2*(n+1)) c
   (by unfold d;omega) (by unfold t;omega) (by unfold t;omega) hW V (hV.trans hU)
   (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · have ht:(t:ℤ)=w-(P:ℤ)+n+1:=by unfold t;omega
    have hdeg:(d:ℤ)=D-2*(n+(1:ℤ)):=by unfold d;omega
    rw[ht,hdeg] at hstep'
    unfold factors at hstep'
    rw[fee]
    unfold ambBase at hstep ⊢
    simp only[Nat.cast_zero,sub_zero] at hstep ⊢
    push_cast at hstep'
    linarith only[hstep,hstep']
  · intro F hF e he hm j hj hjn ht
    by_cases h:j≤n
    · exact hkeep F (hV' hF) e he hm j hj h ht
    have hj':j=n+1:=by omega
    subst j
    have hdeg:grade2 e≤D:=by
     have hlead:=Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
     obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
     have hel:triWeightedEligible D w w (w/2) A B (k+c) (W+c*(D+w)) e (F.coeff e).natDegree s:=by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
     exact hel.1.1
    exact hkeep' F hF e he hm ht (by unfold d;omega)

open Atlas71.Crop.Pole (wt)

theorem keep_all{D w P:ℕ}(hw:P≤w)(F:Source2)
  (hu:∀e∈F.support,e 1+e 2≤w)
  (hk:∀e∈F.support,top F e→keep D w P P e):
  ∀e∈F.support,keep D w P P e:=by
 intro e he
 let V:=F.support.filter (fun d=>above d e)
 have he':e∈V:=Finset.mem_filter.mpr ⟨he,le_rfl,le_rfl⟩
 obtain⟨d,hd,hm⟩:=Finset.exists_max_image V wt ⟨e,he'⟩
 obtain⟨hd',ha,hb⟩:=Finset.mem_filter.mp hd
 have ht:top F d:=by
  intro f hf hz
  apply hm
  exact Finset.mem_filter.mpr ⟨hf,ha.trans hz.1,hb.trans hz.2⟩
 intro j hj hjp hje
 have hv:=hu d hd'
 let u:=d 1+d 2-(w-P)
 have hv':=hk d hd' ht u (by unfold u;omega) (by unfold u;omega) (by unfold u;omega)
 unfold grade2 at ha
 unfold u at hv'
 omega

end
end Atlas71.Crop.Diag

-- Two-pole accounting adapted from SkyMass with physical contact imposed last.

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical

theorem contact_bound(S D w P k W c A B:ℕ)(word:I→ L)
  (hw:2*P≤w)(hd:w+2*P≤D)
  (hs:2*S+8*P≤w+2*D)(hW:D*k≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:floorTop (D+w) c U):
  36*(Module.finrank L U:ℤ)+((A:ℤ)+1)*(B+1)*rebate S D w P k W 0 ≤
   36*((Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*triRank S D w w (w/2)) +
     (Module.finrank L (U⊓physical2 word S:Submodule L Source2):ℤ)):=by
 obtain⟨V,hV,hcost,hkeep⟩:=remove_corner D A B w P k W P c (by omega) (by omega)
  le_rfl hW U hU hmin
 have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
  (Submodule.inclusion_injective hV)
 have:Module.Finite L (cover S D w P P):=cover_finite _ _ _ _ _
 have hrect:=(hV.trans hU).trans (triWeightedAmbient_le_rect D w w (w/2) A B (k+c) (W+c*(D+w)))
 have hcontact:=cover_codim_le (S:=S) hrect word (cover S D w P P) (by
  intro F hF e a s hne
  have he:e∈F.support:=by
   by_contra hn
   exact hne (by simp[coeffAt2,MvPolynomial.notMem_support_iff.mp hn])
  have ht:TriSupport D w w (w/2) e:=by
   by_contra hn
   exact hne (hrect hF e a s (fun h=>hn h.1))
  have hu:∀d∈F.support,d 1+d 2≤w:=by
   intro d hd'
   have hn:=Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd')
   obtain⟨s',hs'⟩:=MvPolynomial.support_nonempty.mpr hn
   have hu:TriSupport D w w (w/2) d:=by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hs'
     (hrect hF d _ s' (fun h=>hnot h.1))
   unfold TriSupport at hu
   omega
  exact cover_support S D w P P e (by rwa[Nat.sub_add_cancel (by omega)])
   (keep_all (by omega) F hu (hkeep F hF) e he))
 have hmon:Module.finrank L (V⊓physical2 word S:Submodule L Source2) ≤
   Module.finrank L (U⊓physical2 word S:Submodule L Source2):=
  Submodule.finrank_mono (inf_le_inf_right _ hV)
 have hcod:(Module.finrank L V:ℤ) ≤
   (Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
    (Module.finrank L (U⊓physical2 word S:Submodule L Source2):ℤ):=by
  exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
 have hrank:=cover_bound S D w P P hw hd hs le_rfl
 rw[Nat.sub_add_cancel (show P≤w by omega)] at hrank
 have hloc:=mul_le_mul_of_nonneg_left hrank
  (show 0≤(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)) by positivity)
 have hsum:=congrArg (fun x:ℤ=>(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1))*x)
  (fee_total P (locBase S D w P) 4)
 have hsum':=congrArg (fun x:ℤ=>((A+1:ℤ)*(B+1))*x)
  (fee_total P (ambBase D w k W 0) (2*k))
 unfold rebate
 linarith only[hcost,hcod,hloc,hsum,hsum']

theorem physical_rank_up
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:PoleData h)(Crt:CRTLift Dpole)
  (word:I→ L)(S T k D w g f A B P:ℕ)
  (hw:2*P≤w)(hd:w+2*P≤D)(hs:2*S+8*P≤w+2*D)
  (hW:D*(k-2*h)≤S*T+w)(hk:2*h≤k):
  36*balance h S T k D w w (w/2) g f A B +
   ((A:ℤ)+1)*(B+1)*rebate S D w P (k-2*h) (S*T) 0 ≤
   36*(Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
     impose Crt word S D w g f):ℤ):=by
 let t:=w
 let u:=w/2
 let Amb:=TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=triWeightedAmbient_finite_and_finrank D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L Source2:=Amb
 have hU1_le:U1≤TriRectAmbient D w t u A B:=
  triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w))
 have hcodim2:=singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L Source2:=U1⊓singleBlockPoleSliceSpace Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤TriRectAmbient D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L Source2:=U2⊓singleBlockPoleSliceSpace Crt 1 (D+w) f
 have hsub (A g:ℕ):(((A+1)*(D+w)*triCount D w t u-((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*triCount D w t u -
     ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=by
  set P0:=(A+1)*pluckerU D w t u (D+w) g
  set G0:=pluckerG D w t u (D+w) g
  set M0:=(A+1)*(D+w)*triCount D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=simple_pole_kernel_finrank_ge L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=singleSeedSlice_finite_and_finrank L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*pluckerU D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*triCount D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*triCount D w t u -
    ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*triCount D w t u -
    ((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*triCount D w t u -
    (k:ℤ)*triDegreeSum D w t u+triIndexSum D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 have hU3:U3≤Amb:=inf_le_left.trans inf_le_left
 have:Module.Finite L U3:=Module.Finite.of_injective (Submodule.inclusion hU3)
  (Submodule.inclusion_injective hU3)
 have heAmb:U3≤TriWeightedAmbient D w w (w/2) A B ((k-2*h)+2*h) (S*T+2*h*(D+w)):=by
  rw[Nat.sub_add_cancel hk]
  exact hU3
 have hcod:=contact_bound S D w P (k-2*h) (S*T) (2*h) A B word hw hd hs hW U3 heAmb
  (both_top Crt D w g f A B k (S*T+2*h*(D+w)))
 have heq:
   (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w))⊓impose Crt word S D w g f) =
    U3⊓physical2 word S:=by
  ext F
  constructor
  · intro hp
    exact⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
  · intro hp
    exact⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
 rw[heq]
 unfold balance
 dsimp only[U1,t,u] at hc2 hc3 h2 h3 hdim_Amb'
 linarith only[hcod,hc2,hc3,h2,h3,hdim_Amb']

end
end Atlas71.Crop.Diag
