import ProximityPrize.SubmissionLower.CropWeight
import ProximityPrize.SubmissionLower.CropPole
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.LiftGate
import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.LegacyPart183
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop.Diag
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
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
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
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Atlas71.Physical (denominator layer allowed horizon budget)
def gain(h:ℕ):ℤ:=
 6758129780906306221077120000000-2970463929157435677120000000*h
def mass(h:ℕ):ℤ:=Atlas71.Physical.mass h+gain h
theorem gain_eq(h:ℕ)(hi:h≤5433):
  (((3611999:ℕ):ℤ)+1)*(((277199:ℕ):ℤ)+1) *
   rebate 64489 88021 28892 4700 (131071+h-2*h) (64489*178363) 0=36*gain h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold gain rebate locBase ambBase
 rw[hc]
 push_cast [Nat.cast_sub (show 2*h≤131071+h by omega)]
 ring
theorem layer_rank{h:ℕ}(lo:980≤h)(hi:h≤5433)
  {Dpole:PoleData h}(Crt:CRTLift Dpole)(word:I→ L):
  mass h≤(Module.finrank L (layer (allowed Crt word) h 0):ℤ):=by
 have hlo:0<h:=by omega
 have hhi:h<K1.p:=by change h<2130706433;omega
 have hbound:=Diag.physical_rank_up hlo hhi Dpole Crt word
  64489 178363 (131071+h) 88021 28892 0 0 3611999 277199 4700
  (by decide) (by decide) (by decide) (by omega) (by omega)
 have hgain:=gain_eq h hi
 rw[hgain] at hbound
 unfold mass layer allowed horizon
 rw[Nat.sub_zero]
 linarith only[hbound,budget h]
theorem level880{h N:ℕ}(lo:980≤h)(hn:mass h≤N):
  (12238600:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass Atlas71.Physical.mass gain at hn
 unfold denominator
 omega
theorem level1080{h N:ℕ}(lo:1515≤h)(hn:mass h≤N):
  (14194000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass Atlas71.Physical.mass gain at hn
 unfold denominator
 omega
end
end Atlas71.Crop
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTop71 -/
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 nai6
 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
 seedToPoly5 polySeedToPoly5 hasseZ5)
variable{P:Source2}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
variable{D w S A B τ v W k r i j l t:ℕ}
open Koala7000.StaticSurface (embedL4 zvCoeff4)
open Koala7000.StaticDiff (zCoeff)
open Koala7000.FloorBeforeFrob (Poly5 coeff_zCoeff zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
abbrev Index:=Fin 3 →₀ ℕ
abbrev Tag:=Fin 2 →₀ ℕ
abbrev Slice:=MvPolynomial (Fin 4) L
abbrev Amb(D w A B k W:ℕ):=TriWeightedAmbient D w w (w/2) A B k W
def slice(P:Source2)(i j:ℕ):=zCoeff i ((sourceToPoly5 P).coeff j)
def part(x:Index)(a:ℕ):Fin 4 →₀ ℕ:=
 Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2) +
  Finsupp.single 3 a
lemma read(P:Source2)(x:Index)(a:ℕ)(u:Tag):
  (zvCoeff4 P (u 0) (u 1)).coeff (part x a)=coeffAt2 P x a u:=by
 rw[coeff_zvCoeff4]
 have he_eq:jetMon3 (part x a 0) (part x a 1) (part x a 2)=x:=by
  ext k;fin_cases k<;>simp[part,jetMon3]
 have hm3:part x a 3=a:=by simp[part]
 have hu_eq:Finsupp.single (0:Fin 2) (u 0)+Finsupp.single 1 (u 1)=u:=by
  ext k;fin_cases k<;>simp
 rw[he_eq,hm3,hu_eq]
lemma down_amb(h:W≤v):Amb D w A B k W≤Amb D w A B k v:=by
 intro P hP x a u hn
 exact hP x a u (fun hx=>hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)
lemma empty_amb(hk:2≤k)(h:P∈Amb D w A B k 0):P=0:=by
 ext x a u
 apply h
 intro hc
 have hu:=Nat.mul_le_mul_left (grade2 x) hk
 have hv:=hc.2.2
 unfold grade2 jetOrder2 at *
 omega
lemma tag_right{x:Index}{u:Tag}(h:P∈Amb D w A B k (W+1))
  (ha:coeffAt2 P x a u≠0)(hb:¬triWeightedEligible D w w (w/2) A B k W x a u):
  u 0≤A∧u 1≤B∧a+grade2 x*k=W+jetOrder2 x:=by
 have hh:triWeightedEligible D w w (w/2) A B k (W+1) x a u:=by
  by_contra hn
  exact ha (h _ _ _ hn)
 have hn:¬ a+grade2 x*k<W+jetOrder2 x:=fun he=>hb ⟨hh.1,hh.2.1,he⟩
 have hd:=hh.2.2
 exact⟨hh.2.1.1,hh.2.1.2,by omega⟩
def multi(b:Polynomial L)(r:ℕ):Slice:=
 ∑l∈range (r+1),MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)
lemma multi_eq(b:Polynomial L)(hr:b.natDegree≤r):
  embedL4 (multi b r)=MvPolynomial.C (algebraMap (Polynomial L) BaseField b):=by
 have hh:=Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
 unfold multi
 rw[map_sum]
 conv=>rhs;rw[hh,map_sum,map_sum]
 refine sum_congr rfl fun l _=> ?_
 rw[Koala7000.FloorBeforeFrob.embedL4_monomial,Polynomial.C_mul_X_pow_eq_monomial]
 simp[MvPolynomial.monomial_zero']
lemma part_add(x:Index)(a:ℕ)(hl:l≤r):
  part x (a+r)=part x (a+(r-l))+Finsupp.single 3 l:=by
 unfold part
 conv=>rhs;rw[add_assoc, ←Finsupp.single_add,show a+(r-l)+l=a+r by omega]
lemma high_eq(x:Index)(a:ℕ)(u:Tag)(b:Polynomial L)(r:ℕ)
  (hn:∀t:ℕ,a<t→coeffAt2 P x t u=0):
  (zvCoeff4 P (u 0) (u 1)*multi b r).coeff (part x (a+r)) =
   b.coeff r*coeffAt2 P x a u:=by
 rw[multi,mul_sum,MvPolynomial.coeff_sum]
 rw[sum_eq_single_of_mem r (by simp)]
 · rw[part_add x a (le_refl r),MvPolynomial.coeff_mul_monomial,read,
     Nat.sub_self,Nat.add_zero,mul_comm]
 · intro l hl hd
   replace hl:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[part_add x a hl,MvPolynomial.coeff_mul_monomial,read,hn _ (by omega),zero_mul]
lemma read_sum(T:Finset ι)(c:ι→ L)(f:ι→ Source2)(x:Index)(a:ℕ)(u:Tag):
  coeffAt2 (∑i∈T,c i•f i) x a u= ∑i∈T,c i*coeffAt2 (f i) x a u:=by
 induction T using Finset.induction_on with
 | empty=>simp[Koala6971.Order2.coeffAt2_zero]
 | insert i s h ih=>
  rw[sum_insert h,sum_insert h,Koala6971.Order2.coeffAt2_add,
   Koala6971.Order2.coeffAt2_smul,ih]
variable[Fintype ι]{f:ι→ Source2}
lemma relation(hf:∀i,f i∈Amb D w A B k (W+1))(b:ι→ Polynomial L)
  (hb:∀i,(b i).natDegree≤r)
  (hz:∀j l:ℕ, ∑i,algebraMap (Polynomial L) BaseField (b i)•slice (f i) j l=0):
  (∑i,(b i).coeff r•f i)∈Amb D w A B k W:=by
 intro x a u hn
 rw[read_sum]
 by_cases hc:∀i,coeffAt2 (f i) x a u=0
 · simp[hc]
 push Not at hc
 obtain⟨i,hi⟩:=hc
 obtain⟨_ha,_hj,he⟩:=tag_right (hf i) hi hn
 have hu:∀i t,a<t→coeffAt2 (f i) x t u=0:=by
  intro i t h
  apply hf i
  intro hq
  have hv:=hq.2.2
  omega
 have hz': ∑i,zvCoeff4 (f i) (u 0) (u 1)*multi (b i) r=0:=by
  apply embedL4_injective
  rw[map_sum,map_zero embedL4, ←hz (u 0) (u 1)]
  refine sum_congr rfl fun i _=> ?_
  rw[map_mul,multi_eq _ (hb i),slice,zCoeff_coeff_sourceToPoly5,
    MvPolynomial.smul_eq_C_mul,mul_comm]
 have hn':=congrArg (fun q:Slice=>q.coeff (part x (a+r))) hz'
 rw[MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero] at hn'
 refine Eq.trans ?_ hn'
 exact sum_congr rfl fun i _=>(high_eq x a u (b i) r (hu i)).symm
lemma free_layer(hf:∀i,f i∈Amb D w A B k (W+1))
  (ht:∀c:ι→ L,(∑i,c i•f i)∈Amb D w A B k W→ ∀i,c i=0):
  LinearIndependent BaseField (fun i (j l:ℕ)=>slice (f i) j l):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc k
 by_contra hk
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial L)) c
 simp only[IsLocalization.IsInteger,RingHom.mem_rangeS,Algebra.smul_def] at hd
 choose b hb using hd
 have hd0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
  (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
 have hbk:b k≠0:=by
  intro h
  have h':=hb k
  rw[h,map_zero] at h'
  exact mul_ne_zero hd0 hk h'.symm
 let S:=univ.filter fun i=>b i≠0
 have hS:S.Nonempty:=⟨k,mem_filter.mpr ⟨mem_univ _,hbk⟩⟩
 let r:=S.sup fun i=>(b i).natDegree
 obtain⟨i,hi,hr⟩:=exists_mem_eq_sup S hS fun i=>(b i).natDegree
 have hu:∀l,(b l).natDegree≤r:=by
  intro l
  by_cases h:b l=0
  · simp[h]
  exact le_sup (f:=fun i=>(b i).natDegree) (mem_filter.mpr ⟨mem_univ _,h⟩)
 have hz:∀j l:ℕ, ∑i,algebraMap (Polynomial L) BaseField (b i)•slice (f i) j l=0:=by
  intro j l
  have h':=congrFun (congrFun hc j) l
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h'
  simp_rw [hb,mul_smul]
  rw[←Finset.smul_sum,h',smul_zero]
 have he:=ht _ (relation hf b hu hz) i
 change r=_ at hr
 rw[hr,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_eq_zero] at he
 exact(mem_filter.mp hi).2 he
end
end Atlas71.Physical
noncomputable section
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable{h i j:ℕ}{U:Submodule L Source2}
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
/- AtlasLayers71 -/
section
instance finite_layer (U:Submodule L Source2) (h i:ℕ):Module.Finite L (layer U h i):=by
 unfold layer
 have hf:Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999
  277199 (131071+h) (horizon h-i)):=(triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) 3611999
  277199 (131071+h) (horizon h-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
  (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (horizon h-i)) inf_le_left
theorem layer_le(hij:i≤j):layer U h j≤layer U h i:=by
 exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish(U:Submodule L Source2)(h:ℕ):layer U h (horizon h)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact empty_amb (by omega) ht
def drop(U:Submodule L Source2)(h i:ℕ):=
 finrank L (layer U h i)-finrank L (layer U h (i+1))
theorem drops(U:Submodule L Source2)(h n:ℕ):
  (∑i∈range n,drop U h i)+finrank L (layer U h n)=finrank L (layer U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum(U:Submodule L Source2)(h:ℕ):
  ∑i∈range (horizon h),drop U h i=finrank L (layer U h 0):=by
 have hx:=drops U h (horizon h)
 rw[vanish,finrank_bot,add_zero] at hx
 exact hx
theorem split_basis{E M:Type} [Field E][AddCommGroup M][Module E M]
  (V W:Submodule E M)[Module.Finite E V]:
  ∃(n:ℕ) (f:Fin n→M),
   finrank E V=finrank E ↥(V⊓W)+n ∧
   (∀i,f i∈V)∧ ∀c:Fin n→E,(∑i,c i•f i)∈W→ ∀i,c i=0:=by
 let T:=W.comap V.subtype
 obtain⟨C,hc⟩:=T.exists_isCompl
 have hz:=(Submodule.equivMapOfInjective V.subtype V.subtype_injective T).finrank_eq
 dsimp only[T] at hz
 rw[Submodule.map_comap_subtype] at hz
 let b:=finBasis E C
 let f:=fun i=>V.subtype (C.subtype (b i))
 have hf:∀i,f i∈V:=fun _=>Subtype.property _
 refine⟨finrank E C,f,?_,hf,?_⟩
 · rw[←hz]
   exact(Submodule.finrank_add_eq_of_isCompl hc).symm
 intro c he
 apply Fintype.linearIndependent_iff.mp b.linearIndependent c
 apply C.subtype_injective
 rw[map_zero]
 apply Submodule.disjoint_def.mp hc.disjoint _ _ (Subtype.property _)
 change V.subtype (C.subtype _)∈W
 simp only[map_sum,map_smul]
 exact he
theorem choose_layer(hi:i<horizon h):
  ∃f:Fin (drop U h i)→ Source2,(∀a,f a∈layer U h i) ∧
   LinearIndependent BaseField (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=horizon h-(i+1)
 let T:=Amb 88021 28892 3611999 277199 (131071+h)
 have le:layer U h i≤T (W+1):=by
  rw[show W+1=horizon h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
 have li:=free_layer (fun a=>le (hf a)) ht
 have eq:layer U h i⊓T W=layer U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
end
/- AtlasCap71 -/
section
open Koala6971.Order2 (grade2 jetOrder2 coeffAt2)
open Koala7000.TriNodeRank (triCount)
open scoped Classical
theorem raw_bound{D w A B k W n:ℕ}{f:Fin n→ Source2}
  (hf:∀a,f a∈Amb D w A B k (W+1))
  (ht:∀c:Fin n→ L,(∑i,c i•f i)∈Amb D w A B k W→ ∀i,c i=0):
  n≤triCount D w w (w/2)*((A+1)*(B+1)):=by
 let E:=triSupportFinset D w w (w/2)
 let G:Fin n→(↥E×Fin (A+1)×Fin (B+1))→ L:=fun a x=>
  coeffAt2 (f a) x.1.val (W+jetOrder2 x.1.val-grade2 x.1.val*k)
   (Finsupp.single 0 x.2.1.val+Finsupp.single 1 x.2.2.val)
 have li:LinearIndependent L G:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  apply ht
  intro x j u hn
  rw[read_sum]
  by_cases hall:∀a,coeffAt2 (f a) x j u=0
  · simp[hall]
  push Not at hall
  obtain⟨a,ha⟩:=hall
  obtain⟨h₀,h₁,hj⟩:=tag_right (hf a) ha hn
  have he:triWeightedEligible D w w (w/2) A B k (W+1) x j u:=
   by by_contra h;exact ha (hf a _ _ _ h)
  have hx:x∈E:=mem_triSupportFinset.mpr he.1
  have hu:Finsupp.single (0:Fin 2) (u 0)+Finsupp.single 1 (u 1)=u:=by
   ext i;fin_cases i<;>simp
  have hi:=congrFun hc (⟨x,hx⟩,⟨u 0,by omega⟩,⟨u 1,by omega⟩)
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,G,hu,smul_eq_mul,
   show W+jetOrder2 x-grade2 x*k=j by omega] at hi
  exact hi
 simpa only[finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E,
  card_triSupportFinset] using li.fintype_card_le_finrank
theorem drop_cap(hi:i<horizon h):6*drop U h i≤denominator:=by
 let W:=horizon h-(i+1)
 let T:=Amb 88021 28892 3611999 277199 (131071+h)
 have le:layer U h i≤T (W+1):=by
  rw[show W+1=horizon h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
 have li:=raw_bound (fun a=>le (hf a)) ht
 have eq:layer U h i⊓T W=layer U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop U h i=n by unfold drop;omega]
 have he:triCount 88021 28892 28892 (28892/2)=15356474362984:=by
  exact_mod_cast count
 rw[he] at li
 unfold denominator
 omega
end
end Atlas71.Physical
end
/- AtlasSupply71 -/
noncomputable section
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}
variable{a h:ℕ}{w:K}{U:Submodule L Source2}
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
structure Supply(g:Decoders) (w:K) (t:Finset K) (h:ℕ) (U:Submodule L Source2):Prop where
 lo:980≤h
 hi:h≤5433
 rank:Atlas71.Crop.mass h≤(finrank L (layer U h 0):ℤ)
 contact:∀i<horizon h, ∀P∈layer U h i, ∀z∈t,
  ∀a b m:ℕ,(45478+h)*m+3*h*(a+b)≤ i →
   OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_supply(c:Chord r g t B V F a w)
  (agree:∀z∈t,178363≤(marks r (g z)).card)
  (lo:a+980≤B.natDegree)(hi:B.natDegree≤a+5433)
  (hlift:Atlas71.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a))
   (3*(B.natDegree-a))):
  ∃U,Supply g w t (B.natDegree-a) U:=by
 let h:=B.natDegree-a
 have hlo:980≤h:=by unfold h;omega
 have hhi:h≤5433:=by unfold h;omega
 obtain⟨hₗ,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩:=hlift
 obtain⟨m₀⟩:=(hsplit 0).motion
 obtain⟨m₁⟩:=(hsplit 1).motion
 let word:I→ L:=fun i=>algebraMap K L (r i)
 refine⟨allowed Crt word,hlo,hhi,Atlas71.Crop.layer_rank hlo hhi Crt word,?_⟩
 intro i ih P hP z hz u v m hm
 have hdeg:(liftPoly (g z)).natDegree≤131071+h:=by
  rw[liftPoly,Polynomial.natDegree_map]
  have hh:=c.degree z hz
  unfold h
  omega
 have hit:∀j∈marks r (g z),(liftPoly (g z)).eval (nodeL j)=word j:=by
  intro j hj
  have he:=(Finset.mem_filter.mp hj).2
  dsimp only[liftPoly,nodeL,word]
  rw[Polynomial.eval_map_apply,he]
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 exact Atlas71.Lift.order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg
  (marks r (g z)) (agree z hz) hit (hres z hz) hnode h₀ h₁ hsize hₗ hcap
  (ih.trans (small_height hhi)) (Nat.sub_add_cancel ih.le).le hm
def levelRank(U:Submodule L Source2)(h i:ℕ):ℚ:=
 6*(drop U h i:ℚ)/denominator
def Supply.layers(s:Supply g w t h U)(M:ℕ)
  (hl:M*denominator*(3*h*88024)≤100000000*6*finrank L (layer U h 0)):
  Iris71.Layers (M/100000000:ℚ) where
 n:=horizon h
 scale:=(3*h*88024:ℕ)
 R:=levelRank U h
 pos:=by
  exact_mod_cast (show 0<3*h*88024 by have:=s.lo;omega)
 lower:=fun i _=>by unfold levelRank;positivity
 upper:=by
  intro i hi
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  apply(div_le_iff₀ hd).mpr
  rw[one_mul]
  exact_mod_cast drop_cap (U:=U) hi
 total:=by
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  unfold levelRank
  rw[←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum,full_sum]
  apply(le_div_iff₀ hd).mpr
  have hq:=(Nat.cast_le (α:=ℚ)).mpr hl
  push_cast at hq ⊢
  linarith only[hq]
def Supply.first(s:Supply g w t h U):Iris71.Layers (12238600/100000000:ℚ):=
 s.layers 12238600 (Atlas71.Crop.level880 s.lo s.rank)
def Supply.second(s:Supply g w t h U)(h':1515≤h):
  Iris71.Layers (14194000/100000000:ℚ):=
 s.layers 14194000 (Atlas71.Crop.level1080 h' s.rank)
end Atlas71.Physical
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
/- AtlasPack71 -/
/- Transport lemmas adapted from FiveBase7044, LiftPack7049 and LiftHasse7049. -/
section
noncomputable section
namespace Atlas71.Physical
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
 hasseZ4_zero hasseZ5_add)
open Koala7000.Bezout3Cap (nab7 nat5 naX2)
open Koala7014.Bezout4Cap (HasCap4)
open scoped Classical
abbrev Jets5:=MvPolynomial (Fin 5) BaseField
variable{d t u w a b:ℕ}{F:Poly5}
def pack(K:Type*)[Field K]:
  Polynomial (MvPolynomial (Fin 4) K) ≃ₐ[K] MvPolynomial (Fin 5) K:=
 let j:MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K:=MvPolynomial.rename Fin.castSucc
 AlgEquiv.ofAlgHom
  (Polynomial.eval₂AlgHom j (MvPolynomial.X 4) (fun _=>Commute.all _ _))
  (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),
   Polynomial.C (MvPolynomial.X 2),Polynomial.C (MvPolynomial.X 3),Polynomial.X])
  (by apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[j])
  (by
   apply Polynomial.algHom_ext'
   · apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[j]
   · simp)
lemma pack_C{K:Type*} [Field K](p:MvPolynomial (Fin 4) K):
  pack K (Polynomial.C p)=MvPolynomial.rename Fin.castSucc p:=by simp[pack]
lemma pack_X{K:Type*} [Field K]:
  pack K Polynomial.X=MvPolynomial.X 4:=by simp[pack]
lemma box5(hf:F.natDegree≤b∧ ∀i,HasCap4 (F.coeff i) ((d,t,u,w),a)){r:Fin 5 →₀ ℕ}
  (hr:r∈(pack BaseField F).support):
  r 0+r 1+r 2≤d∧r 2≤u∧r 1+2*r 2≤w∧r 3≤a∧r 4≤b:=by
 rw[F.as_sum_range_C_mul_X_pow,map_sum] at hr
 obtain⟨i,hi,hr⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
 rw[map_mul,map_pow,pack_C,pack_X,MvPolynomial.X_pow_eq_monomial] at hr
 obtain⟨s,hs,l,hl,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
 have he:l=Finsupp.single (4:Fin 5) i:=by
  simpa[MvPolynomial.support_monomial] using hl
 subst l
 have hd:i≤b:=Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.1
 rw[MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
 obtain⟨k,hk,rfl⟩:=Finset.mem_image.mp hs
 have h:=hf.2 i _ hk
 have hh:∀j:Fin 4,(nab7 k+Finsupp.single (4:Fin 5) i) j.castSucc=k j:=by
  intro j
  rw[Finsupp.add_apply,nat5,Finsupp.single_eq_of_ne (show j.castSucc≠(4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
 have hj:(nab7 k+Finsupp.single (4:Fin 5) i) 4=i:=by
  rw[Finsupp.add_apply,naX2,Finsupp.single_eq_same,zero_add]
 let x:=nab7 k+Finsupp.single (4:Fin 5) i
 change x (0:Fin 4).castSucc+x (1:Fin 4).castSucc+x (2:Fin 4).castSucc≤d ∧
  x (2:Fin 4).castSucc≤u∧x (1:Fin 4).castSucc+2*x (2:Fin 4).castSucc≤w ∧
  x (3:Fin 4).castSucc≤a∧x 4≤b
 dsimp only[x]
 simp only[hh,hj]
 exact⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩
lemma pd_last(f:Poly4):pderiv 4 (rename Fin.castSucc f)=0:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  rw[map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc≠(4:Fin 5) from Fin.castSucc_ne_last i)]
  simp
lemma pack_v(F:Poly5):
  pderiv 4 (pack BaseField F)=pack BaseField (Polynomial.derivative F):=by
 induction F using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
   Polynomial.derivative_X_pow,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
   pd_last,pderiv_pow,pderiv_X_self]
  simp[pack_C,pack_X]
lemma zstep(i:ℕ)(q:Poly4):
  pderiv 3 (hasseZ4 i q)=(↑(i+1:ℕ):Poly4)*hasseZ4 (i+1) q:=by
 ext m
 rw[coeff_pderiv,coeff_hasseZ4,←map_natCast (MvPolynomial.C:BaseField →+* Poly4),
  coeff_C_mul,coeff_hasseZ4,add_assoc,←Finsupp.single_add,add_comm 1 i,
  Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,←add_assoc]
 have he:(m 3+1)*(m 3+i+1).choose i =
   (m 3+i+1).choose (i+1)*(i+1):=by
  have h1:=Nat.add_one_mul_choose_eq (m 3+i) i
  have h2:=Nat.choose_mul_succ_eq (m 3+i) i
  rw[show m 3+i+1-i=m 3+1 by omega] at h2
  rw[←h1,mul_comm, ←h2,mul_comm]
 have he':=congrArg (fun n:ℕ=>(n:BaseField)) he
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
 rw[Nat.cast_add,Nat.cast_one]
 linear_combination (q.coeff (m+Finsupp.single 3 (i+1)))*he'
lemma slice_mono(a:Poly4)(n i:ℕ):
  hasseZ5 i (Polynomial.monomial n a)=Polynomial.monomial n (hasseZ4 i a):=by
 apply Polynomial.ext
 intro k
 rw[coeff_hasseZ5,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
 simp only[Finsupp.single_apply];split<;>simp
lemma pack_z(i:ℕ)(H:Poly5):pderiv 3 (pack BaseField (hasseZ5 i H)) =
  (i+1)•pack BaseField (hasseZ5 (i+1) H):=by
 induction H using Polynomial.induction_on' with
 | add f g hf hg=>rw[hasseZ5_add,map_add,map_add,hf,hg,hasseZ5_add,map_add];simp only[nsmul_eq_mul,mul_add]
 | monomial n a=>
  rw[slice_mono,slice_mono,←Polynomial.C_mul_X_pow_eq_monomial,
   ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
   pderiv_pow,pderiv_X_of_ne (by decide:(4:Fin 5)≠3)]
  have h:=pderiv_rename (Fin.castSucc_injective 4) 3 (hasseZ4 i a)
  change pderiv 3 (rename Fin.castSucc (hasseZ4 i a))=_ at h
  rw[h,zstep,map_mul,map_natCast,map_mul,map_pow,pack_C,pack_X,nsmul_eq_mul]
  simp only[smul_eq_mul]
  ring
lemma pack_z_iter(i:ℕ)(H:Poly5):(pderiv 3)^[i] (pack BaseField H) =
  i.factorial•pack BaseField (hasseZ5 i H):=by
 induction i with
 | zero=>
  have h:hasseZ5 0 H=H:=by ext j;rw[coeff_hasseZ5,hasseZ4_zero]
  simp[h]
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,map_nsmul,pack_z,smul_smul,Nat.factorial_succ,mul_comm]
lemma pack_v_iter(j:ℕ)(H:Poly5):(pderiv 4)^[j] (pack BaseField H) =
  j.factorial•pack BaseField (Polynomial.hasseDeriv j H):=by
 have h:(pderiv 4)^[j] (pack BaseField H)=pack BaseField ((Polynomial.derivative)^[j] H):=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw[Function.iterate_succ_apply',ih,pack_v,Function.iterate_succ_apply']
 rw[h,←Polynomial.factorial_smul_hasseDeriv]
 change pack BaseField (j.factorial•Polynomial.hasseDeriv j H)=_
 rw[map_nsmul]
end Atlas71.Physical
end
end
/- AtlasEntry71 -/
/- Physical derivative transport adapted from FullDecay7054 and FullTransport7054. -/
section
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 nai6
 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
 seedToPoly5 polySeedToPoly5 hasseZ5)
variable{P:Source2}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
private def shiftMap(S:Polynomial Geom):Row 3 →+* Row 3:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i))
private theorem shift_partial(S:Polynomial Geom)(i:Fin 3)(P:Row 3):
  shiftJet (MvPolynomial.pderiv i P) S=MvPolynomial.pderiv i (shiftJet P S):=by
 classical
 change shiftMap S (MvPolynomial.pderiv i P)=MvPolynomial.pderiv i (shiftMap S P)
 induction P using MvPolynomial.induction_on with
 | C c=>simp[shiftMap]
 | add P Q hP hQ=>simp[map_add,hP,hQ]
 | mul_X P j ih=>
  rw[MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
   MvPolynomial.pderiv_mul]
  by_cases hj:j=i
  · subst j
    simp[shiftMap,map_add]
  · simp[shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]
private theorem atJet_eq_shift_constant(P:Row 3)(S:(Polynomial Geom)):
  atJet P S=(shiftJet P S).coeff 0:=by
 let f:=MvPolynomial.C (σ:=Fin 3) (R:=(Polynomial Geom))
 let g:Fin 3→Row 3:=fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)
 change (MvPolynomial.eval (jet S)) P =
  (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
 congr 1
 ext<;>simp[f,g]
theorem orderAt_vanishes{P:Row 3}{S:(Polynomial Geom)}{l:ℕ}
  (hl:0<l)(h:OrderAt P S l):atJet P S=0:=by
 rw[atJet_eq_shift_constant]
 by_contra he
 have h0:=h 0 (MvPolynomial.mem_support_iff.mpr he)
 simp at h0
 omega
lemma step_vanish(i:Fin 3){T:Row 3}{S:Polynomial Geom}
  (h:OrderAt T S (m+1)):OrderAt (MvPolynomial.pderiv i T) S m:=by
 intro t ht
 rw[shift_partial,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
 have ht':(shiftJet T S).coeff (t+Finsupp.single i 1)≠0:=
  fun hz=>ht (by simp[hz])
 have hl:=h _ (MvPolynomial.mem_support_iff.mpr ht')
 rw[Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
 omega
lemma row_partial(P:Source2)(i:Fin 3)(z:K):
  specialize (MvPolynomial.pderiv i P) z=MvPolynomial.pderiv i (specialize P z):=by
 unfold specialize
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | mul_X f j ih=>
  rw[MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,MvPolynomial.pderiv_mul]
  by_cases hj:j=i
  · subst j;simp
  · simp[MvPolynomial.pderiv_X_of_ne hj]
lemma zero_at(P:Source2)(z:K)(σ:Polynomial K)
  (h:OrderAt (specialize P z) (liftPoly σ) 1):evalAt2 P z σ=0:=by
 have h0:=orderAt_vanishes (by decide) h
 rwa[atJet_eq] at h0
abbrev entry(P:Source2):Jets5:=pack BaseField (sourceToPoly5 P)
lemma label_z(P:Source2):
  MvPolynomial.pderiv 3 (entry P)=entry (src 0 P):=by
 have h:=pack_z_iter 1 (sourceToPoly5 P)
 rw[←sourceToPoly5_hasseZ,hasse_seed] at h
 simpa[entry] using h
lemma label_v(P:Source2):
  MvPolynomial.pderiv 4 (entry P)=entry (src 1 P):=by
 have h:=pack_v_iter 1 (sourceToPoly5 P)
 rw[←sourceToPoly5_hasseV,hasse_seed] at h
 simpa[entry] using h
def head3(i:Fin 3):Fin 5:=i.castSucc.castSucc
lemma on_seed(i:Fin 3)(u:SeedPoly):
  MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u))=0:=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp[seedToPoly5,pack_C]
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg,add_zero]
 | mul_X f j hf=>
  have he:MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j)))=0:=by
   fin_cases j<;>fin_cases i <;>
    simp[seedToPoly5,pack_X,pack_C,head3,MvPolynomial.pderiv_X]
  rw[map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
  simp
lemma on_coefficient(i:Fin 3)(v:Polynomial SeedPoly):
  MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v))=0:=by
 induction v using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg,add_zero]
 | monomial m r=>
  have hc:polySeedToPoly5 (Polynomial.C r)=seedToPoly5 r:=by simp[polySeedToPoly5]
  have hx:polySeedToPoly5 Polynomial.X =
    Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)):=
   by simp[polySeedToPoly5]
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
   MvPolynomial.pderiv_mul,on_seed,pack_C]
  simp[MvPolynomial.pderiv_pow]
lemma head_entry(j:Fin 3):entry (MvPolynomial.X j)=MvPolynomial.X (head3 j):=by
 fin_cases j<;>simp[entry,head3,sourceToPoly5,pack_C]
lemma head_partial(i:Fin 3)(P:Source2):
  MvPolynomial.pderiv (head3 i) (entry P)=entry (MvPolynomial.pderiv i P):=by
 induction P using MvPolynomial.induction_on with
 | C r=>simpa[entry,sourceToPoly5] using on_coefficient i r
 | add f g hf hg=>
  unfold entry at *
  rw[map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
 | mul_X f j hf=>
  have he:MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
    entry (MvPolynomial.pderiv i (MvPolynomial.X j)):=by
   rw[head_entry]
   by_cases h:j=i
   · subst j;simp[entry]
   have hj:head3 j≠head3 i:=fun eq=>h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
   rw[MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
   simp[entry]
  unfold entry at *
  rw[map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
   map_add,map_mul,map_mul,map_mul,map_mul]
end
end Atlas71.Physical
end
end
/- AtlasPhysicalEntry71 -/
namespace Atlas71.Physical
set_option backward.isDefEq.respectTransparency false
open Koala7054.Contact
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 nai6
 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
 seedToPoly5 polySeedToPoly5 hasseZ5)
variable{P:Source2}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
open Koala73.Slices Koala73.Slices.Orbit
open Koala7000.FloorBeforeFrob (coeff_zCoeff sourceToPoly5_caps)
open Iris71.Geo (slots physicalPoint)
variable{U:Submodule L Source2}{i:ℕ}
theorem entry_independent{f:Fin n→ Source2}
  (hf:LinearIndependent BaseField (fun a (j l:ℕ)=>slice (f a) j l)):
  LinearIndependent BaseField (entry ∘ f):=by
 rw[Fintype.linearIndependent_iff] at hf ⊢
 intro c hc
 have he:=congrArg (pack BaseField).symm hc
 simp only[map_sum,map_smul,Function.comp_apply,entry,AlgEquiv.symm_apply_apply,map_zero] at he
 apply hf
 funext j l
 ext u
 simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,MvPolynomial.coeff_sum,
  MvPolynomial.coeff_smul,slice,coeff_zCoeff,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
 split_ifs with hu
 · have h':=congrArg (fun F:Koala7000.FloorBeforeFrob.Poly5=>
    (F.coeff l).coeff (u+Finsupp.single (3:Fin 4) j)) he
   simpa only[Polynomial.finsetSum_coeff,Polynomial.coeff_smul,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul,Polynomial.coeff_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero] using h'
 · simp
theorem entry_box(hp:P∈layer U h i):
  entry P∈boxSpace slots BaseField 88021 28892 ![3611999,277199]:=by
 have hh:=sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=box5 (d:=88021) (w:=28892) (t:=28892)
  (u:=28892/2) (a:=3611999) (b:=277199) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
abbrev emb:=algebraMap (Polynomial L) BaseField
theorem eval_seed_at(u:SeedPoly)(v:L)(n:ℕ)(a b c:BaseField):
  MvPolynomial.aeval ![a,b,c,emb (Polynomial.C v),(emb (Polynomial.C v))^n]
   (pack BaseField (seedToPoly5 u)) =
   emb (Polynomial.C (MvPolynomial.aeval (R:=L) ![v,v^n] u)):=by
 induction u using MvPolynomial.induction_on with
 | C x=>simp[seedToPoly5,pack_C,emb]
 | add f j hf hj=>simp only[map_add,hf,hj]
 | mul_X f j hf=>
  rw[map_mul,map_mul,map_mul,hf,map_mul,map_mul,map_mul]
  congr 1
  fin_cases j<;>simp[seedToPoly5,pack_C,pack_X]
theorem eval_seed(g:Decoders)(w z:K)(u:SeedPoly):
  aeval (physicalPoint g w z) (pack BaseField (seedToPoly5 u)) =
   emb (Polynomial.C (evalSeedAt (z-w) u)):=by
 have hh:=eval_seed_at u (algebraMap K L (z-w)) p
  (emb (liftPoly (g z))) (emb (liftPoly (g z)).derivative)
  (emb (Polynomial.hasseDeriv 2 (liftPoly (g z))))
 unfold physicalPoint evalSeedAt seedPair
 rw[show Iris71.Geo.p7000=p by rfl]
 exact hh
theorem eval_coefficient(g:Decoders)(w z:K)(u:Polynomial SeedPoly):
  aeval (physicalPoint g w z) (pack BaseField (polySeedToPoly5 u)) =
   emb (u.map (evalSeedAt (z-w))):=by
 induction u using Polynomial.induction_on' with
 | add f j hf hj=>simp only[map_add,hf,hj,Polynomial.map_add]
 | monomial n r=>
  have hc:polySeedToPoly5 (Polynomial.C r)=seedToPoly5 r:=by simp[polySeedToPoly5]
  have hx:polySeedToPoly5 Polynomial.X =
    Polynomial.C (MvPolynomial.C (emb Polynomial.X)):=by simp[polySeedToPoly5,emb]
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
   map_mul,map_pow,eval_seed,pack_C,rename_C,MvPolynomial.aeval_C,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_X,Polynomial.map_C,map_mul,map_pow]
  rfl
theorem eval_entry(g:Decoders)(w z:K)(P:Source2):
  aeval (physicalPoint g w z) (entry P)=emb (evalAt2 P (z-w) (g z)):=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  rw[Koala6971.Order2.evalAt2_C]
  simpa only[entry,sourceToPoly5,MvPolynomial.eval₂Hom_C] using eval_coefficient g w z c
 | add f j hf hj=>simp only[entry,map_add,Koala6971.Order2.evalAt2_add] at *;rw[hf,hj]
 | mul_X f j hf=>
  rw[Koala6971.Order2.evalAt2_mul,map_mul]
  have h:entry (f*MvPolynomial.X j)=entry f*entry (MvPolynomial.X j):=by simp[entry]
  rw[h,map_mul,hf,head_entry,MvPolynomial.aeval_X]
  congr 1
  fin_cases j<;>simp[physicalPoint,head3,evalAt2,hasse2,emb]
end
end Atlas71.Physical
section
set_option maxHeartbeats 1250000
/- AtlasContact71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L Source2}{P:Source2}
variable{g:Decoders}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
def headSize(d:Fin 5 →₀ ℕ):=d 0+d 1+d 2
def tailSize(d:Fin 5 →₀ ℕ):=d 3+d 4
theorem remove_support{x:Fin 5→BaseField}{j:Fin 5}{F:Jets5}
  (hd:d∈(around x F).support)(hp:0<d j)(hc:d j<p7000):
  d-Finsupp.single j 1∈(around x (pderiv j F)).support:=by
 rw[around_partial]
 exact support_remove hd hp fun hh=>(not_le.mpr hc)
  (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff BaseField p7000 _).mp hh))
theorem jet_support(hz:tailSize d=0)(he:headSize d=m)(hm:m<p7000)
  (ho:OrderAt (specialize P (z-w)) (liftPoly (g z)) (m+1))
  (hd:d∈(around (physicalPoint g w z) (entry P)).support):False:=by
 induction m generalizing P d with
 | zero=>
  have h₀:d=0:=by
   unfold headSize at he
   unfold tailSize at hz
   ext j
   have:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases this with rfl|rfl|rfl|rfl|rfl<;>simp only[Finsupp.zero_apply]<;>omega
  rw[h₀,mem_support_iff,around_eval,eval_entry,zero_at P (z-w) (g z) ho,map_zero] at hd
  exact hd rfl
 | succ m ih=>
  have hex:∃j:Fin 3,0<d (head3 j):=by
   unfold headSize at he
   have:0<d 0∨0<d 1∨0<d 2:=by omega
   rcases this with h|h|h
   · exact⟨0,h⟩
   · exact⟨1,h⟩
   · exact⟨2,h⟩
  obtain⟨j,hj⟩:=hex
  have h₀:head3 j=0∨head3 j=1∨head3 j=2:=by
   fin_cases j<;>decide
  have hc:d (head3 j)<p7000:=by
   unfold headSize at he;rcases h₀ with h|h|h<;>rw[h]<;>omega
  have hd':=remove_support hd hj hc
  rw[head_partial] at hd'
  refine ih ?_ ?_ (by omega) ?_ hd'
  · rcases h₀ with h|h|h<;>simpa[tailSize,h] using hz
  · unfold headSize at he
    rcases h₀ with h|h|h<;>rw[h] at hj<;>simp[headSize,h]<;>omega
  · rw[row_partial]
    exact step_vanish _ ho
theorem z_mixed(P:Source2)(a b:ℕ):
  pderiv 3 (entry (mixed a b P))=entry (mixed (a+1) b P):=by
 rw[label_z,Koala7054.Contact.mixed,Koala7054.Contact.mixed,(seed_comm 0 1).iterate_right b _,Function.iterate_succ_apply']
theorem v_mixed(P:Source2)(a b:ℕ):
  pderiv 4 (entry (mixed a b P))=entry (mixed a (b+1) P):=by
 rw[label_v,Koala7054.Contact.mixed,Koala7054.Contact.mixed,Function.iterate_succ_apply']
theorem Supply.tag_support(s:Supply g w t h U)(hi:i<horizon h)(hp:P∈layer U h i)
  (hz:z∈t)(ht:tailSize d=m)
  (hm:(45478+h)*headSize d+3*h*(m+a+b)≤ i)
  (hd:d∈(around (physicalPoint g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*p7000:=hi.trans (small_height s.hi)
 have hh:6≤3*h:=by have:=s.lo;omega
 induction m generalizing a b d with
 | zero=>
  have hm':headSize d<p7000:=by
   have h₀:=Nat.mul_le_mul_right (headSize d) (by omega:6≤45478+h)
   omega
  exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
 | succ m ih=>
  have hc:m+1<p7000:=by
   have h₀:=Nat.mul_le_mul_left (3*h) (by omega:m+1≤ m+1+a+b)
   have h₁:=Nat.mul_le_mul_right (m+1) hh
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=remove_support hd hz₃ (by omega)
    rw[z_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+(a+1)=m+1+a by omega];exact hm
  · have hd':=remove_support hd (by omega:0<d 4) (by omega)
    rw[v_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+a+(b+1)=m+1+a+b by omega];exact hm
def loadWeights(G C:ℕ):Fin 5→ℕ:= ![G,G,G,C,C]
theorem weight_formula(G C:ℕ)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (loadWeights G C) d=G*headSize d+C*tailSize d:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_five,loadWeights,headSize,tailSize]
 ring
theorem Supply.level_order(s:Supply g w t h U)(hi:i<horizon h)(hp:P∈layer U h i)
  (hz:z∈t):
  WOrd (loadWeights (45478+h) (3*h)) (physicalPoint g w z) (entry P) (i+1):=by
 intro d hd
 rw[weight_formula]
 by_contra! hc
 exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical
end
end
/- AtlasFiltration71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ ι K L:Type} [Field K][Field L]
local notation "R" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}
variable(e:(Fin 3 ⊕ ι) ≃ σ)(A:ι→ℕ)(Γ:Set (σ→K))
def sections(w:σ→ℕ)(t:ℕ):Submodule K R where
 carrier:={f | f∈boxSpace e K 88021 28892 A∧ ∀x∈Γ,WOrd w x f t}
 zero_mem':=⟨Submodule.zero_mem _,fun _ _=>WOrd.zero _ _ _⟩
 add_mem' hf hg:=⟨Submodule.add_mem _ hf.1 hg.1,fun x hx=>(hf.2 x hx).add (hg.2 x hx)⟩
 smul_mem' c _ hf:=⟨Submodule.smul_mem _ c hf.1,fun x hx=>(hf.2 x hx).smul c⟩
theorem sections_le(w:σ→ℕ)(t:ℕ):
  sections e A Γ w t≤boxSpace e K 88021 28892 A:=fun _ hf=>hf.1
instance finite_sections [Fintype σ] [Fintype ι] (w:σ→ℕ) (t:ℕ):
  Module.Finite K (sections e A Γ w t):=by
 have:=(box_good e K 88021 28892 A).2
 exact Submodule.finiteDimensional_of_le (sections_le e A Γ w t)
def filtration(T:ℕ)(hw:∀i,0<w i):Net K σ where
 w:=w
 T:=T
 V:=sections e A Γ w
 initial:=⟨box_one e,fun _ _ _ _=>Nat.zero_le _⟩
 nested:=fun _ _ h _ hf=>⟨hf.1,fun x hx=>(hf.2 x hx).lower h⟩
 derive:=fun _ _ hf i=>⟨box_partial e hf.1 i,fun x hx=>(hf.2 x hx).partial i⟩
 bound:=hw
theorem sample_top{x:σ→K}(hx:x∈Γ)(T:ℕ)(hw:∀i,0<w i):
  (filtration e A Γ T hw).top (RingHom.ker ((aeval x:MvPolynomial σ K →ₐ[K] K)))=0:=by
 let N:=filtration e A Γ T hw
 let I:=RingHom.ker ((aeval x:MvPolynomial σ K →ₐ[K] K))
 have hh:I≠ ⊤ := by
  intro h
  have h₁:aeval x (1:R)=0:=(Ideal.eq_top_iff_one I).mp h
  simp at h₁
 obtain⟨f,hf,hn⟩:=N.attain hh
 exact Nat.eq_zero_of_not_pos fun ht=>hn ((hf.2 x hx).vanish ht)
theorem sections_rank[Fintype σ][Fintype ι][Algebra L K](ord:MonomialOrder σ)
  (n:ℕ)(p:Fin n→MvPolynomial σ L)
  (li:LinearIndependent L p)(hb:∀j,p j∈boxSpace e L 88021 28892 A)
  (ho:∀j x,x∈Γ→ ∃y:σ→ L,algebraMap L K ∘ y=x∧WOrd w y (p j) t):
  n≤Module.finrank K (sections e A Γ w t):=by
 let V:=Submodule.span L (Set.range p)
 have hn:n=Module.finrank L V:=by
  simpa[V] using (finrank_span_eq_card li).symm
 rw[hn]
 have:Module.Finite L V:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 apply larger_rank K ord
 have h:V≤((sections e A Γ w t).restrictScalars L).comap
   (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change MvPolynomial.map (algebraMap L K) (p j)∈sections e A Γ w t
  refine⟨(mem_restrictSupport_iff _).mpr
   (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
  intro x hx
  obtain⟨y,rfl,hy⟩:=ho j x hx
  exact hy.map _
 exact fun f hf=>h hf
end Atlas71.Multi
end
end
end
end
