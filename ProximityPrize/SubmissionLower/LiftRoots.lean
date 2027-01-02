import ProximityPrize.SubmissionLower.CropPole
import ProximityPrize.SubmissionLower.LegacyPart183
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 180000
section
set_option backward.isDefEq.respectTransparency false
namespace baw.dZS.dZT
noncomputable section
open baw.dZS.boo MvPolynomial Finset
open dZX.dZY (ftU)
open scoped Classical Pointwise
/-- A term can only pick up contributions from terms above it in both
ordinary degree and derivative degree. -/
def above(d e:Exp):Prop:=
 ftU e≤ftU d∧e 1+e 2≤d 1+d 2
def top{R:Type*} [CommRing R](P:J R)(e:Exp):Prop:=
 ∀d∈P.support,above d e→wt d≤wt e
variable{R:Type*} [CommRing R]{P Q:J R}{d e:Exp}{a b:R}
def lower(d:Exp)(P:J R):Prop:=
 ∀e∈P.support,above d e∧wt e<wt d
def aGe(d:Exp)(a:R)(P:J R):Prop:=
 ∃Q:J R,P=monomial d a+Q∧lower d Q
lemma fQh(hp:lower d P)(hq:lower d Q):lower d (P+Q):=by
 intro e he
 rcases mem_union.mp (support_add he) with h | h
 · exact hp _ h
 · exact hq _ h
lemma fQl(hp:lower d P)(hq:lower e Q):lower (d+e) (P*Q):=by
 intro x hx
 obtain⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hx)
 have hm:=hp _ hu
 have hn:=hq _ hv
 simp only[above,ftU,wt,Finsupp.add_apply] at hm hn ⊢
 omega
lemma fQk(hp:lower d P)(e:Exp)(b:R):
  lower (d+e) (P*monomial e b):=by
 intro x hx
 obtain⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hx)
 have he:v=e:=mem_singleton.mp (support_monomial_subset hv)
 subst v
 have hm:=hp _ hu
 simp only[above,ftU,wt,Finsupp.add_apply] at hm ⊢
 omega
lemma fQf(hp:aGe d a P)(hq:aGe e b Q):aGe (d+e) (a*b) (P*Q):=by
 obtain⟨p,rfl,hp⟩:=hp
 obtain⟨q,rfl,hq⟩:=hq
 refine⟨p*monomial e b+q*monomial d a+p*q,?_,?_⟩
 · rw[←monomial_mul_monomial]
   ring
 · apply fQh _ (fQl hp hq)
   apply fQh (fQk hp e b)
   rw[add_comm d]
   exact fQk hq _ _
lemma fQg(h:aGe d a P)(n:ℕ):aGe (n•d) (a^n) (P^n):=by
 induction n with
 | zero=>
  rw[zero_smul,pow_zero,pow_zero]
  exact⟨0,by rw[add_zero];rfl,by simp[lower]⟩
 | succ n ih=>
  rw[succ_nsmul,pow_succ,pow_succ]
  exact fQf ih h
lemma fQi(d:Exp)(b:R)(h:0<wt d):lower d (C b):=by
 intro x hx
 have he:x=0:=mem_singleton.mp (support_monomial_subset hx)
 subst x
 simp[above,ftU,wt] at h ⊢
 exact h
lemma fQj(d:Exp)(j:Fin 3)(b:R)
  (h:above d (Finsupp.single j 1))(h':wt (Finsupp.single j 1)<wt d):
  lower d (C b*MvPolynomial.X j):=by
 intro x hx
 rw[MvPolynomial.X,C_mul_monomial] at hx
 have he:x=Finsupp.single j 1:=mem_singleton.mp (support_monomial_subset hx)
 exact he.symm ▸ show above d (Finsupp.single j 1)∧wt (Finsupp.single j 1)<wt d from ⟨h,h'⟩
lemma fQn(H A B G D E:R)(i:Fin 3):
  aGe (Finsupp.single i 1) H (transform H A B G D E i):=by
 have hX (j:Fin 3):C H*MvPolynomial.X j=monomial (Finsupp.single j 1) H:=by
  rw[MvPolynomial.X,C_mul_monomial,mul_one]
 fin_cases i
 · change aGe (Finsupp.single 0 1) H (transform H A B G D E 0)
   refine⟨C G,?_,fQi _ _ (by norm_num[wt,Finsupp.single_apply])⟩
   change C H*MvPolynomial.X 0+C G=_
   rw[hX]
 · change aGe (Finsupp.single 1 1) H (transform H A B G D E 1)
   refine⟨C A*MvPolynomial.X 0+C D,?_,
    fQh (fQj _ _ _ (by norm_num[above,ftU,Finsupp.single_apply]) (by norm_num[wt,Finsupp.single_apply])) (fQi _ _ (by norm_num[wt,Finsupp.single_apply]))⟩
   change C H*MvPolynomial.X 1+C A*MvPolynomial.X 0+C D=_
   rw[hX,add_assoc]
 · change aGe (Finsupp.single 2 1) H (transform H A B G D E 2)
   refine⟨C A*MvPolynomial.X 1+C B*MvPolynomial.X 0+C E,?_,
    fQh (fQh (fQj _ _ _ (by norm_num[above,ftU,Finsupp.single_apply]) (by norm_num[wt,Finsupp.single_apply]))
     (fQj _ _ _ (by norm_num[above,ftU,Finsupp.single_apply]) (by norm_num[wt,Finsupp.single_apply]))) (fQi _ _ (by norm_num[wt,Finsupp.single_apply]))⟩
   change C H*MvPolynomial.X 2+C A*MvPolynomial.X 1+C B*MvPolynomial.X 0+C E=_
   simp only[hX,add_assoc]
lemma fQm(H A B G D E:R)(d:Exp)(a:R):
  aGe d (H^ftU d*a) (fwd H A B G D E (monomial d a)):=by
 have hc:aGe (0:Exp) a (C a):=⟨0,by rw[add_zero];rfl,by simp[lower]⟩
 have hp:=fQf (fQf (fQf hc (fQg (fQn H A B G D E 0) (d 0)))
  (fQg (fQn H A B G D E 1) (d 1))) (fQg (fQn H A B G D E 2) (d 2))
 have hd:0+d 0•(Finsupp.single (0:Fin 3) (1:ℕ)) +
   d 1•Finsupp.single 1 1+d 2•Finsupp.single 2 1=d:=by
  ext j
  fin_cases j<;>simp[Finsupp.single_apply]
 rw[hd,show a*H^d 0*H^d 1*H^d 2=H^ftU d*a by simp only[ftU,pow_add];ring] at hp
 rw[ftG]
 simp only[fwd,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
 exact hp
lemma fQe(H A B G D E:R)(P:J R)(e:Exp)(he:e∈P.support)(ht:top P e):
  (fwd H A B G D E P).coeff e=H^ftU e*P.coeff e:=by
 have hterm (d:Exp) (hd:d∈P.support):
   (fwd H A B G D E (monomial d (P.coeff d))).coeff e =
    if d=e then H^ftU d*P.coeff d else 0:=by
  obtain⟨Q,hQ,hq⟩:=fQm H A B G D E d (P.coeff d)
  have hn:e∉Q.support:=by
   intro h
   obtain⟨ha,hb⟩:=hq _ h
   exact(ht _ hd ha).not_gt hb
  rw[hQ,MvPolynomial.coeff_add,notMem_support_iff.mp hn,add_zero,coeff_monomial]
 conv_lhs=>rw[P.as_sum,map_sum,coeff_sum]
 rw[Finset.sum_congr rfl hterm]
 simp[he]
end
end baw.dZS.dZT
end
section
set_option backward.isDefEq.respectTransparency false
namespace baw.dZS.dZT
noncomputable section
open a6C (L)
open dZW (ftJ SeedField dZ0 dZR)
open dZX.dZY (dZ1 fuu hasse2 ftU)
open dRo.dRr dRo.dRq baw.dZS.boo
open scoped Classical
def fQc(n c:ℕ)(U:Submodule L dZ1):Prop:=
 ∀F∈U, ∀e∈F.support,top F e→c*(n-ftU e)≤(F.coeff e).natDegree
theorem one_top{h:ℕ}{Dpole:dZ0 h}(Crt:dZR Dpole)
  (i:Fin 2)(n g:ℕ){F:dZ1}
  (hp:F∈ful Crt i n g)(e:Exp)
  (he:e∈F.support)(ht:top F e):
  fuy (Dpole.block i)^(n-ftU e)∣embed (F.coeff e):=by
 have h:=(fuz Crt i n g hp) 0 (Nat.zero_le _)
 rw[dRp.adI.fux] at h
 let G:=fuC i Crt
 let H:=fuy (Dpole.block i)
 change (MvPolynomial.C (H^n):fuu) ∣
  (fuv (Dpole.block i) G).toRingHom F at h
 rw[fuw,RingHom.comp_apply] at h
 have hh:H≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hinj:Function.Injective embed:=
  Polynomial.map_injective _ (IsFractionRing.injective ftJ SeedField)
 have he':e∈(MvPolynomial.map embed F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_map]
  exact(map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
 have ht':top (MvPolynomial.map embed F) e:=by
  intro d hd ha
  apply ht _ _ ha
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hd
  exact MvPolynomial.mem_support_iff.mpr ((map_ne_zero_iff embed hinj).mp hd)
 obtain⟨Q,hQ⟩:=h
 have hc:=congrArg (fun T:fuu=>T.coeff e) hQ
 change (fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G)
   (MvPolynomial.map embed F)).coeff e=(MvPolynomial.C (H^n)*Q).coeff e at hc
 rw[fQe _ _ _ _ _ _ _ e he' ht',MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul] at hc
 by_cases hn:ftU e≤n
 · refine⟨Q.coeff e,mul_left_cancel₀ (pow_ne_zero (ftU e) hh) ?_⟩
   change H^ftU e*embed (F.coeff e)=H^ftU e*(H^(n-ftU e)*Q.coeff e)
   rw[hc,←mul_assoc,←pow_add,Nat.add_sub_of_le hn]
 · rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
   exact one_dvd _
theorem fQb{h:ℕ}{Dpole:dZ0 h}(Crt:dZR Dpole)
  (D w g f A B k W:ℕ):
  fQc (D+w) (2*h) (fud Crt D w g f A B k W):=by
 intro F hF e he ht
 let H:=fun i:Fin 2=>fuy (Dpole.block i)
 have hm (i:Fin 2):H i≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hdeg (i:Fin 2):(H i).natDegree=h:=by
  unfold H fuy
  rw[Polynomial.natDegree_map,Dpole.degree]
 have hc:IsCoprime (H 0) (H 1):=
  Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
 have hd:H 0^(D+w-ftU e)*H 1^(D+w-ftU e)∣embed (F.coeff e):=
  (hc.pow (m:=D+w-ftU e) (n:=D+w-ftU e)).mul_dvd
   (one_top Crt 0 (D+w) g hF.1.2 e he ht)
   (one_top Crt 1 (D+w) f hF.2 e he ht)
 have hinj:Function.Injective embed:=
  Polynomial.map_injective _ (IsFractionRing.injective ftJ SeedField)
 have hnz:embed (F.coeff e)≠0:=
  (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
 have hbound:=Polynomial.natDegree_le_of_dvd hd hnz
 rw[Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
 have hle:(embed (F.coeff e)).natDegree≤(F.coeff e).natDegree:=
  Polynomial.natDegree_map_le
 linarith only[hbound,hle]
end
end baw.dZS.dZT
set_option backward.isDefEq.respectTransparency false
namespace baw.dZS.dZT
noncomputable section
open a6C (L)
open dZX.dZY (dZ1 ftM ftN ftO ftU ft0)
open dRo.dRr dRo.dRq
open scoped Classical
private def factors(A B:ℕ):ℤ:=((A:ℤ)+1)*(B+1)
private def cost(A B w t k W q:ℕ):ℤ:=
 factors A B*((w:ℤ)-t+1)*((W:ℤ)+w-q*(k:ℤ))
/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem fuM(D A B w P t k W q c:ℕ)
  (hq:q≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k≤W+w)
  (U:Submodule L dZ1)[Module.Finite L U]
  (hU:U≤fub D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:fQc (D+w) c U):
  ∃V:Submodule L dZ1,V≤U ∧
  (Module.finrank L U:ℤ)≤Module.finrank L V+cost A B w t k W q ∧
  ∀F∈V, ∀e∈F.support,top F e→e 1+e 2=t→ftU e≠q:=by
 let shift:=c*(D+w-q)
 let card:=W+w-q*k
 let J:=Fin (A+1)×Fin (B+1)×Fin (w-t+1)×Fin card
 let exp (r:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
 let seed (i j:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![i,j]
 let Φ:U →ₗ[L] (J→ L):=
  { toFun:=fun F x=>ftM F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
    map_add':=fun F G=>by
     funext x
     exact ftN _ _ _ _ _
    map_smul':=fun c F=>by
     funext x
     exact ftO _ _ _ _ _ }
 let embed:LinearMap.ker Φ →ₗ[L] dZ1:=U.subtype.comp (LinearMap.ker Φ).subtype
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
   have hne:ftM F e a s≠0:=MvPolynomial.mem_support_iff.mp hs
   have hel:fuD D w w (w/2) A B (k+c) (W+c*(D+w)) e a s:=by
    by_contra hn
    exact hne (hU hF e a s hn)
   obtain⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩:=hel
   rw[hq'] at hdeg
   unfold ft0 at hdeg
   rw[Nat.mul_add] at hdeg
   have hf:shift+q*c=c*(D+w):=by
    unfold shift
    rw[mul_comm q c,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
   let j:J:=(⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card;omega⟩)
   have h0':=congrFun (LinearMap.mem_ker.mp x.2) j
   change ftM F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1))=0 at h0'
   have heq:exp (e 2)=e:=by
    unfold ftU at hq'
    ext i
    fin_cases i<;>simp[exp]<;>omega
   have heq':seed (s 0) (s 1)=s:=by
    ext i
    fin_cases i<;>simp[seed]
   rw[heq,heq',Nat.add_sub_of_le ha] at h0'
   exact hne h0'
private theorem fuN(D A B w P t k W d m c:ℕ)
  (hd:d+m≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k≤W+w)
  (U:Submodule L dZ1)[Module.Finite L U]
  (hU:U≤fub D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:fQc (D+w) c U):
  ∃V:Submodule L dZ1,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   factors A B*((w:ℤ)-t+1)*m*(2*((W:ℤ)+w)-k*(2*(d:ℤ)+m+1)) ∧
  ∀F∈V, ∀e∈F.support,top F e→e 1+e 2=t→ftU e≤d+m→ftU e≤d:=by
 induction m with
 | zero=>exact⟨U,le_rfl,by simp,fun _ _ _ _ _ _ h=>h⟩
 | succ m ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  obtain⟨V',hV',hstep',hkeep'⟩:=fuM D A B w P t k W (d+m+1) c
   (by omega) ht hP hW V (hV.trans hU) (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · unfold cost at hstep'
    push_cast at hstep' ⊢
    linarith only[hstep,hstep']
  · intro F hF e he hm htop hdeg
    have hne:=hkeep' F hF e he hm htop
    exact hkeep F (hV' hF) e he hm htop (by omega)
theorem fuj(D A B w P k W n c:ℕ)
  (hd:2*P≤D)(hw:P≤w)(hn:n≤P)(hW:D*k≤W+w)
  (U:Submodule L dZ1)[Module.Finite L U]
  (hU:U≤fub D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:fQc (D+w) c U):
  ∃V:Submodule L dZ1,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   ((A:ℤ)+1)*(B+1)*fee P (fuc D w k W 0) (2*k) n ∧
  ∀F∈V, ∀e∈F.support,top F e→keep D w P n e:=by
 induction n with
 | zero=>exact⟨U,le_rfl,by simp[fee],fun _ _ _ _ _ _ _ _=>by omega⟩
 | succ n ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  let t:=w-P+n+1
  let d:=D-2*(n+1)
  obtain⟨V',hV',hstep',hkeep'⟩:=fuN D A B w P t k W d (2*(n+1)) c
   (by unfold d;omega) (by unfold t;omega) (by unfold t;omega) hW V (hV.trans hU)
   (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · have ht:(t:ℤ)=w-(P:ℤ)+n+1:=by unfold t;omega
    have hdeg:(d:ℤ)=D-2*(n+(1:ℤ)):=by unfold d;omega
    rw[ht,hdeg] at hstep'
    unfold factors at hstep'
    rw[fee]
    unfold fuc at hstep ⊢
    simp only[Nat.cast_zero,sub_zero] at hstep ⊢
    push_cast at hstep'
    linarith only[hstep,hstep']
  · intro F hF e he hm j hj hjn ht
    by_cases h:j≤n
    · exact hkeep F (hV' hF) e he hm j hj h ht
    have hj':j=n+1:=by omega
    subst j
    have hdeg:ftU e≤D:=by
     have hlead:=Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
     obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
     have hel:fuD D w w (w/2) A B (k+c) (W+c*(D+w)) e (F.coeff e).natDegree s:=by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
     exact hel.1.1
    exact hkeep' F hF e he hm ht (by unfold d;omega)
open baw.dZS.boo (wt)
theorem fQd{D w P:ℕ}(hw:P≤w)(F:dZ1)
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
 unfold ftU at ha
 unfold u at hv'
 omega
end
end baw.dZS.dZT
-- Two-pole accounting adapted from SkyMass with physical contact imposed last.
set_option backward.isDefEq.respectTransparency false
namespace baw.dZS.dZT
noncomputable section
open K1 (I)
open a6C (L)
open dZW (dZ0 dZR)
open dZX.dZY (dZ1 ft7 ftM)
open dRo.dRr dRo.dRq
open baw.avW (balance avw)
open scoped Classical
theorem aHV(S D w P k W c A B:ℕ)(word:I→ L)
  (hw:2*P≤w)(hd:w+2*P≤D)
  (hs:2*S+8*P≤w+2*D)(hW:D*k≤W+w)
  (U:Submodule L dZ1)[Module.Finite L U]
  (hU:U≤fub D w w (w/2) A B (k+c) (W+c*(D+w)))
  (hmin:fQc (D+w) c U):
  36*(Module.finrank L U:ℤ)+((A:ℤ)+1)*(B+1)*fui S D w P k W 0 ≤
   36*((Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*ftx S D w w (w/2)) +
     (Module.finrank L (U⊓ft7 word S:Submodule L dZ1):ℤ)):=by
 obtain⟨V,hV,ad3,hkeep⟩:=fuj D A B w P k W P c (by omega) (by omega)
  le_rfl hW U hU hmin
 have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
  (Submodule.inclusion_injective hV)
 have:Module.Finite L (cover S D w P P):=ftr _ _ _ _ _
 have hrect:=(hV.trans hU).trans (fut D w w (w/2) A B (k+c) (W+c*(D+w)))
 have hcontact:=ftT (S:=S) hrect word (cover S D w P P) (by
  intro F hF e a s hne
  have he:e∈F.support:=by
   by_contra hn
   exact hne (by simp[ftM,MvPolynomial.notMem_support_iff.mp hn])
  have ht:ftm D w w (w/2) e:=by
   by_contra hn
   exact hne (hrect hF e a s (fun h=>hn h.1))
  have hu:∀d∈F.support,d 1+d 2≤w:=by
   intro d hd'
   have hn:=Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd')
   obtain⟨s',hs'⟩:=MvPolynomial.support_nonempty.mpr hn
   have hu:ftm D w w (w/2) d:=by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hs'
     (hrect hF d _ s' (fun h=>hnot h.1))
   unfold ftm at hu
   omega
  exact ftt S D w P P e (by rwa[Nat.sub_add_cancel (by omega)])
   (fQd (by omega) F hu (hkeep F hF) e he))
 have hmon:Module.finrank L (V⊓ft7 word S:Submodule L dZ1) ≤
   Module.finrank L (U⊓ft7 word S:Submodule L dZ1):=
  Submodule.finrank_mono (inf_le_inf_right _ hV)
 have hcod:(Module.finrank L V:ℤ) ≤
   (Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
    (Module.finrank L (U⊓ft7 word S:Submodule L dZ1):ℤ):=by
  exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
 have hrank:=ftq S D w P P hw hd hs le_rfl
 rw[Nat.sub_add_cancel (show P≤w by omega)] at hrank
 have hloc:=mul_le_mul_of_nonneg_left hrank
  (show 0≤(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)) by positivity)
 have hsum:=congrArg (fun x:ℤ=>(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1))*x)
  (ftu P (ftv S D w P) 4)
 have hsum':=congrArg (fun x:ℤ=>((A+1:ℤ)*(B+1))*x)
  (ftu P (fuc D w k W 0) (2*k))
 unfold fui
 linarith only[ad3,hcod,hloc,hsum,hsum']
theorem fuf
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:dZ0 h)(Crt:dZR Dpole)
  (word:I→ L)(S T k D w g f A B P:ℕ)
  (hw:2*P≤w)(hd:w+2*P≤D)(hs:2*S+8*P≤w+2*D)
  (hW:D*(k-2*h)≤S*T+w)(hk:2*h≤k):
  36*balance h S T k D w w (w/2) g f A B +
   ((A:ℤ)+1)*(B+1)*fui S D w P (k-2*h) (S*T) 0 ≤
   36*(Module.finrank L ↥(fub D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
     avw Crt word S D w g f):ℤ):=by
 let t:=w
 let u:=w/2
 let Amb:=fub D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=fus D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L dZ1:=Amb
 have hU1_le:U1≤ftK D w t u A B:=
  fut D w t u A B k (S*T+2*h*(D+w))
 have hcodim2:=fum hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L dZ1:=U1⊓ful Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤ftK D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=fum hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L dZ1:=U2⊓ful Crt 1 (D+w) f
 have hsub (A g:ℕ):(((A+1)*(D+w)*fup D w t u-((A+1)*fuh D w t u (D+w) g-fug D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*fup D w t u -
     ((A+1:ℤ)*fuh D w t u (D+w) g-fug D w t u (D+w) g)):=by
  set P0:=(A+1)*fuh D w t u (D+w) g
  set G0:=fug D w t u (D+w) g
  set M0:=(A+1)*(D+w)*fup D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=fuk L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=fuo L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*fuh D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*fup D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*fup D w t u -
    ((A+1)*fuh D w t u (D+w) g-fug D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*fup D w t u -
    ((B+1)*fuh D w t u (D+w) f-fug D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*fup D w t u -
    ((A+1)*fuh D w t u (D+w) g-fug D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*fup D w t u -
    ((A+1:ℤ)*fuh D w t u (D+w) g-fug D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*fup D w t u -
    ((B+1)*fuh D w t u (D+w) f-fug D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*fup D w t u -
    ((B+1:ℤ)*fuh D w t u (D+w) f-fug D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*fup D w t u -
    (k:ℤ)*fuq D w t u+fur D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 have hU3:U3≤Amb:=inf_le_left.trans inf_le_left
 have:Module.Finite L U3:=Module.Finite.of_injective (Submodule.inclusion hU3)
  (Submodule.inclusion_injective hU3)
 have heAmb:U3≤fub D w w (w/2) A B ((k-2*h)+2*h) (S*T+2*h*(D+w)):=by
  rw[Nat.sub_add_cancel hk]
  exact hU3
 have hcod:=aHV S D w P (k-2*h) (S*T) (2*h) A B word hw hd hs hW U3 heAmb
  (fQb Crt D w g f A B k (S*T+2*h*(D+w)))
 have heq:
   (fub D w w (w/2) A B k (S*T+2*h*(D+w))⊓avw Crt word S D w g f) =
    U3⊓ft7 word S:=by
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
end baw.dZS.dZT
end
section
set_option backward.isDefEq.respectTransparency false
namespace baw.dZS
noncomputable section
open K1 (I)
open a6C (L)
open dZW (dZ0 dZR)
open baw.avW (denominator axa allowed d20 budget)
def aaK(h:ℕ):ℤ:=
 6758129780906306221077120000000-2970463929157435677120000000*h
def mass(h:ℕ):ℤ:=baw.avW.mass h+aaK h
theorem aNY(h:ℕ)(hi:h≤5433):
  (((3611999:ℕ):ℤ)+1)*(((277199:ℕ):ℤ)+1) *
   fui 64489 88021 28892 4700 (131071+h-2*h) (64489*178363) 0=36*aaK h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold aaK fui ftv fuc
 rw[hc]
 push_cast [Nat.cast_sub (show 2*h≤131071+h by omega)]
 ring
theorem fuF{h:ℕ}(lo:980≤h)(hi:h≤5433)
  {Dpole:dZ0 h}(Crt:dZR Dpole)(word:I→ L):
  mass h≤(Module.finrank L (axa (allowed Crt word) h 0):ℤ):=by
 have hlo:0<h:=by omega
 have hhi:h<K1.p:=by change h<2130706433;omega
 have hbound:=dZT.fuf hlo hhi Dpole Crt word
  64489 178363 (131071+h) 88021 28892 0 0 3611999 277199 4700
  (by decide) (by decide) (by decide) (by omega) (by omega)
 have hgain:=aNY h hi
 rw[hgain] at hbound
 unfold mass axa allowed d20
 rw[Nat.sub_zero]
 linarith only[hbound,budget h]
theorem fuH{h N:ℕ}(lo:980≤h)(hn:mass h≤N):
  (12238600:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass baw.avW.mass aaK at hn
 unfold denominator
 omega
theorem fuG{h N:ℕ}(lo:1515≤h)(hn:mass h≤N):
  (14194000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass baw.avW.mass aaK at hn
 unfold denominator
 omega
end
end baw.dZS
end
section
namespace baw.avW
set_option backward.isDefEq.respectTransparency false
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm
 kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG
 kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI
 kdJ kdL kdK ftU ft0 ftM ftL
 ft7 kc7 kc6 kgc kco
 kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq
 fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k lEA)
open dRo.dTh (dVZ bdH)
open dRo.kbB (kgi mD6 mD5
 mD4 mD3 mDV)
variable{P:dZ1}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
variable{D w S A B τ v W k r i j l t:ℕ}
open dRo.mDE (mDF mDH)
open dRo.mCk (mDD)
open dRo.kbB (kbK mDL mD8 mDN mDQ)
abbrev Index:=Fin 3 →₀ ℕ
abbrev Tag:=Fin 2 →₀ ℕ
abbrev Slice:=MvPolynomial (Fin 4) L
abbrev Amb(D w A B k W:ℕ):=fub D w w (w/2) A B k W
def slice(P:dZ1)(i j:ℕ):=mDD i ((kgi P).coeff j)
def part(x:Index)(a:ℕ):Fin 4 →₀ ℕ:=
 Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2) +
  Finsupp.single 3 a
lemma read(P:dZ1)(x:Index)(a:ℕ)(u:Tag):
  (mDH P (u 0) (u 1)).coeff (part x a)=ftM P x a u:=by
 rw[mDN]
 have he_eq:kdT (part x a 0) (part x a 1) (part x a 2)=x:=by
  ext k;fin_cases k<;>simp[part,kdT]
 have hm3:part x a 3=a:=by simp[part]
 have hu_eq:Finsupp.single (0:Fin 2) (u 0)+Finsupp.single 1 (u 1)=u:=by
  ext k;fin_cases k<;>simp
 rw[he_eq,hm3,hu_eq]
lemma kcX(h:W≤v):Amb D w A B k W≤Amb D w A B k v:=by
 intro P hP x a u hn
 exact hP x a u (fun hx=>hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)
lemma kc2(hk:2≤k)(h:P∈Amb D w A B k 0):P=0:=by
 ext x a u
 apply h
 intro hc
 have hu:=Nat.mul_le_mul_left (ftU x) hk
 have hv:=hc.2.2
 unfold ftU ft0 at *
 omega
lemma usD{x:Index}{u:Tag}(h:P∈Amb D w A B k (W+1))
  (ha:ftM P x a u≠0)(hb:¬fuD D w w (w/2) A B k W x a u):
  u 0≤A∧u 1≤B∧a+ftU x*k=W+ft0 x:=by
 have hh:fuD D w w (w/2) A B k (W+1) x a u:=by
  by_contra hn
  exact ha (h _ _ _ hn)
 have hn:¬ a+ftU x*k<W+ft0 x:=fun he=>hb ⟨hh.1,hh.2.1,he⟩
 have hd:=hh.2.2
 exact⟨hh.2.1.1,hh.2.1.2,by omega⟩
def fSA(b:Polynomial L)(r:ℕ):Slice:=
 ∑l∈range (r+1),MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)
lemma usp(b:Polynomial L)(hr:b.natDegree≤r):
  mDF (fSA b r)=MvPolynomial.C (algebraMap (Polynomial L) dVZ b):=by
 have hh:=Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
 unfold fSA
 rw[map_sum]
 conv=>rhs;rw[hh,map_sum,map_sum]
 refine sum_congr rfl fun l _=> ?_
 rw[dRo.kbB.mDR,Polynomial.C_mul_X_pow_eq_monomial]
 simp[MvPolynomial.monomial_zero']
lemma rG9(x:Index)(a:ℕ)(hl:l≤r):
  part x (a+r)=part x (a+(r-l))+Finsupp.single 3 l:=by
 unfold part
 conv=>rhs;rw[add_assoc, ←Finsupp.single_add,show a+(r-l)+l=a+r by omega]
lemma m5z(x:Index)(a:ℕ)(u:Tag)(b:Polynomial L)(r:ℕ)
  (hn:∀t:ℕ,a<t→ftM P x t u=0):
  (mDH P (u 0) (u 1)*fSA b r).coeff (part x (a+r)) =
   b.coeff r*ftM P x a u:=by
 rw[fSA,mul_sum,MvPolynomial.coeff_sum]
 rw[sum_eq_single_of_mem r (by simp)]
 · rw[rG9 x a (le_refl r),MvPolynomial.coeff_mul_monomial,read,
     Nat.sub_self,Nat.add_zero,mul_comm]
 · intro l hl hd
   replace hl:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[rG9 x a hl,MvPolynomial.coeff_mul_monomial,read,hn _ (by omega),zero_mul]
lemma usz(T:Finset ι)(c:ι→ L)(f:ι→dZ1)(x:Index)(a:ℕ)(u:Tag):
  ftM (∑i∈T,c i•f i) x a u= ∑i∈T,c i*ftM (f i) x a u:=by
 induction T using Finset.induction_on with
 | empty=>simp[dZX.dZY.mjk]
 | insert i s h ih=>
  rw[sum_insert h,sum_insert h,dZX.dZY.ftN,
   dZX.dZY.ftO,ih]
variable[Fintype ι]{f:ι→dZ1}
lemma relation(hf:∀i,f i∈Amb D w A B k (W+1))(b:ι→ Polynomial L)
  (hb:∀i,(b i).natDegree≤r)
  (hz:∀j l:ℕ, ∑i,algebraMap (Polynomial L) dVZ (b i)•slice (f i) j l=0):
  (∑i,(b i).coeff r•f i)∈Amb D w A B k W:=by
 intro x a u hn
 rw[usz]
 by_cases hc:∀i,ftM (f i) x a u=0
 · simp[hc]
 push Not at hc
 obtain⟨i,hi⟩:=hc
 obtain⟨_ha,_hj,he⟩:=usD (hf i) hi hn
 have hu:∀i t,a<t→ftM (f i) x t u=0:=by
  intro i t h
  apply hf i
  intro hq
  have hv:=hq.2.2
  omega
 have hz': ∑i,mDH (f i) (u 0) (u 1)*fSA (b i) r=0:=by
  apply mDQ
  rw[map_sum,map_zero mDF, ←hz (u 0) (u 1)]
  refine sum_congr rfl fun i _=> ?_
  rw[map_mul,usp _ (hb i),slice,mD8,
    MvPolynomial.smul_eq_C_mul,mul_comm]
 have hn':=congrArg (fun q:Slice=>q.coeff (part x (a+r))) hz'
 rw[MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero] at hn'
 refine Eq.trans ?_ hn'
 exact sum_congr rfl fun i _=>(m5z x a u (b i) r (hu i)).symm
lemma kdq(hf:∀i,f i∈Amb D w A B k (W+1))
  (ht:∀c:ι→ L,(∑i,c i•f i)∈Amb D w A B k W→ ∀i,c i=0):
  LinearIndependent dVZ (fun i (j l:ℕ)=>slice (f i) j l):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc k
 by_contra hk
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial L)) c
 simp only[IsLocalization.IsInteger,RingHom.mem_rangeS,Algebra.smul_def] at hd
 choose b hb using hd
 have hd0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) dVZ)).mpr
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
 have hz:∀j l:ℕ, ∑i,algebraMap (Polynomial L) dVZ (b i)•slice (f i) j l=0:=by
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
end baw.avW
noncomputable section
namespace baw.avW
set_option backward.isDefEq.respectTransparency false
open dRo.dRq
open dZX.dZY (dZ1)
open dRo.kbB (kbK kgi)
open dRo.dTh (dVZ)
open K1 (I K p)
open a6C (L)
open dZW (dZ0 dZR)
open Module Finset
variable{h i j:ℕ}{U:Submodule L dZ1}
section
instance kdh (U:Submodule L dZ1) (h i:ℕ):Module.Finite L (axa U h i):=by
 unfold axa
 have hf:Module.Finite L (fub 88021 28892 28892 (28892/2) 3611999
  277199 (131071+h) (d20 h-i)):=(fus 88021 28892 28892 (28892/2) 3611999
  277199 (131071+h) (d20 h-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=dZ1)
  (S₂:=fub 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (d20 h-i)) inf_le_left
theorem kd6(hij:i≤j):axa U h j≤axa U h i:=by
 exact inf_le_inf_right _ (kcX (Nat.sub_le_sub_left hij _))
theorem acv(U:Submodule L dZ1)(h:ℕ):axa U h (d20 h)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact kc2 (by omega) ht
def drop(U:Submodule L dZ1)(h i:ℕ):=
 finrank L (axa U h i)-finrank L (axa U h (i+1))
theorem dNL(U:Submodule L dZ1)(h n:ℕ):
  (∑i∈range n,drop U h i)+finrank L (axa U h n)=finrank L (axa U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (kd6 (Nat.le_succ _))
theorem kdt(U:Submodule L dZ1)(h:ℕ):
  ∑i∈range (d20 h),drop U h i=finrank L (axa U h 0):=by
 have hx:=dNL U h (d20 h)
 rw[acv,finrank_bot,add_zero] at hx
 exact hx
theorem kgr{E M:Type} [Field E][AddCommGroup M][Module E M]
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
theorem kch(hi:i<d20 h):
  ∃f:Fin (drop U h i)→dZ1,(∀a,f a∈axa U h i) ∧
   LinearIndependent dVZ (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=d20 h-(i+1)
 let T:=Amb 88021 28892 3611999 277199 (131071+h)
 have le:axa U h i≤T (W+1):=by
  rw[show W+1=d20 h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=kgr (E:=L) (M:=dZ1) (axa U h i) (T W)
 have li:=kdq (fun a=>le (hf a)) ht
 have eq:axa U h i⊓T W=axa U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (kd6 (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
end
section
open dZX.dZY (ftU ft0 ftM)
open dRo.dRr (fup)
open scoped Classical
theorem aBO{D w A B k W n:ℕ}{f:Fin n→dZ1}
  (hf:∀a,f a∈Amb D w A B k (W+1))
  (ht:∀c:Fin n→ L,(∑i,c i•f i)∈Amb D w A B k W→ ∀i,c i=0):
  n≤fup D w w (w/2)*((A+1)*(B+1)):=by
 let E:=khd D w w (w/2)
 let G:Fin n→(↥E×Fin (A+1)×Fin (B+1))→ L:=fun a x=>
  ftM (f a) x.1.val (W+ft0 x.1.val-ftU x.1.val*k)
   (Finsupp.single 0 x.2.1.val+Finsupp.single 1 x.2.2.val)
 have li:LinearIndependent L G:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  apply ht
  intro x j u hn
  rw[usz]
  by_cases hall:∀a,ftM (f a) x j u=0
  · simp[hall]
  push Not at hall
  obtain⟨a,ha⟩:=hall
  obtain⟨h₀,h₁,hj⟩:=usD (hf a) ha hn
  have he:fuD D w w (w/2) A B k (W+1) x j u:=
   by by_contra h;exact ha (hf a _ _ _ h)
  have hx:x∈E:=kes.mpr he.1
  have hu:Finsupp.single (0:Fin 2) (u 0)+Finsupp.single 1 (u 1)=u:=by
   ext i;fin_cases i<;>simp
  have hi:=congrFun hc (⟨x,hx⟩,⟨u 0,by omega⟩,⟨u 1,by omega⟩)
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,G,hu,smul_eq_mul,
   show W+ft0 x-ftU x*k=j by omega] at hi
  exact hi
 simpa only[finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E,
  kce] using li.fintype_card_le_finrank
theorem rrr(hi:i<d20 h):6*drop U h i≤denominator:=by
 let W:=d20 h-(i+1)
 let T:=Amb 88021 28892 3611999 277199 (131071+h)
 have le:axa U h i≤T (W+1):=by
  rw[show W+1=d20 h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=kgr (E:=L) (M:=dZ1) (axa U h i) (T W)
 have li:=aBO (fun a=>le (hf a)) ht
 have eq:axa U h i⊓T W=axa U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (kd6 (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop U h i=n by unfold drop;omega]
 have he:fup 88021 28892 28892 (28892/2)=15356474362984:=by
  exact_mod_cast count
 rw[he] at li
 unfold denominator
 omega
end
end baw.avW
end
noncomputable section
namespace baw.avW
set_option backward.isDefEq.respectTransparency false
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (dZ0 dZR d0b)
open dZV (dZZ)
open dRp.adI (mBD specialize mixed)
open Module Finset
open abk.Protocol abk.a5m abk.a5m.Orbit
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}
variable{a h:ℕ}{w:K}{U:Submodule L dZ1}
structure aCO(g:a5j) (w:K) (t:Finset K) (h:ℕ) (U:Submodule L dZ1):Prop where
 lo:980≤h
 hi:h≤5433
 rank:baw.dZS.mass h≤(finrank L (axa U h 0):ℤ)
 adO:∀i<d20 h, ∀P∈axa U h i, ∀z∈t,
  ∀a b m:ℕ,(45478+h)*m+3*h*(a+b)≤ i →
   dZZ (specialize (mixed a b P) (z-w)) (a7X (g z)) (m+1)
theorem usq(c:Chord r g t B V F a w)
  (agree:∀z∈t,178363≤(marks r (g z)).card)
  (lo:a+980≤B.natDegree)(hi:B.natDegree≤a+5433)
  (hlift:baw.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a))
   (3*(B.natDegree-a))):
  ∃U,aCO g w t (B.natDegree-a) U:=by
 let h:=B.natDegree-a
 have hlo:980≤h:=by unfold h;omega
 have hhi:h≤5433:=by unfold h;omega
 obtain⟨hₗ,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩:=hlift
 obtain⟨m₀⟩:=(hsplit 0).agt
 obtain⟨m₁⟩:=(hsplit 1).agt
 let word:I→ L:=fun i=>algebraMap K L (r i)
 refine⟨allowed Crt word,hlo,hhi,baw.dZS.fuF hlo hhi Crt word,?_⟩
 intro i ih P hP z hz u v m hm
 have hdeg:(a7X (g z)).natDegree≤131071+h:=by
  rw[a7X,Polynomial.natDegree_map]
  have hh:=c.degree z hz
  unfold h
  omega
 have hit:∀j∈marks r (g z),(a7X (g z)).eval (d0b j)=word j:=by
  intro j hj
  have he:=(Finset.mem_filter.mp hj).2
  dsimp only[a7X,d0b,word]
  rw[Polynomial.eval_map_apply,he]
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 exact baw.Lift.mVT m₀ m₁ ha (by omega) (by omega) hp hdeg
  (marks r (g z)) (agree z hz) hit (hres z hz) hnode h₀ h₁ hsize hₗ hcap
  (ih.trans (usC hhi)) (Nat.sub_add_cancel ih.le).le hm
def rrt(U:Submodule L dZ1)(h i:ℕ):ℚ:=
 6*(drop U h i:ℚ)/denominator
def aCO.aAM(s:aCO g w t h U)(M:ℕ)
  (hl:M*denominator*(3*h*88024)≤100000000*6*finrank L (axa U h 0)):
  ahk.aeP (M/100000000:ℚ) where
 n:=d20 h
 scale:=(3*h*88024:ℕ)
 R:=rrt U h
 pos:=by
  exact_mod_cast (show 0<3*h*88024 by have:=s.lo;omega)
 lower:=fun i _=>by unfold rrt;positivity
 upper:=by
  intro i hi
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  apply(div_le_iff₀ hd).mpr
  rw[one_mul]
  exact_mod_cast rrr (U:=U) hi
 total:=by
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  unfold rrt
  rw[←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum,kdt]
  apply(le_div_iff₀ hd).mpr
  have hq:=(Nat.cast_le (α:=ℚ)).mpr hl
  push_cast at hq ⊢
  linarith only[hq]
def aCO.first(s:aCO g w t h U):ahk.aeP (12238600/100000000:ℚ):=
 s.aAM 12238600 (baw.dZS.fuH s.lo s.rank)
def aCO.second(s:aCO g w t h U)(h':1515≤h):
  ahk.aeP (14194000/100000000:ℚ):=
 s.aAM 14194000 (baw.dZS.fuG h' s.rank)
end baw.avW
end
section
set_option backward.isDefEq.respectTransparency false
/- Transport lemmas adapted from FiveBase7044, LiftPack7049 and LiftHasse7049. -/
section
noncomputable section
namespace baw.avW
open MvPolynomial Finset
open dRo.dTh (dVZ bdH)
open dRo.kbB (kbK mDV mDT mDK mDJ
 mDU mDW)
open dRo.mvx (mvJ mvL mvM)
open bd8.dTf (mwv)
open scoped Classical
abbrev usd:=MvPolynomial (Fin 5) dVZ
variable{d t u w a b:ℕ}{F:kbK}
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
lemma uss{K:Type*} [Field K](p:MvPolynomial (Fin 4) K):
  pack K (Polynomial.C p)=MvPolynomial.rename Fin.castSucc p:=by simp[pack]
lemma ust{K:Type*} [Field K]:
  pack K Polynomial.X=MvPolynomial.X 4:=by simp[pack]
lemma kb9(hf:F.natDegree≤b∧ ∀i,mwv (F.coeff i) ((d,t,u,w),a)){r:Fin 5 →₀ ℕ}
  (hr:r∈(pack dVZ F).support):
  r 0+r 1+r 2≤d∧r 2≤u∧r 1+2*r 2≤w∧r 3≤a∧r 4≤b:=by
 rw[F.as_sum_range_C_mul_X_pow,map_sum] at hr
 obtain⟨i,hi,hr⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
 rw[map_mul,map_pow,uss,ust,MvPolynomial.X_pow_eq_monomial] at hr
 obtain⟨s,hs,l,hl,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
 have he:l=Finsupp.single (4:Fin 5) i:=by
  simpa[MvPolynomial.support_monomial] using hl
 subst l
 have hd:i≤b:=Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.1
 rw[MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
 obtain⟨k,hk,rfl⟩:=Finset.mem_image.mp hs
 have h:=hf.2 i _ hk
 have hh:∀j:Fin 4,(mvJ k+Finsupp.single (4:Fin 5) i) j.castSucc=k j:=by
  intro j
  rw[Finsupp.add_apply,mvL,Finsupp.single_eq_of_ne (show j.castSucc≠(4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
 have hj:(mvJ k+Finsupp.single (4:Fin 5) i) 4=i:=by
  rw[Finsupp.add_apply,mvM,Finsupp.single_eq_same,zero_add]
 let x:=mvJ k+Finsupp.single (4:Fin 5) i
 change x (0:Fin 4).castSucc+x (1:Fin 4).castSucc+x (2:Fin 4).castSucc≤d ∧
  x (2:Fin 4).castSucc≤u∧x (1:Fin 4).castSucc+2*x (2:Fin 4).castSucc≤w ∧
  x (3:Fin 4).castSucc≤a∧x 4≤b
 dsimp only[x]
 simp only[hh,hj]
 exact⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩
lemma usy(f:bdH):pderiv 4 (rename Fin.castSucc f)=0:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  rw[map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc≠(4:Fin 5) from Fin.castSucc_ne_last i)]
  simp
lemma usu(F:kbK):
  pderiv 4 (pack dVZ F)=pack dVZ (Polynomial.derivative F):=by
 induction F using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
   Polynomial.derivative_X_pow,map_mul,map_pow,uss,ust,Derivation.leibniz,
   usy,pderiv_pow,pderiv_X_self]
  simp[uss,ust]
lemma usE(i:ℕ)(q:bdH):
  pderiv 3 (mDT i q)=(↑(i+1:ℕ):bdH)*mDT (i+1) q:=by
 ext m
 rw[coeff_pderiv,mDJ,←map_natCast (MvPolynomial.C:dVZ →+* bdH),
  coeff_C_mul,mDJ,add_assoc,←Finsupp.single_add,add_comm 1 i,
  Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,←add_assoc]
 have he:(m 3+1)*(m 3+i+1).choose i =
   (m 3+i+1).choose (i+1)*(i+1):=by
  have h1:=Nat.add_one_mul_choose_eq (m 3+i) i
  have h2:=Nat.choose_mul_succ_eq (m 3+i) i
  rw[show m 3+i+1-i=m 3+1 by omega] at h2
  rw[←h1,mul_comm, ←h2,mul_comm]
 have he':=congrArg (fun n:ℕ=>(n:dVZ)) he
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
 rw[Nat.cast_add,Nat.cast_one]
 linear_combination (q.coeff (m+Finsupp.single 3 (i+1)))*he'
lemma usB(a:bdH)(n i:ℕ):
  mDV i (Polynomial.monomial n a)=Polynomial.monomial n (mDT i a):=by
 apply Polynomial.ext
 intro k
 rw[mDK,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
 simp only[Finsupp.single_apply];split<;>simp
lemma usw(i:ℕ)(H:kbK):pderiv 3 (pack dVZ (mDV i H)) =
  (i+1)•pack dVZ (mDV (i+1) H):=by
 induction H using Polynomial.induction_on' with
 | add f g hf hg=>rw[mDW,map_add,map_add,hf,hg,mDW,map_add];simp only[nsmul_eq_mul,mul_add]
 | monomial n a=>
  rw[usB,usB,←Polynomial.C_mul_X_pow_eq_monomial,
   ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,uss,ust,Derivation.leibniz,
   pderiv_pow,pderiv_X_of_ne (by decide:(4:Fin 5)≠3)]
  have h:=pderiv_rename (Fin.castSucc_injective 4) 3 (mDT i a)
  change pderiv 3 (rename Fin.castSucc (mDT i a))=_ at h
  rw[h,usE,map_mul,map_natCast,map_mul,map_pow,uss,ust,nsmul_eq_mul]
  simp only[smul_eq_mul]
  ring
lemma usx(i:ℕ)(H:kbK):(pderiv 3)^[i] (pack dVZ H) =
  i.factorial•pack dVZ (mDV i H):=by
 induction i with
 | zero=>
  have h:mDV 0 H=H:=by ext j;rw[mDK,mDU]
  simp[h]
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,map_nsmul,usw,smul_smul,Nat.factorial_succ,mul_comm]
lemma usv(j:ℕ)(H:kbK):(pderiv 4)^[j] (pack dVZ H) =
  j.factorial•pack dVZ (Polynomial.hasseDeriv j H):=by
 have h:(pderiv 4)^[j] (pack dVZ H)=pack dVZ ((Polynomial.derivative)^[j] H):=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw[Function.iterate_succ_apply',ih,usu,Function.iterate_succ_apply']
 rw[h,←Polynomial.factorial_smul_hasseDeriv]
 change pack dVZ (j.factorial•Polynomial.hasseDeriv j H)=_
 rw[map_nsmul]
end baw.avW
end
end
/- Physical derivative transport adapted from FullDecay7054 and FullTransport7054. -/
section
namespace baw.avW
open dRp.adI
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm
 kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG
 kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI
 kdJ kdL kdK ftU ft0 ftM ftL
 ft7 kc7 kc6 kgc kco
 kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq
 fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k lEA)
open dRo.dTh (dVZ bdH)
open dRo.kbB (kgi mD6 mD5
 mD4 mD3 mDV)
variable{P:dZ1}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
private def shiftMap(S:Polynomial lEy):Row 3 →+* Row 3:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i))
private theorem usA(S:Polynomial lEy)(i:Fin 3)(P:Row 3):
  lEA (MvPolynomial.pderiv i P) S=MvPolynomial.pderiv i (lEA P S):=by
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
private theorem usf(P:Row 3)(S:(Polynomial lEy)):
  j4k P S=(lEA P S).coeff 0:=by
 let f:=MvPolynomial.C (σ:=Fin 3) (R:=(Polynomial lEy))
 let g:Fin 3→Row 3:=fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)
 change (MvPolynomial.eval (jet S)) P =
  (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
 congr 1
 ext<;>simp[f,g]
theorem mWk{P:Row 3}{S:(Polynomial lEy)}{l:ℕ}
  (hl:0<l)(h:dZZ P S l):j4k P S=0:=by
 rw[usf]
 by_contra he
 have h0:=h 0 (MvPolynomial.mem_support_iff.mpr he)
 simp at h0
 omega
lemma mWr(i:Fin 3){T:Row 3}{S:Polynomial lEy}
  (h:dZZ T S (m+1)):dZZ (MvPolynomial.pderiv i T) S m:=by
 intro t ht
 rw[usA,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
 have ht':(lEA T S).coeff (t+Finsupp.single i 1)≠0:=
  fun hz=>ht (by simp[hz])
 have hl:=h _ (MvPolynomial.mem_support_iff.mpr ht')
 rw[Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
 omega
lemma mWp(P:dZ1)(i:Fin 3)(z:K):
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
lemma dXM(P:dZ1)(z:K)(σ:Polynomial K)
  (h:dZZ (specialize P z) (a7X σ) 1):kc6 P z σ=0:=by
 have h0:=mWk (by decide) h
 rwa[mBq] at h0
abbrev entry(P:dZ1):usd:=pack dVZ (kgi P)
lemma uso(P:dZ1):
  MvPolynomial.pderiv 3 (entry P)=entry (src 0 P):=by
 have h:=usx 1 (kgi P)
 rw[←mD6,kdO] at h
 simpa[entry] using h
lemma usn(P:dZ1):
  MvPolynomial.pderiv 4 (entry P)=entry (src 1 P):=by
 have h:=usv 1 (kgi P)
 rw[←mD5,kdO] at h
 simpa[entry] using h
def usk(i:Fin 3):Fin 5:=i.castSucc.castSucc
lemma mcd(i:Fin 3)(u:ftJ):
  MvPolynomial.pderiv (usk i) (pack dVZ (mD4 u))=0:=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp[mD4,uss]
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg,add_zero]
 | mul_X f j hf=>
  have he:MvPolynomial.pderiv (usk i) (pack dVZ (mD4 (MvPolynomial.X j)))=0:=by
   fin_cases j<;>fin_cases i <;>
    simp[mD4,ust,uss,usk,MvPolynomial.pderiv_X]
  rw[map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
  simp
lemma usr(i:Fin 3)(v:Polynomial ftJ):
  MvPolynomial.pderiv (usk i) (pack dVZ (mD3 v))=0:=by
 induction v using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg,add_zero]
 | monomial m r=>
  have hc:mD3 (Polynomial.C r)=mD4 r:=by simp[mD3]
  have hx:mD3 Polynomial.X =
    Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) dVZ Polynomial.X)):=
   by simp[mD3]
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
   MvPolynomial.pderiv_mul,mcd,uss]
  simp[MvPolynomial.pderiv_pow]
lemma usl(j:Fin 3):entry (MvPolynomial.X j)=MvPolynomial.X (usk j):=by
 fin_cases j<;>simp[entry,usk,kgi,uss]
lemma usm(i:Fin 3)(P:dZ1):
  MvPolynomial.pderiv (usk i) (entry P)=entry (MvPolynomial.pderiv i P):=by
 induction P using MvPolynomial.induction_on with
 | C r=>simpa[entry,kgi] using usr i r
 | add f g hf hg=>
  unfold entry at *
  rw[map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
 | mul_X f j hf=>
  have he:MvPolynomial.pderiv (usk i) (entry (MvPolynomial.X j)) =
    entry (MvPolynomial.pderiv i (MvPolynomial.X j)):=by
   rw[usl]
   by_cases h:j=i
   · subst j;simp[entry]
   have hj:usk j≠usk i:=fun eq=>h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
   rw[MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
   simp[entry]
  unfold entry at *
  rw[map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
   map_add,map_mul,map_mul,map_mul,map_mul]
end
end baw.avW
end
end
namespace baw.avW
set_option backward.isDefEq.respectTransparency false
open dRp.adI
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm
 kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG
 kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI
 kdJ kdL kdK ftU ft0 ftM ftL
 ft7 kc7 kc6 kgc kco
 kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq
 fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k lEA)
open dRo.dTh (dVZ bdH)
open dRo.kbB (kgi mD6 mD5
 mD4 mD3 mDV)
variable{P:dZ1}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
open abk.a5m abk.a5m.Orbit
open dRo.kbB (mDL kgj)
open ahk.Geo (slots kfg)
variable{U:Submodule L dZ1}{i:ℕ}
theorem kc4{f:Fin n→dZ1}
  (hf:LinearIndependent dVZ (fun a (j l:ℕ)=>slice (f a) j l)):
  LinearIndependent dVZ (entry ∘ f):=by
 rw[Fintype.linearIndependent_iff] at hf ⊢
 intro c hc
 have he:=congrArg (pack dVZ).symm hc
 simp only[map_sum,map_smul,Function.comp_apply,entry,AlgEquiv.symm_apply_apply,map_zero] at he
 apply hf
 funext j l
 ext u
 simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,MvPolynomial.coeff_sum,
  MvPolynomial.coeff_smul,slice,mDL,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
 split_ifs with hu
 · have h':=congrArg (fun F:dRo.kbB.kbK=>
    (F.coeff l).coeff (u+Finsupp.single (3:Fin 4) j)) he
   simpa only[Polynomial.finsetSum_coeff,Polynomial.coeff_smul,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul,Polynomial.coeff_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero] using h'
 · simp
theorem kc3(hp:P∈axa U h i):
  entry P∈ba8 slots dVZ 88021 28892 ![3611999,277199]:=by
 have hh:=kgj (fut _ _ _ _ _ _ _ _ hp.1)
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=kb9 (d:=88021) (w:=28892) (t:=28892)
  (u:=28892/2) (a:=3611999) (b:=277199) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
abbrev emb:=algebraMap (Polynomial L) dVZ
theorem usi(u:ftJ)(v:L)(n:ℕ)(a b c:dVZ):
  MvPolynomial.aeval ![a,b,c,emb (Polynomial.C v),(emb (Polynomial.C v))^n]
   (pack dVZ (mD4 u)) =
   emb (Polynomial.C (MvPolynomial.aeval (R:=L) ![v,v^n] u)):=by
 induction u using MvPolynomial.induction_on with
 | C x=>simp[mD4,uss,emb]
 | add f j hf hj=>simp only[map_add,hf,hj]
 | mul_X f j hf=>
  rw[map_mul,map_mul,map_mul,hf,map_mul,map_mul,map_mul]
  congr 1
  fin_cases j<;>simp[mD4,uss,ust]
theorem lOp(g:a5j)(w z:K)(u:ftJ):
  aeval (kfg g w z) (pack dVZ (mD4 u)) =
   emb (Polynomial.C (kc7 (z-w) u)):=by
 have hh:=usi u (algebraMap K L (z-w)) p
  (emb (a7X (g z))) (emb (a7X (g z)).derivative)
  (emb (Polynomial.hasseDeriv 2 (a7X (g z))))
 unfold kfg kc7 kfX
 rw[show ahk.Geo.bb9=p by rfl]
 exact hh
theorem usg(g:a5j)(w z:K)(u:Polynomial ftJ):
  aeval (kfg g w z) (pack dVZ (mD3 u)) =
   emb (u.map (kc7 (z-w))):=by
 induction u using Polynomial.induction_on' with
 | add f j hf hj=>simp only[map_add,hf,hj,Polynomial.map_add]
 | monomial n r=>
  have hc:mD3 (Polynomial.C r)=mD4 r:=by simp[mD3]
  have hx:mD3 Polynomial.X =
    Polynomial.C (MvPolynomial.C (emb Polynomial.X)):=by simp[mD3,emb]
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
   map_mul,map_pow,lOp,uss,rename_C,MvPolynomial.aeval_C,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_X,Polynomial.map_C,map_mul,map_pow]
  rfl
theorem ush(g:a5j)(w z:K)(P:dZ1):
  aeval (kfg g w z) (entry P)=emb (kc6 P (z-w) (g z)):=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  rw[dZX.dZY.mjq]
  simpa only[entry,kgi,MvPolynomial.eval₂Hom_C] using usg g w z c
 | add f j hf hj=>simp only[entry,map_add,dZX.dZY.mjr] at *;rw[hf,hj]
 | mul_X f j hf=>
  rw[dZX.dZY.mjs,map_mul]
  have h:entry (f*MvPolynomial.X j)=entry f*entry (MvPolynomial.X j):=by simp[entry]
  rw[h,map_mul,hf,usl,MvPolynomial.aeval_X]
  congr 1
  fin_cases j<;>simp[kfg,usk,kc6,hasse2,emb]
end
end baw.avW
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW
open baw.baA abk.Geometry MvPolynomial
open dRp.adI (specialize mixed kfZ src)
open dRo.dTh (dVZ bb9)
open dZX.dZY (dZ1)
open dZV (dZZ)
open a6C (L a7X)
open K1 (K)
open ahk.Geo (kfg)
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L dZ1}{P:dZ1}
variable{g:a5j}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
def f2r(d:Fin 5 →₀ ℕ):=d 0+d 1+d 2
def tailSize(d:Fin 5 →₀ ℕ):=d 3+d 4
theorem kfJ{x:Fin 5→dVZ}{j:Fin 5}{F:usd}
  (hd:d∈(around x F).support)(hp:0<d j)(hc:d j<bb9):
  d-Finsupp.single j 1∈(around x (pderiv j F)).support:=by
 rw[umL]
 exact unL hd hp fun hh=>(not_le.mpr hc)
  (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff dVZ bb9 _).mp hh))
theorem kdY(hz:tailSize d=0)(he:f2r d=m)(hm:m<bb9)
  (ho:dZZ (specialize P (z-w)) (a7X (g z)) (m+1))
  (hd:d∈(around (kfg g w z) (entry P)).support):False:=by
 induction m generalizing P d with
 | zero=>
  have h₀:d=0:=by
   unfold f2r at he
   unfold tailSize at hz
   ext j
   have:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases this with rfl|rfl|rfl|rfl|rfl<;>simp only[Finsupp.zero_apply]<;>omega
  rw[h₀,mem_support_iff,f2n,ush,dXM P (z-w) (g z) ho,map_zero] at hd
  exact hd rfl
 | succ m ih=>
  have hex:∃j:Fin 3,0<d (usk j):=by
   unfold f2r at he
   have:0<d 0∨0<d 1∨0<d 2:=by omega
   rcases this with h|h|h
   · exact⟨0,h⟩
   · exact⟨1,h⟩
   · exact⟨2,h⟩
  obtain⟨j,hj⟩:=hex
  have h₀:usk j=0∨usk j=1∨usk j=2:=by
   fin_cases j<;>decide
  have hc:d (usk j)<bb9:=by
   unfold f2r at he;rcases h₀ with h|h|h<;>rw[h]<;>omega
  have hd':=kfJ hd hj hc
  rw[usm] at hd'
  refine ih ?_ ?_ (by omega) ?_ hd'
  · rcases h₀ with h|h|h<;>simpa[tailSize,h] using hz
  · unfold f2r at he
    rcases h₀ with h|h|h<;>rw[h] at hj<;>simp[f2r,h]<;>omega
  · rw[mWp]
    exact mWr _ ho
theorem khB(P:dZ1)(a b:ℕ):
  pderiv 3 (entry (mixed a b P))=entry (mixed (a+1) b P):=by
 rw[uso,dRp.adI.mixed,dRp.adI.mixed,(kfZ 0 1).iterate_right b _,Function.iterate_succ_apply']
theorem khk(P:dZ1)(a b:ℕ):
  pderiv 4 (entry (mixed a b P))=entry (mixed a (b+1) P):=by
 rw[usn,dRp.adI.mixed,dRp.adI.mixed,Function.iterate_succ_apply']
theorem aCO.kgG(s:aCO g w t h U)(hi:i<d20 h)(hp:P∈axa U h i)
  (hz:z∈t)(ht:tailSize d=m)
  (hm:(45478+h)*f2r d+3*h*(m+a+b)≤ i)
  (hd:d∈(around (kfg g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*bb9:=hi.trans (usC s.hi)
 have hh:6≤3*h:=by have:=s.lo;omega
 induction m generalizing a b d with
 | zero=>
  have hm':f2r d<bb9:=by
   have h₀:=Nat.mul_le_mul_right (f2r d) (by omega:6≤45478+h)
   omega
  exact kdY ht rfl hm' (s.adO i hi P hp z hz a b _ (by simpa using hm)) hd
 | succ m ih=>
  have hc:m+1<bb9:=by
   have h₀:=Nat.mul_le_mul_left (3*h) (by omega:m+1≤ m+1+a+b)
   have h₁:=Nat.mul_le_mul_right (m+1) hh
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=kfJ hd hz₃ (by omega)
    rw[khB] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[f2r] at hm ⊢
      rw[show m+(a+1)=m+1+a by omega];exact hm
  · have hd':=kfJ hd (by omega:0<d 4) (by omega)
    rw[khk] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[f2r] at hm ⊢
      rw[show m+a+(b+1)=m+1+a+b by omega];exact hm
def f2t(G C:ℕ):Fin 5→ℕ:= ![G,G,G,C,C]
theorem f2C(G C:ℕ)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (f2t G C) d=G*f2r d+C*tailSize d:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_five,f2t,f2r,tailSize]
 ring
theorem aCO.kea(s:aCO g w t h U)(hi:i<d20 h)(hp:P∈axa U h i)
  (hz:z∈t):
  dZ2 (f2t (45478+h) (3*h)) (kfg g w z) (entry P) (i+1):=by
 intro d hd
 rw[f2C]
 by_contra! hc
 exact s.kgG (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end baw.avW
end
end
section
noncomputable section
namespace baw.baA
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ ι K L:Type} [Field K][Field L]
local notation "R" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}
variable(e:(Fin 3 ⊕ ι) ≃ σ)(A:ι→ℕ)(Γ:Set (σ→K))
def sections(w:σ→ℕ)(t:ℕ):Submodule K R where
 carrier:={f | f∈ba8 e K 88021 28892 A∧ ∀x∈Γ,dZ2 w x f t}
 zero_mem':=⟨Submodule.zero_mem _,fun _ _=>dZ2.zero _ _ _⟩
 add_mem' hf hg:=⟨Submodule.add_mem _ hf.1 hg.1,fun x hx=>(hf.2 x hx).add (hg.2 x hx)⟩
 smul_mem' c _ hf:=⟨Submodule.smul_mem _ c hf.1,fun x hx=>(hf.2 x hx).smul c⟩
theorem nl1(w:σ→ℕ)(t:ℕ):
  sections e A Γ w t≤ba8 e K 88021 28892 A:=fun _ hf=>hf.1
instance usj [Fintype σ] [Fintype ι] (w:σ→ℕ) (t:ℕ):
  Module.Finite K (sections e A Γ w t):=by
 have:=(fyC e K 88021 28892 A).2
 exact Submodule.finiteDimensional_of_le (nl1 e A Γ w t)
def filtration(T:ℕ)(hw:∀i,0<w i):Net K σ where
 w:=w
 T:=T
 V:=sections e A Γ w
 initial:=⟨ifk e,fun _ _ _ _=>Nat.zero_le _⟩
 mke:=fun _ _ h _ hf=>⟨hf.1,fun x hx=>(hf.2 x hx).lower h⟩
 derive:=fun _ _ hf i=>⟨umP e hf.1 i,fun x hx=>(hf.2 x hx).partial i⟩
 bound:=hw
theorem pt1{x:σ→K}(hx:x∈Γ)(T:ℕ)(hw:∀i,0<w i):
  (filtration e A Γ T hw).top (RingHom.ker ((aeval x:MvPolynomial σ K →ₐ[K] K)))=0:=by
 let N:=filtration e A Γ T hw
 let I:=RingHom.ker ((aeval x:MvPolynomial σ K →ₐ[K] K))
 have hh:I≠ ⊤ := by
  intro h
  have h₁:aeval x (1:R)=0:=(Ideal.eq_top_iff_one I).mp h
  simp at h₁
 obtain⟨f,hf,hn⟩:=N.umO hh
 exact Nat.eq_zero_of_not_pos fun ht=>hn ((hf.2 x hx).acv ht)
theorem pt2[Fintype σ][Fintype ι][Algebra L K](ord:MonomialOrder σ)
  (n:ℕ)(p:Fin n→MvPolynomial σ L)
  (li:LinearIndependent L p)(hb:∀j,p j∈ba8 e L 88021 28892 A)
  (ho:∀j x,x∈Γ→ ∃y:σ→ L,algebraMap L K ∘ y=x∧dZ2 w y (p j) t):
  n≤Module.finrank K (sections e A Γ w t):=by
 let V:=Submodule.span L (Set.range p)
 have hn:n=Module.finrank L V:=by
  simpa[V] using (finrank_span_eq_card li).symm
 rw[hn]
 have:Module.Finite L V:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 apply kd4 K ord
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
end baw.baA
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZV (dZZ)
open baw.avW (mWp mWr mWk)
variable{F H K₀ M U T:Polynomial L}{G:Polynomial SeedField}{n j:ℕ}
variable{P:dZ1}{i:Fin 2}{a:ftJ}{z:K}
variable{h:ℕ}{D:dZ0 h}{Crt:dZR D}{f:Polynomial K}
abbrev mWf(A:Polynomial ftJ):kbL dZ1:=
 mVu A A.derivative (hasse2 A)
def mWb(i:Fin 2)(a:ftJ)(A:Polynomial ftJ):kbL dZ1:=
 mBc (mWf A) (mA6 (seed a) (src i))
abbrev mWd(A:Polynomial ftJ):=A.map (algebraMap ftJ SeedField)
lemma mWc(i:Fin 2)(a:ftJ)(H:Polynomial L)(U:Polynomial ftJ)(T:Polynomial L)(G:Polynomial SeedField)
  (x y z:Polynomial SeedField)
  (he:block H*x=block T*(mWd U-scalar a*dS i G))
  (hf:block H*y+(block H).derivative*x =
   block T*(mWd U.derivative-scalar a*(dS i G).derivative))
  (hg:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block T*(mWd (hasse2 U)-scalar a*hasse2 (dS i G))):
  ∃E:kbL fuu,
   (∀K:Polynomial L,E (MvPolynomial.C (block K))=0) ∧
   ∀P,MvPolynomial.C (block T)*shift H G (mWb i a U P)=E (shift H G P):=by
 let E:=mBc (mVu x y z) (mA6 (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (mA8 i))
 refine⟨E,fun K=>by simp[E,mBd,mA7,mVz,mA9],?_⟩
 refine transfer (shift H G) (mWb i a U) E (MvPolynomial.C (block T)) ?_ ?_
 · intro c
   have hs:shift H G (src i (MvPolynomial.C c))=mA8 i (shift H G (MvPolynomial.C c)):=by
    rw[src,mBm,aoz,aoz,mA8,mBm,
     mBo (mBg i) _ (kec (mBg i))]
   rw[mWb,mBd,mA7,mWf,mVz,zero_add,map_mul,hs,mVE,aoz]
   simp[E,mBd,mA7,mVz,mul_assoc]
 · intro j
   have hi:src i (MvPolynomial.X j)=0:=mVF _ _
   unfold E
   rw[mWb,mBd,mA7,hi,mul_zero,add_zero,mWf,mVA,
    mBd,mA7,mVC,aoA,mVB]
   have hz {A:Type} (x y z:A): ![x,y,z] ⟨0,by decide⟩=x:=rfl
   have ho {A:Type} (x y z:A): ![x,y,z] ⟨1,by decide⟩=y:=rfl
   have ht {A:Type} (x y z:A): ![x,y,z] ⟨2,by decide⟩=z:=rfl
   fin_cases j<;>simp only[hz,ho,ht] <;>
    rw[aoz]<;>first | rw[he] | rw[hf] | rw[hg]
   all_goals simp only[map_mul,map_sub];ring
lemma kfC.mWe{U:Polynomial ftJ}(h:kfC H G n T P)
  (hH:H=M*K₀)(ha:block M∣mWd U-scalar a*dS i G)(j:ℕ):
  kfC H G n (T*(K₀^3)^j) ((mWb i a U)^[j] P):=by
 obtain⟨N,hN⟩:=ha
 have hN₁:mWd U.derivative-scalar a*(dS i G).derivative =
   block M*N.derivative+(block M).derivative*N:=by
  have he:=congrArg Polynomial.derivative hN
  rw[map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
   zero_mul,zero_add,Polynomial.derivative_mul,mWd,Polynomial.derivative_map] at he
  exact he.trans (add_comm _ _)
 have hN₂:mWd (hasse2 U)-scalar a*hasse2 (dS i G) =
   block M*hasse2 N+(block M).derivative*N.derivative+hasse2 (block M)*N:=by
  have he:=congrArg hasse2 hN
  rw[show ∀x y:Polynomial SeedField,hasse2 (x-y)=hasse2 x-hasse2 y
   from fun x y=>map_sub (Polynomial.hasseDeriv 2) x y,kdL,scalar,
   Polynomial.derivative_C,kdH,zero_mul,add_zero,zero_mul,add_zero,kdL,
   mWd,kdK] at he
  exact he
 let k:=block K₀
 let x:=k^2*N
 let y:=k^2*N.derivative-k*k.derivative*N
 let z:=k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
 have hd:block H=block M*k:=by rw[hH];exact Polynomial.map_mul _
 have ht:block (K₀^3)=k^3:=Polynomial.map_pow _ _
 have hh:block H*x=block (K₀^3)*(mWd U-scalar a*dS i G):=by
  rw[hd,ht,hN]
  unfold x
  ring
 have hh₁:block H*y+(block H).derivative*x =
   block (K₀^3)*(mWd U.derivative-scalar a*(dS i G).derivative):=by
  rw[hd,ht,hN₁,Polynomial.derivative_mul]
  unfold x y
  ring
 have hh₂:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (K₀^3)*(mWd (hasse2 U)-scalar a*hasse2 (dS i G)):=by
  rw[hd,ht,hN₂,Polynomial.derivative_mul,kdL]
  unfold x y z
  ring
 obtain⟨_,he,hf⟩:=mWc i a H U (K₀^3) G x y z hh hh₁ hh₂
 exact h.iter he hf j
def kbR(z:K)(F:Polynomial L)(i:Fin 2)(j:ℕ)(Q:dZ1):=
 ∀u v:ℕ,u<j→u+v≤j→dZZ (specialize ((src i)^[v] Q) z) F (u+1)
lemma mWq(i:Fin 2)(t:Fin 3):
  Function.Commute (src i) (MvPolynomial.pderiv t:dZ1→dZ1):=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C c=>rw[MvPolynomial.pderiv_C,kbL.map_zero,src,mBm,MvPolynomial.pderiv_C]
 | add A B ha hb=>simp only[kbL.map_add,map_add,ha,hb]
 | mul_X A j ha=>
  have hv:src i (MvPolynomial.X j)=0:=mVF _ _
  have hv':src i (MvPolynomial.pderiv t (MvPolynomial.X j))=0:=by
   by_cases hj:j=t
   · subst j;simp
   simp[MvPolynomial.pderiv_X_of_ne hj]
  simp only[MvPolynomial.pderiv_mul,kbL.leibniz,kbL.map_add,map_add,hv,hv',
   map_zero,mul_zero,zero_mul,zero_add,add_zero,ha]
  ring
lemma kbR.partial(h:kbR z F i (j+1) P)(t:Fin 3):
  kbR z F i j (MvPolynomial.pderiv t P):=by
 intro u v hu hv
 rw[(mWq i t).iterate_left v P,mWp]
 exact mWr _ (h (u+1) v (by omega) (by omega))
lemma kbR.fixed(h:kbR z F i (j+1) P):kbR z F i j P:=
 fun u v hu hv=>h u v (by omega) (by omega)
lemma kbR.more(h:kbR z F i (j+1) P):kbR z F i j (src i P):=by
 intro u v hu hv
 rw[←Function.iterate_succ_apply]
 exact h u (v+1) (by omega) (by omega)
lemma mWu(U:Polynomial L)(j:ℕ)(B:Polynomial ftJ)(P:dZ1):
  (tangent U)^[j] (MvPolynomial.C B*P)=MvPolynomial.C B*(tangent U)^[j] P:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  have h:tangent U (MvPolynomial.C B)=0:=mVz _ _ _ _
  rw[Function.iterate_succ_apply',ih,kbL.leibniz,h,mul_zero,add_zero,
   Function.iterate_succ_apply']
lemma mWt(U:Polynomial L)(P:dZ1):
  tangent U P=MvPolynomial.C (aB9 U)*MvPolynomial.pderiv 0 P +
   (MvPolynomial.C (aB9 U.derivative)*MvPolynomial.pderiv 1 P +
    MvPolynomial.C (aB9 (hasse2 U))*MvPolynomial.pderiv 2 P):=by
 simp only[tangent,mVu,mBd,mA7,mBb]
lemma mWs(U:Polynomial L)
  (h:dZZ (specialize P z) F (j+1)):
  atL ((tangent U)^[j] P) z F=0:=by
 induction j generalizing P with
 | zero=>
  rw[Function.iterate_zero_apply,←mBq]
  exact mWk (by decide) h
 | succ j ih=>
  have hh (r:Fin 3):atL ((tangent U)^[j] (MvPolynomial.pderiv r P)) z F=0:=by
   apply ih
   rw[mWp]
   exact mWr _ h
  rw[Function.iterate_succ_apply,mWt]
  simp only[apd,mWu,atL,map_add,map_mul]
  unfold atL at hh
  simp only[hh,mul_zero,add_zero]
lemma mWi(i:Fin 2)(a:ftJ)(A B:Polynomial ftJ)(P:dZ1):
  mWb i a A (MvPolynomial.C B*P) =
   MvPolynomial.C (B*A)*MvPolynomial.pderiv 0 P +
   (MvPolynomial.C (B*A.derivative)*MvPolynomial.pderiv 1 P +
    MvPolynomial.C (B*hasse2 A)*MvPolynomial.pderiv 2 P) +
   MvPolynomial.C (Polynomial.C a*kfm (mBg i) B)*P +
   MvPolynomial.C (Polynomial.C a*B)*src i P:=by
 have ht:mWf A (MvPolynomial.C B)=0:=mVz _ _ _ _
 have hs:src i (MvPolynomial.C B)=MvPolynomial.C (kfm (mBg i) B):=
  mBm _ _
 rw[mWb,mBd,mA7,kbL.leibniz,ht,kbL.leibniz,hs]
 simp only[mWf,mVu,seed,mBd,mA7,mBb,map_mul]
 ring
lemma mWj{A:Polynomial ftJ}(hA:A.map (kc7 z)=U)
  (hl:kbR z F i j P)(a:ftJ)(B:Polynomial ftJ):
  atL ((mWb i a A)^[j] (MvPolynomial.C B*P)) z F =
   B.map (kc7 z)*atL ((tangent U)^[j] P) z F:=by
 have hval (C:Polynomial ftJ):atL (MvPolynomial.C C) z F =
   C.map (kc7 z):=by
  rw[atL,MvPolynomial.eval₂Hom_C]
  rfl
 have hconst (Q:Polynomial L):atL (MvPolynomial.C (aB9 Q)) z F=Q:=by
  rw[hval,aB9,Polynomial.map_map]
  have he:(kc7 z).comp (algebraMap L ftJ)=RingHom.id L:=by
   ext x
   simp[kc7,MvPolynomial.algebraMap_eq]
  rw[he,Polynomial.map_id]
 have hsum (P Q:dZ1):atL (P+Q) z F=atL P z F+atL Q z F:=map_add _ _ _
 have hprod (P Q:dZ1):atL (P*Q) z F=atL P z F*atL Q z F:=map_mul _ _ _
 induction j generalizing P B with
 | zero=>rw[Function.iterate_zero_apply,Function.iterate_zero_apply,hprod,hval]
 | succ j ih=>
  have hp:=mWs U (hl j 0 (by omega) (by omega))
  have hq:=mWs U (hl j 1 (by omega) (by omega))
  rw[Function.iterate_zero_apply] at hp
  rw[Function.iterate_one] at hq
  rw[Function.iterate_succ_apply,mWi,Function.iterate_succ_apply (tangent U),
   mWt]
  simp only[apd,mWu,hsum]
  rw[ih (hl.partial 0),ih (hl.partial 1),ih (hl.partial 2),ih hl.fixed,ih hl.more,hp,hq]
  simp only[hprod,hconst]
  simp only[Polynomial.map_mul,hA,←Polynomial.derivative_map,←kdK]
  ring
lemma mWg{A:Polynomial ftJ}(hA:A.map (kc7 z)=U)
  (hl:kbR z F i j P)(a:ftJ):
  atL ((mWb i a A)^[j] P) z F=atL ((tangent U)^[j] P) z F:=by
 simpa using mWj hA hl a 1
abbrev mWl(z:K):=Polynomial.mapRingHom (kc7 z)
abbrev atc:=Polynomial.mapRingHom (algebraMap ftJ SeedField)
lemma mWm(z:K)(U:Polynomial L):mWl z (aB9 U)=U:=by
 change (aB9 U).map (kc7 z)=U
 rw[aB9,Polynomial.map_map]
 have he:(kc7 z).comp (algebraMap L ftJ)=RingHom.id L:=by
  ext x
  simp[kc7,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]
lemma mWo(U:Polynomial L):atc (aB9 U)=block U:=by
 change (aB9 U).map (algebraMap ftJ SeedField)=block U
 rw[aB9,Polynomial.map_map]
 have he:(algebraMap ftJ SeedField).comp (algebraMap L ftJ)=algebraMap L SeedField:=
  RingHom.ext fun a=>(IsScalarTower.algebraMap_apply L ftJ SeedField a).symm
 rw[he]
lemma mWn(B:Polynomial ftJ)(β:L)(e:ℕ)
  (hβ:(mWl z B).eval β≠0):
  ∃c:ftJ, ∃Kinv:Polynomial ftJ,kc7 z c=1 ∧
   aB9 (pt β^e)∣B*Kinv-Polynomial.C c:=by
 let b:=B.eval (algebraMap L ftJ β)
 let u:=(kc7 z b)^e
 have he:kc7 z b=(mWl z B).eval β:=by
  unfold b
  rw[←Polynomial.eval_map_apply]
  have hB:kc7 z (algebraMap L ftJ β)=β:=by
   simp[kc7,MvPolynomial.algebraMap_eq]
  rw[hB]
  rfl
 have hu:u≠0:=pow_ne_zero _ (by rwa[he])
 obtain⟨Kinv,hY⟩:=sub_dvd_pow_sub_pow (Polynomial.C b) (Polynomial.C b-B) e
 rw[sub_sub_cancel] at hY
 have hb:aB9 (pt β)∣Polynomial.C b-B:=by
  rw[aB9,pt,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
   Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C]
  exact sub_self _
 let l:=algebraMap L ftJ u⁻¹
 refine⟨l*b^e,Polynomial.C l*Kinv,?_,?_⟩
 · have hl:kc7 z l=u⁻¹:=by simp[l,kc7,MvPolynomial.algebraMap_eq]
   rw[map_mul,map_pow,hl]
   exact inv_mul_cancel₀ hu
 have hm:aB9 (pt β^e)∣(Polynomial.C b-B)^e:=by
  rw[aB9,Polynomial.map_pow]
  exact pow_dvd_pow_of_dvd hb _
 convert hm.mul_left (-Polynomial.C l) using 1
 rw[map_mul,map_pow]
 linear_combination -(Polynomial.C l)*hY
lemma mWh{β:L}{e:ℕ}(a₀:L)(B:Polynomial ftJ)
  (A:Polynomial L)(R:Polynomial SeedField)
  (hβ:(mWl z B).eval β≠0)
  (ha:pt β^e∣(mWl z B)^2*U+Polynomial.C a₀*A)
  (hr:block (pt β^e)∣(atc B)^2*R+block A):
  ∃W:Polynomial ftJ, ∃a:ftJ,mWl z W=U ∧
   block (pt β^e)∣atc W-scalar a*R:=by
 obtain⟨c,Kinv,hc,hY⟩:=mWn B β e hβ
 let M:=pt β^e
 let a₁:=algebraMap L ftJ a₀
 let W:= -(Polynomial.C a₁*Kinv^2*aB9 A)
 let a:=a₁*c^2
 have hh:aB9 M∣(B*Kinv)^2-(Polynomial.C c)^2:=
  hY.trans (sub_dvd_pow_sub_pow _ _ _)
 have hp:M∣(mWl z B*mWl z Kinv)^2-1:=by
  have h:=map_dvd (mWl z) hh
  rw[mWm,map_sub,map_pow,map_pow,map_mul] at h
  have ht:mWl z (Polynomial.C c)=1:=by
   change (Polynomial.C c).map (kc7 z)=1
   rw[Polynomial.map_C,hc,map_one]
  rwa[ht,one_pow] at h
 have hc':mWl z (Polynomial.C a₁)=Polynomial.C a₀:=by
  change (Polynomial.C a₁).map (kc7 z)=_
  simp[a₁,Polynomial.map_C,kc7,MvPolynomial.algebraMap_eq]
 have hu:M∣U-mWl z W:=by
  convert dvd_sub (ha.mul_left ((mWl z Kinv)^2)) (hp.mul_left U) using 1
  unfold W
  rw[map_neg,map_mul,map_mul,map_pow,hc',mWm]
  ring
 have hv:block M∣atc (aB9 (U-mWl z W)):=by
  rw[mWo]
  exact map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
 refine⟨W+aB9 (U-mWl z W),a,?_,?_⟩
 · rw[map_add,mWm];ring
 have hh':=map_dvd atc hh
 rw[mWo,map_sub,map_pow,map_pow,map_mul] at hh'
 have hh₂:atc (Polynomial.C a₁)*(atc (Polynomial.C c))^2=scalar a:=by
  change (Polynomial.C a₁).map _*((Polynomial.C c).map _)^2=_
  rw[Polynomial.map_C,Polynomial.map_C]
  simp only[a,scalar,map_mul,map_pow]
 rw[map_add,add_sub_right_comm]
 apply dvd_add _ hv
 convert dvd_sub (hh'.mul_left (atc (Polynomial.C a₁)*R))
  (hr.mul_left (atc (Polynomial.C a₁)*(atc Kinv)^2)) using 1
 unfold W
 rw[map_neg,map_mul,map_mul,map_pow,mWo,←hh₂]
 ring
lemma kfC.mUX
  (hp:kfC (D.block i) (fuC i Crt) n T P)
  (hr:kbG D z f)(hl:kbR z (a7X f) i j P)
  {β a:L}{e:ℕ}{N:Polynomial L}
  (he:D.block i=(pt β)^e*N)(hc:IsCoprime ((pt β)^e) N)
  (hepos:0<e)
  (ha:(pt β)^e∣(kfL D i (kfX z i))^2*U +
   Polynomial.C a*(D.offset i*D.constant i)):
  ((pt β)^e)^n∣T*atL ((tangent U)^[j] P) z (a7X f):=by
 let B:=aB9 (D.constant i)+Polynomial.C (MvPolynomial.X i)*aB9 (D.slope i)
 have hB:mWl z B=kfL D i (kfX z i):=by
  have hX:mWl z (Polynomial.C (MvPolynomial.X i))=Polynomial.C (kfX z i):=by
   change (Polynomial.C (MvPolynomial.X i)).map (kc7 z)=_
   simp[Polynomial.map_C,kc7]
  unfold B
  rw[map_add,map_mul,mWm,mWm,hX]
  rfl
 have hβ:(mWl z B).eval β≠0:=by
  rw[hB]
  have hzero:(D.block i).eval β=0:=by
   rw[he,Polynomial.eval_mul,Polynomial.eval_pow,pt,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_pow (ne_of_gt hepos),zero_mul]
  intro hb
  obtain⟨q,r,hqr⟩:=(hr i).1
  have h:=congrArg (Polynomial.eval β) hqr
  simp only[Polynomial.eval_add,Polynomial.eval_mul,hb,hzero,mul_zero,zero_add,
   Polynomial.eval_one] at h
  exact zero_ne_one h
 have hG:block (pt β^e)∣(atc B)^2*dS i (fuC i Crt) +
   block (D.offset i*D.constant i):=by
  have hb:atc B=block (D.constant i)+mWa i*block (D.slope i):=by
   unfold B
   rw[map_add,map_mul,mWo,mWo]
   congr 2
   change (Polynomial.C (MvPolynomial.X i)).map (algebraMap ftJ SeedField)=_
   rw[Polynomial.map_C]
  rw[hb,show block (D.offset i*D.constant i) =
   block (D.offset i)*block (D.constant i) from Polynomial.map_mul _]
  apply dvd_trans _ (mV7 i Crt hr)
  rw[he]
  exact map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) (dvd_mul_right _ _)
 rw[←hB] at ha
 obtain⟨W,b,hW,hb⟩:=mWh a B _ _ hβ ha hG
 have hv:=(hp.mWe he hb j).mVR hr
 have hv':=mWg (U:=U) (A:=W) hW hl b
 rw[hv',he,mul_pow,mul_right_comm T] at hv
 exact(hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)
end
end baw.Lift
end
