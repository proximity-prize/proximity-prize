import ProximityPrize.SubmissionLower.TierLocated20
import ProximityPrize.SubmissionLower.RevisedRetain
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
section
/- The characteristic estimates use the tiered polynomial box. Adapted from the 71.19 AxisRigid argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry MvPolynomial
open scoped Classical
variable{F Q J N D:R}{G:Root F}{P:Ideal R}
variable{net:Net Ω (Fin 5)}{g c:ℕ}
/-- Discard all vertical terms above the degree in the residue field. -/
private theorem bbX(p:Law F J N D G)(Q:R):
  ∃H:R,degreeOf 2 H≤(vertical F Q).natDegree∧F∣Q-H:=by
 let j:=(vertical F Q).natDegree
 let H:R:= ∑i∈Finset.range (j+1),(unpack 2 Q).coeff i*MvPolynomial.X 2^i
 refine⟨H,?_,?_⟩
 · unfold H
   refine(degreeOf_sum_le ..).trans (Finset.sup_le fun i hi=> ?_)
   refine(degreeOf_mul_le ..).trans ?_
   rw[bcf,zero_add]
   apply(degreeOf_pow_le ..).trans
   simpa[degreeOf_X] using (Nat.le_of_lt_succ (Finset.mem_range.mp hi):i≤j)
 · apply bcl p.prime p.free p.balance.positive
   have hx:vertical F (MvPolynomial.X 2)=Polynomial.X:=by
    change (unpack 2 (MvPolynomial.X 2)).map (residue F)=_
    rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X]
   rw[map_sub,sub_eq_zero]
   refine((vertical F Q).as_sum_range_C_mul_X_pow).trans ?_
   unfold H
   rw[map_sum]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[bck,map_mul,bcm _ (bcf ..),map_pow,hx]
private theorem bbZ(p:Law F J N D G)(l:baC P F 1)
  (q:bbV net g c)(hp:Parent P true)(hu:pqO Q)(hn:¬F∣Q):
  van net P Q≤c*(vertical F Q).natDegree:=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hd:bb5.card=dim P:=by rw[hp.size];decide
 have hj:(vertical F Q).natDegree<bb9:=
  lt_of_le_of_lt (Polynomial.natDegree_map_le.trans (bcg 2 Q)) (vbO hu 2)
 by_contra! hv
 have hs:=bcb (j:=2) hp.prime (q.solves hp.prime hp.asH) hd q.aCv hQ hv
 obtain⟨H,hH,hf⟩:=bbX p Q
 have hf':baw.baA.Stable P 2 F (vertical F Q).natDegree:=by
  intro a ha
  cases a with
  | zero=>exact l.mem
  | succ a=>
   rw[Function.iterate_succ_apply,pderiv_eq_zero_of_notMem_vars
    (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h p.free)]
   exact baw.baA.Stable.zero P 2 a a le_rfl
 have hh:baw.baA.Stable P 2 (Q-H) (vertical F Q).natDegree:=by
  obtain⟨U,hu⟩:=hf
  rw[hu,mul_comm]
  exact hf'.mul U
 have ht:=hs.sub hh
 rw[sub_sub_cancel] at ht
 exact hn ((dvd_sub_left (l.polar.extract hH hj ht)).mp hf)
theorem Law.bbY(p:Law F J N D G)(l:baC P F 1)
  (q:bbV net g c)(hp:Parent P true)(i:ℕ)
  (hsm:pqO (F^i*Q))(hn:¬F∣Q):
  van net P (F^i*Q)≤c*(i+(vertical F Q).natDegree):=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 induction i with
 | zero=>
  rw[pow_zero,one_mul] at hsm ⊢
  rw[zero_add]
  exact bbZ p l q hp hsm hn
 | succ i ih=>
  rw[pow_succ',mul_assoc] at hsm ⊢
  have hu:F^i*Q≠0:=mul_ne_zero (pow_ne_zero _ p.prime.ne_zero) hQ
  have hn':=mul_ne_zero p.prime.ne_zero hu
  have hs:pqO F:=bb1 (dvd_mul_right _ _) hn' hsm
  have hrec:=ih (bb1 (dvd_mul_left _ _) hn' hsm)
  obtain⟨a,ha⟩:=pqQ hs p.prime
  have hd:bb5.card=dim P:=by rw[hp.size];decide
  have hf:=Polar.bound (p:=bb9) hp.prime (q.solves hp.prime hp.asH) hd q.aCv
   p.prime ha l.polar p.free p.prime.not_isUnit (vbO hs 2)
  rw[p.free,max_eq_right (Nat.zero_le 1),mul_one] at hf
  rw[bci net P p.prime.ne_zero hu,Nat.succ_add,Nat.mul_succ]
  omega
theorem Law.baX(p:Law F J N D G)(l:baC P F 1)
  (q:bbV net g c)(hp:Parent P true){otherProduct:R}(i:ℕ)
  (hsm:pqO (otherProduct*(F^i*Q)))(hn:¬F∣Q)(hv:otherProduct∉P):
  van net P (otherProduct*(F^i*Q))≤c*(i+(vertical F Q).natDegree):=by
 have hZ:otherProduct≠0:=by rintro rfl;exact hv P.zero_mem
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hU:=mul_ne_zero (pow_ne_zero i p.prime.ne_zero) hQ
 have hb:pqO (F^i*Q):=bb1 (dvd_mul_left _ _) (mul_ne_zero hZ hU) hsm
 rw[bci net P hZ hU,Nat.eq_zero_of_not_pos (mt (bcj net hp.prime hZ).mp hv),zero_add]
 exact Law.bbY p l q hp i hb hn
section Graphs
open Flow baE
variable{P':Ideal R}{F' B:R}{H H':Raw}
private theorem bbW(v:Graph P H)(v':Graph P' H')
  (hb:Prime B)(hd:degreeOf 2 B=0)(h:B∈P)(h':B∈P'):P≤P':=by
 have h₁:B∣bb4 H:=
  ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
   (fun ht=>v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
 have h₂:B∣bb4 H':=
  ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
   (fun ht=>v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
 have hm:bb4 H∈P':=P'.mem_of_dvd h₁ h'
 have hl:bb4 (move H)∈P':=by
  have ht:=v'.tangent (f:=H) hm
  have hz:pderiv 2 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun hx=>mem_vars_iff_degreeOf_ne_zero.mp hx v.free)
  rw[bbU.aNz,hz,mul_zero,sub_zero] at ht
  change bb4 (Flow.slope H'*move H)∈P' at ht
  rw[map_mul] at ht
  exact(v'.prime.mem_or_mem ht).resolve_left v'.akE
 have hd':degreeOf 2 (bb4 (Flow.slope H))=0:=by
  rw[bca,Flow.slope,two_mul]
  have hz:degreeOf 2 (pderiv 1 H)≤0:=(bb0 _ _ H).trans v.free.le
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
 have hn':bb4 (Flow.slope H)∉P':=
  fun hs=>v.akE (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
 intro f hf
 obtain⟨n,a,b,hf'⟩:=v.ab6 hf
 have hs:f*bb4 (Flow.slope H)^n∈P':=by
  rw[←map_pow,hf']
  exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
 exact(v'.prime.mem_or_mem hs).resolve_right fun hs'=>hn' (v'.prime.mem_of_pow_mem n hs')
theorem baM(l:baC P F 1)(hp:Parent P true)(gr:bay P F H)
  (l':baC P' F' 1)(hp':Parent P' true)(gr':bay P' F' H')
  (hne:P≠P'):F∉P':=by
 intro he
 exact hne (le_antisymm (bbW gr.graph gr'.graph l.prime l.free l.mem he)
  (bbW gr'.graph gr.graph l.prime l.free he l.mem))
end Graphs
/-- A section's filtration index is bounded by the last surviving layer
at the generic point and its weighted order of vanishing there. -/
theorem ba6{D:Ideal R}{f:R}{j:ℕ}
  (hv:net.Valid bb9)(hp:D.IsPrime)(hj:j≤net.T)
  (hf:f∈net.V j)(hn:f≠0):
  j≤net.top D+van net D f:=by
 have h:j-net.top D≤van net D f:=by
  letI:=hp
  letI:=bcd Ω (FractionRing (R ⧸ D)) bb9
  rw[bch net hp,bb8 hn]
  have h':=net.order (bb3 D) hv hj hf
  rwa[bb6] at h'
 omega
open Finset in
theorem ba3{α:Type} [DecidableEq α](f:ℕ→α)(F:α→R)(i:ℕ)
  (hp:P.IsPrime)(hne:∀j< i,f j≠f i→F (f j)∉P):
  ∃Z₀∉P,(∏j∈range i,F (f j)) =
   Z₀*(F (f i))^((range i).filter (fun j=>f j=f i)).card:=by
 letI:=hp
 refine⟨∏j∈(range i).filter (fun j=> ¬ f j=f i),F (f j),?_,?_⟩
 · intro h
   obtain⟨j,hj,hm⟩:=Ideal.IsPrime.prod_mem_iff.mp h
   obtain⟨hji,hd⟩:=mem_filter.mp hj
   exact hne j (mem_range.mp hji) hd hm
 · refine(prod_filter_not_mul_prod_filter (range i) (fun j=>f j=f i)
    (fun j=>F (f j))).symm.trans ?_
   apply congrArg (_ * ·)
   rw[←prod_const]
   exact prod_congr rfl fun j hj=>congrArg F (mem_filter.mp hj).2
end ahk.Geo.ahm.Sea.gcS
end
end
section
/- The horizontal stock uses the actual near dimensions. Adapted from the 71.19 AxisSteps argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
variable[iρ:bpB]
open baw baw.baA Gauss abk.Geometry MvPolynomial Module Finset
open scoped Classical Pointwise
variable{P:Ideal R}{F J N D:R}{G:Root F}
variable{i j k n:ℕ}{U:System}{W:ahI}
/-- Residual dimensions after the first i horizontal factors. -/
def a9R(x y a b:ℕ→ℕ)(i:ℕ):baG:=
 ⟨∑s∈range i,x s, ∑s∈range i,y s,1,1,
  (4000000 - ∑s∈range i,a s)+1,(bpB.b - ∑s∈range i,b s)+1⟩
abbrev a9Q(q:ℕ→ baG):ahI:=fun i j=>mass (q i) 1 j
theorem baU(l:baC P F 1){x y a b:ℕ→ℕ}
  (hx:x i=bbh F)(hy:y i=bbi F)
  (ha:a i=bbf F)(hb:b i=bbg F)(Q:R)(j:ℕ):
  F*Q∈bin (a9R x y a b i) 1 j↔
   Q∈bin (a9R x y a b (i+1)) 1 j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero l.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) l.prime.ne_zero h,
  bcA _ (bcr slots) l.prime.ne_zero h,
  degreeOf_mul_eq l.prime.ne_zero h,degreeOf_mul_eq l.prime.ne_zero h]
 have hi:=l.index
 unfold wt at hi
 simp only[a9R,sum_range_succ,hx,hy,ha,hb,bbh,bbf,bbg,wt,mul_one,one_mul]
 omega
variable{q:ℕ→ baG}
def baB(F:R)(q:ℕ→ baG)(i:ℕ):Prop:=
 ∀Q:R, ∀j:ℕ,F*Q∈bin (q i) 1 j↔Q∈bin (q (i+1)) 1 j
theorem Law.aKc(p:Law F J N D G)
  (hu:U≤bin (q i) 1 0)(hstep:baB F q i)
  (hj:∀Q∈U, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω U+finrank Ω (bin (q (i+1)) 1 j) ≤
   finrank Ω (bbj U F 1)+finrank Ω (bin (q i) 1 j):=by
 let V:=times (MvPolynomial.X 2^j) (bin (q (i+1)) 1 j)
 let T:=bcq (q i) 1 j⊔times F V
 let L:=bin (q i) 1 0
 have hu₀:=Submodule.finiteDimensional_of_le hu
 have hs:bbj U F 1≤bin (q (i+1)) 1 0:=by
  intro Q hQ
  change F^1*Q∈U at hQ
  rw[pow_one] at hQ
  exact(hstep Q 0).mp (hu hQ)
 have hu₁:=Submodule.finiteDimensional_of_le hs
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin (q i) 1 j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(hstep Q j).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔U≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw (q i) 1 j)) hu
 have h₂:=Submodule.finrank_mono h₁
 have hsub:T⊓U≤times F (bbj U F 1):=by
  rintro Q ⟨h,hq⟩
  suffices F∣Q by
   obtain⟨Q,rfl⟩:=this
   refine⟨Q,?_,rfl⟩
   change F^1*Q∈U
   rwa[pow_one]
  by_contra hn
  obtain⟨L,hl,_,⟨Q',_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
  change L+F*Q'=Q at he
  have hd:¬ F∣L:=fun h=>hn (he ▸ dvd_add h (dvd_mul_right ..))
  have hv:vertical F F=0:=by
   have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
   rw[bcm F p.free,hr,map_zero]
  have ht:=hj Q hq hn
  rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact(bct (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (bcg 2 L)))
 have h₃:=Submodule.finrank_mono hsub
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T U
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq (q i) 1 j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq (q i) 1 j)
  (times (MvPolynomial.X 2^j) (bin (q i) 1 j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq (q i) 1 j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,bcx p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 rw[bcx p.prime.ne_zero] at h₃
 dsimp only[T,V,L] at *
 rw[bcx hw] at h₅
 omega
variable{m:ahI}
def baz(m:ahI):Prop:=
 (∀i j,0≤bbm m i j)∧(∀i j,14447≤j→first m i j=0)
def Units(q:ℕ→ baG):Prop:= ∀i,(q i).a=1∧(q i).b=1
theorem ba1(hs:Units q)(i j:ℕ):
  6*(finrank Ω (bin (q i) 1 j):ℚ)=a9Q q i j:=by
 rw[bcu,(hs i).1,(hs i).2,Nat.cast_one,mul_one,mul_one]
theorem baN(hs:Units q)(hh:∀i, ∃F≠(0:R),baB F q i):
  baz (a9Q q):=by
 constructor
 · intro i j
   obtain⟨F,hf,he⟩:=hh i
   have z:=(Nat.cast_le (α:=ℚ)).mpr (bcz hf
    (bco (q i) (i:=1) le_rfl (Nat.le_succ j))
    (fun u=>he u j) (fun u=>he u (j+1)))
   rw[Nat.cast_add,Nat.cast_add] at z
   rw[bbm,first,first,←ba1 hs, ←ba1 hs, ←ba1 hs, ←ba1 hs]
   linarith only[z]
 intro i j hj
 have hh (v:ℕ):a9Q q v j=0:=
  bba _ (Or.inr (Or.inl (by omega)))
 rw[first,hh,hh,sub_zero]
theorem bcn(hg:baz m)(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first m i k≤aKV m W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then bbm m i j else 0:=
  ite_nonneg (hg.1 ..) le_rfl
 by_cases hl:14447≤k
 · rw[hg.2 i _ hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold aKV
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),bbm m i (k+j)
 · unfold bbm
   rw[bav,←he,hg.2 i _ le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem baW{t:ℕ}(hg:baz m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,aKV m W n i)≤ mean m W k:=by
 unfold aKV mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>bcy (hg.1 ..) (hw _ (mem_range.mp hi) _)
theorem Law.ba4(p:Law F J N D G)(hs:Units q)(he:baB F q i)
  (hu:U≤bin (q i) 1 0)
  (hg:baz (a9Q q))(hw:Monotone (W i))
  (ho:∀Q∈U, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω U:ℚ)-finrank Ω (bbj U F 1)) ≤
   aKV (a9Q q) W n i:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈U, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 have hh:6*((finrank Ω U:ℚ)-finrank Ω (bbj U F 1))≤first (a9Q q) i k:=by
  have h:=(Nat.cast_le (α:=ℚ)).mpr (Law.aKc p hu he hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  rw[first,←ba1 hs,←ba1 hs]
  linarith only[h]
 exact hh.trans (bcn hg hw hk)
end ahk.Geo.ahm.Sea.gcS
end
end
section
/- Choose the least current time. Adapted from the 71.19 AxisGreedy argument. -/
noncomputable section
namespace ahk
open Finset
/-- Choose an axis with minimum current time, increasing its next time by one tick. -/
theorem vgH{α:Type*} [DecidableEq α](I:Finset α)(w:α→ℕ)(t:α→ℚ)
  (hw:0 < ∑a∈I,(w a:ℚ)):
  ∃f:ℕ→α,(∀k,f k∈I)∧ ∀k,
   t (f k)+(((range k).filter (fun j=>f j=f k)).card:ℚ)/88024 ≤
    mean I (fun a=>(w a:ℚ)) t +
     (∑j∈range k,(w (f j):ℚ))/(88024 * ∑a∈I,(w a:ℚ)):=by
 have hI:I.Nonempty:=by
  by_contra h
  rw[not_nonempty_iff_eq_empty.mp h,sum_empty] at hw
  exact lt_irrefl _ hw
 let time (c:α→ℕ) (a:α):=t a+(c a:ℚ)/88024
 choose pick hp hmin using fun c=>exists_min_image I (time c) hI
 let C:ℕ→α→ℕ:=Nat.rec (motive:=fun _=>α→ℕ) (fun _=>0)
  (fun _ c a=>c a+if pick c=a then 1 else 0)
 let f:ℕ→α:=fun k=>pick (C k)
 have hc (k:ℕ) (a:α):C k a=((range k).filter (fun j=>f j=a)).card:=by
  induction k with
  | zero=>simp[C]
  | succ k ih=>
   change C k a+(if f k=a then 1 else 0)=_
   simp only[Finset.card_filter,sum_range_succ] at ih ⊢
   rw[ih]
 have hs (k:ℕ): ∑a∈I,(w a:ℚ)*(Nat.cast (R:=ℚ) (C k a)) =
   ∑j∈range k,(w (f j):ℚ):=by
  induction k with
  | zero=>simp[C]
  | succ k ih=>
   change ∑a∈I,(w a:ℚ)*(Nat.cast (R:=ℚ) (C k a+if f k=a then 1 else 0))=_
   simp only[Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,
    mul_ite,mul_one,mul_zero,sum_add_distrib,sum_range_succ]
   rw[ih,sum_ite_eq,if_pos (show f k∈I from hp _)]
 refine⟨f,fun k=>hp _,fun k=> ?_⟩
 rw[←hc]
 have hm:=a9P (w:=fun a=>(w a:ℚ)) (I:=I) (t:=time (C k))
  (fun _ _=>Nat.cast_nonneg _) (hmin (C k)) hw
 apply hm.trans
 simp only[mean,time,mul_add, ←mul_div_assoc,sum_add_distrib, ←Finset.sum_div]
 rw[hs,add_div,div_div]
end ahk
end
end
section
/- Payment of successive independent horizontal factors at a single tier. Adapted from the 71.19 AxisJoint argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry MvPolynomial Module Finset Flow baE
open scoped Classical Pointwise
variable{P:Ideal R}{F Q:R}{H:Raw}
variable{i j k n C G M:ℕ}{net:Net Ω (Fin 5)}
variable{E:ℚ}{tab:aeP (Dual.val M)}
local notation "unitC" => baw.avW.factor
local notation "axisCap" => (92151602049024*4000000*bpB.b : ℚ)
private theorem ba7(ss:hEY net G C E tab)(hi:i<tab.n)(hr:0<tab.R i):
  ∃j:ℕ,j≤net.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i*axisCap≤6*finrank Ω (net.V j):=by
 obtain⟨j,he,hj⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.axa i hi hr
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 refine⟨j,hjk.symm ▸ hk,he,?_⟩
 have hb:0<(bpB.b:ℚ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) bpB.range.1)
 apply(le_div_iff₀ (show 0<axisCap by positivity)).mp
 convert hj using 2<;>norm_num[Fin.prod_univ_two,baw.avW.baD.hHK,bpB.b]<;>ring
private theorem ba2(ss:hEY net G C E tab)(hf:F∈net.V j):
  pqO F:=ss.box j hf
private theorem baQ(ss:hEY net G C E tab)(hp:Parent P true)
  {q t:ℚ}(ht:age net C P≤t)(lo:ℕ)(h:t+(lo:ℚ)/88024≤q)
  (hj:j≤net.T)(he:(j:ℚ)/unitC C=tab.level n)
  (hf:F∈net.V j)(hn:F≠0)(hv:van net P F≤C*(lo+i)):
  (n+1:ℚ)≤tab.scale*(q+(i:ℚ)/88024):=by
 have hw:=ba6 ss.weights.valid hp.prime hj hf hn
 have hr:(j:ℚ)≤(net.top P:ℚ)+C*((lo:ℚ)+i):=by
  exact_mod_cast hw.trans (Nat.add_le_add_left hv _)
 rw[mul_comm,←div_le_iff₀ tab.pos]
 change tab.level n≤_
 rw[←he]
 have hp':(0:ℚ)<C:=Nat.cast_pos.mpr ss.scale.pos
 unfold age at ht
 refine(div_le_div_of_nonneg_right hr ss.scale.fac.le).trans ?_
 rw[add_div,baw.avW.factor,
  show(C:ℚ)*((lo:ℚ)+i)/(C*88024)=(lo:ℚ)/88024+(i:ℚ)/88024 by field_simp]
 unfold baw.avW.factor at ht
 linarith only[ht,h]
private theorem baO(ss:hEY net G C E tab)
  (x y a b:ℕ→ℕ):
  net.V j≤bin (a9R x y a b 0) 1 0:=by
 intro f hf
 refine bbc.mpr ?_
 intro e he
 have hs:=ss.box j hf
 rw[ba8,mem_restrictSupport_iff] at hs
 obtain⟨hx,hy,hz⟩:=hs he
 change e 0+e 1+e 2≤88021 at hx
 change e 1+2*e 2≤28892 at hy
 have ha:e 3≤3999999:=hz 0
 have hb:e 4≤bpB.tail:=hz 1
 simp only[allowed,a9R,range_zero,sum_empty,bpB.b]
 omega
structure bax(net:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (F:R) (t:ℚ):Prop where
 hp:Parent P true
 plane:baC P F 1
 graph:∃H,bay P F H
 pos:0<bbi F
 time:age net C P≤t
variable{α:Type} [DecidableEq α]
variable{I:Finset α}{A:α→Ideal R}{D:α→R}{t:α→ℚ}{w:α→ℕ}
def used(f:ℕ→α)(i:ℕ):=
 ((range i).filter (fun j=>f j=f i)).card
private theorem bbe{U:System}{R₀:R}(h:Q∈bbj U R₀ 1):R₀*Q∈U:=by
 change R₀^1*Q∈U at h
 rwa[pow_one] at h
private theorem baP(ss:hEY net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {q:ℕ→ baG}(hs:Units q)(he:∀i,baB (D (f i)) q i)
  {W:ahI}(hw:∀i,Monotone (W i))
  (ho:∀i j:ℕ,tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j)
  (h0:a9Q q k 0=0)
  (hV:∀j,net.V j≤bin (q 0) 1 0)
  (hg:baz (a9Q q))(n:ℕ)(hnr:n<tab.n):
  tab.R n*axisCap≤ ∑i∈range k,aKV (a9Q q) W n i:=by
 by_cases hpos:0<tab.R n
 swap
 · exact(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) (by positivity)).trans
    (sum_nonneg fun _ _=>sum_nonneg fun _ _=>ite_nonneg (hg.1 ..) le_rfl)
 obtain⟨j,hj,hlev,ad3⟩:=ba7 ss hnr hpos
 let Z₀:ℕ→R:=fun i=> ∏r∈range i,D (f r)
 let V:ℕ→ System:=fun i=>aqm (net.V j) (Z₀ i)
 have hz:V 0=net.V j:=by
  ext Q
  change Z₀ 0*Q∈net.V j↔_
  simp[Z₀]
 have hv (i:ℕ):V (i+1)=bbj (V i) (D (f i)) 1:=by
  ext Q
  change Z₀ (i+1)*Q∈net.V j↔Z₀ i*(D (f i)^1*Q)∈net.V j
  simp only[Z₀,prod_range_succ,pow_one,mul_assoc]
 have hinc (i:ℕ):V i≤bin (q i) 1 0:=by
  induction i with
  | zero=>rw[hz];exact hV j
  | succ i ih=>
   rw[hv i]
   intro Q hQ
   exact(he i Q 0).mp (ih (bbe (U:=V i) (R₀:=D (f i)) hQ))
 let d (i:ℕ):=(finrank Ω (V i):ℚ)
 have hk:d k=0:=by
  have h₁:=ba1 hs k 0
  rw[h0] at h₁
  have h₂:=(Nat.cast_le (α:=ℚ)).mpr (Submodule.finrank_mono (hinc k))
  exact le_antisymm (by unfold d;linarith only[h₁,h₂]) (Nat.cast_nonneg _)
 have hstep (i:ℕ):6*(d i-d (i+1))≤aKV (a9Q q) W n i:=by
  have hi:=hc (f i) (hf i)
  obtain⟨H,hH⟩:=hi.graph
  obtain⟨r,hr⟩:=bbb hi.plane hH hi.pos
  unfold d
  rw[hv i]
  apply Law.ba4 hr hs (he i) (hinc i) hg (hw i)
  intro Q hQ hnd
  apply le_trans _ (ho i _)
  have hd (s:ℕ) (_:s< i) (hne:f s≠f i):D (f s)∉A (f i):=by
   have hs:=hc (f s) (hf s)
   exact baM hs.plane hs.hp (Classical.choose_spec hs.graph)
    hi.plane hi.hp hH (fun he=>hne (hn (hf s) (hf i) he))
  obtain⟨B₀,hB,hZ⟩:=ba3 f D i hi.hp.prime hd
  change Z₀ i*Q∈net.V j at hQ
  change Z₀ i=B₀*D (f i)^used f i at hZ
  have hvq:Z₀ i*Q≠0:=mul_ne_zero
   (Finset.prod_ne_zero_iff.mpr (fun s _=>(hc (f s) (hf s)).plane.prime.ne_zero))
   (by rintro rfl;exact hnd (dvd_zero _))
  rw[hZ,mul_assoc] at hQ hvq
  have hv':=Law.baX hr hi.plane ss.weights hi.hp (used f i)
   (ba2 ss hQ) hnd hB
  exact baQ ss hi.hp hi.time (used f i) le_rfl hj hlev hQ hvq hv'
 have hs':=sum_le_sum (s:=range k) (fun i _=>hstep i)
 rw[←Finset.mul_sum] at hs'
 have ht:=bav d 0 k
 simp only[zero_add,hk,sub_zero] at ht
 rw[ht,show d 0=(finrank Ω (net.V j):ℚ) by unfold d;rw[hz]] at hs'
 exact ad3.trans hs'
private theorem baL(x y a b:ℕ→ℕ)(h:∀i,0<y i)
  (n:ℕ)(hn:28893≤n)(j:ℕ):
  a9Q (a9R x y a b) n j=0:=by
 apply bba
 right;left
 have hy:n≤ ∑r∈range n,y r:=by
  simpa using (sum_le_sum (s:=range n) (f:=fun _=>1) (g:=y) (fun r _=>h r))
 change 28893≤(∑r∈range n,y r)*1+2*j
 omega
theorem ba5(ss:hEY net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {T B:ℚ}(ht:0≤T)(hb:0<B)
  (hs:∀i,t (f i)+(used f i:ℚ)/88024 ≤
   T+(∑j∈range i,(w (f j):ℚ))/(88024*B)):
  let x:=fun k=>bbh (D (f k))
  let y:=fun k=>bbi (D (f k))
  let a:=fun k=>bbf (D (f k))
  let b:=fun k=>bbg (D (f k))
  let q:=a9R x y a b
  let W:=fun i j:ℕ=>tab.scale*(T+((∑k∈range i,(w (f k):ℚ))/(88024*B)+(j:ℚ)/88024))
  (∀j,a9Q q 28893 j=0)∧Dual.val M*tab.scale*axisCap≤ mean (a9Q q) W 28893:=by
 intro x y a b q W
 have hu:Units q:=fun _=>⟨rfl,rfl⟩
 have he (i:ℕ):baB (D (f i)) q i:=
  baU (x:=x) (y:=y) (a:=a) (b:=b) (i:=i)
   (hc (f i) (hf i)).plane rfl rfl rfl rfl
 have hg:=baN hu (fun i=>⟨_,(hc (f i) (hf i)).plane.prime.ne_zero,he i⟩)
 have h0:∀j,a9Q q 28893 j=0:=
  baL x y a b (fun r=>(hc (f r) (hf r)).pos) 28893 le_rfl
 refine⟨h0,?_⟩
 have hw (i:ℕ):Monotone (W i):=by
  intro j k hj
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
   (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)))) tab.pos.le
 have ho (i j:ℕ):tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j:=by
  unfold W
  rw[←add_assoc T]
  exact mul_le_mul_of_nonneg_left (add_le_add (hs i) le_rfl) tab.pos.le
 have raw (i:ℕ) (hi:i∈range tab.n):=
  baP ss hc hn f hf hu he hw ho (h0 0) (fun _=>baO ss x y a b)
   hg i (mem_range.mp hi)
 apply(mul_le_mul_of_nonneg_right tab.total (show 0≤axisCap by positivity)).trans
 rw[Finset.sum_mul]
 apply(sum_le_sum raw).trans
 exact baW hg (fun _ _ _=>
  mul_nonneg tab.pos.le (add_nonneg ht (by positivity)))
end ahk.Geo.ahm.Sea.gcS
end
end
section
/- Sum by parts in both directions. Adapted from the 71.19 AxisMean argument. -/
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
open Finset
private theorem bbl(a g:ℕ→ℚ)(n:ℕ):
  ∑i∈range n,a i*(g i-g (i+1)) =
   a 0*g 0-a n*g n +
   ∑i∈range n,(a (i+1)-a i)*g (i+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,sum_range_succ]
  ring
theorem bbk(m:ahI)(n:ℕ)(v:ℕ→ℕ)(L t W:ℚ)
  (h:∀j,m n j=0)(h':∀i,m i 14447=0):
  mean m (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n =
  L*(t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W) +
   (∑j∈range 14447,m 0 (j+1))/88024):=by
 let a (i:ℕ):ℚ:=t+(∑k∈range i,(v k:ℚ))/(88024*W)
 have row (i:ℕ):(∑j∈range 14447,
   L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))*bbm m i j) =
   L*(a i*first m i 0+(∑j∈range 14447,first m i (j+1))/88024):=by
  let b (j:ℕ):ℚ:=L*(a i+(j:ℚ)/88024)
  have hb (j:ℕ):b (j+1)-b j=L/88024:=by
   simp only[b,Nat.cast_add,Nat.cast_one]
   ring
  have he:first m i 14447=0:=by rw[first,h',h',sub_zero]
  simp only[←add_assoc]
  change (∑j∈range 14447,b j*(first m i j-first m i (j+1)))=_
  rw[bbl b (first m i),he]
  simp only[hb, ←Finset.mul_sum,show b 0=L*a i by simp[b]]
  ring
 have ha (i:ℕ):a (i+1)-a i=(v i:ℚ)/(88024*W):=by
  simp only[a,sum_range_succ]
  ring
 have hh:(∑i∈range n,a i*first m i 0) =
   t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W):=by
  unfold first
  rw[bbl a (fun i=>m i 0),h]
  simp only[ha,show a 0=t by simp[a],mul_zero,sub_zero,div_mul_eq_mul_div,←sum_div]
 have hv (j:ℕ): ∑i∈range n,first m i (j+1)=m 0 (j+1):=by
  simpa[first,h] using bav (fun i=>m i (j+1)) 0 n
 unfold mean
 simp only[row, ←Finset.mul_sum,sum_add_distrib, ←sum_div]
 rw[hh,sum_comm (s:=range n) (t:=range 14447)]
 simp only[hv]
end ahk.Geo.ahm.Sea.gcS
end
end
section
/- Equal weights retain the actual sequence of degrees until the last step.
   The first column computation uses the AxisPayment argument from 71.19. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
open baw baw.baA baw.avW abk.Geometry MvPolynomial Module Finset Flow baE
open scoped Classical Pointwise
variable[iρ:bpB]
variable{P:Ideal R}{F:R}{n C G M:ℕ}{net:Net Ω (Fin 5)}
variable{E:ℚ}{tab:aeP (Dual.val M)}
local notation "B₀" => bpB.b
local notation "size" => (4000000 * (B₀:ℚ))
def Volume(x y a b:ℕ→ℕ):ℕ:=
 ∑i∈range 28893,baq (88022-∑j∈range (i+1),x j)
  (28893-∑j∈range (i+1),y j) *
  (4000000-∑j∈range (i+1),a j)*(B₀-∑j∈range (i+1),b j)
def Charge(M n:ℕ)(t:ℚ)(h:ℕ):Prop:=
 (n:ℚ)*M*92151602049024*88024*size ≤
 t*100000000*88024*92138846177904*size +
  100000000*((h:ℚ)+n*443663901883923216*size)
private theorem origin(x y a b:ℕ→ℕ)(j:ℕ):
  a9Q (a9R x y a b) 0 j=mass (⟨0,0,1,1,4000000,B₀⟩:baG) 0 j:=by
 simp[a9Q,a9R,mass,bau]
theorem vgG(x y a b:ℕ→ℕ)(t L:ℚ)
  (hl:0<L)(hn:0<(n:ℚ))
  (h0:∀j,a9Q (a9R x y a b) 28893 j=0)
  (hm:Dual.val M*L*(92151602049024*4000000*B₀) ≤
   mean (a9Q (a9R x y a b))
    (fun i j=>L*(t/n+((∑_∈range i,((1:ℕ):ℚ))/(88024*n)+(j:ℚ)/88024))) 28893):
  Charge M n t (Volume x y a b):=by
 rw[bbk _ _ (fun _=>1) _ _ _ h0
  (fun _=>bba _ (Or.inr (Or.inl (by omega))))] at hm
 have hsum: ∑i∈range 28893,((1:ℕ):ℚ)*a9Q (a9R x y a b) (i+1) 0 =
   (Volume x y a b:ℚ):=by
  simp only[Volume,Nat.cast_sum,Nat.cast_one,one_mul]
  apply sum_congr rfl
  intro i hi
  simp only[a9Q,a9R,mass,bau,Nat.mul_zero,Nat.mul_one,Nat.sub_zero,Nat.add_sub_cancel]
 let q:baG:=⟨0,0,1,1,4000000,B₀⟩
 have hv: ∑j∈range 14447,mass q 0 (j+1) =
   (443663901883923216*size:ℚ):=by
  change aAd 14447 (mass q 0)=_
  rw[bbx]
  norm_num[q,column,bbT]
  ring
 have hx:mass q 0 0=(92138846177904*size:ℚ):=by
  rw[syD]
  dsimp only[q]
  push_cast
  ring
 rw[hsum] at hm
 simp only[origin] at hm
 rw[hv,hx,mul_comm _ L,mul_assoc L] at hm
 have hh:=le_of_mul_le_mul_left hm hl
 change (M:ℚ)/100000000*_≤_ at hh
 field_simp at hh
 unfold Charge
 linarith only[hh]
variable{α:Type} [DecidableEq α]{I:Finset α}{A:α→Ideal R}
 {D:α→R}{t:α→ℚ}
theorem charge(ss:hEY net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)(hp:I.Nonempty):
  ∃f:ℕ→α,(∀i,f i∈I) ∧
  Charge M I.card (∑a∈I,t a)
   (Volume (fun k=>bbh (D (f k))) (fun k=>bbi (D (f k)))
     (fun k=>bbf (D (f k))) (fun k=>bbg (D (f k)))):=by
 have hI:(0:ℚ)<I.card:=Nat.cast_pos.mpr (card_pos.mpr hp)
 have he:(∑_∈I,((1:ℕ):ℚ))=I.card:=by simp
 have hw:0 < ∑_∈I,((1:ℕ):ℚ):=hI.trans_eq he.symm
 obtain⟨f,hf,hstep⟩:=vgH I (fun _=>1) t hw
 have ht:0≤ahk.mean I (fun _=>((1:ℕ):ℚ)) t:=
  ahk.a9P (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age baw.avW.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨hz,hm⟩:=ba5 ss hc hn f hf (w:=fun _=>1) ht hw hstep
 refine⟨f,hf,vgG _ _ _ _ _ tab.scale tab.pos hI hz ?_⟩
 simpa only[ahk.mean,he,Nat.cast_one,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] using hm
end ahk.Geo.ahm.Sea.gcS
end
end
section
/- Block upper bounds from prospect20/fifth20/FifthAxisGrid. -/
namespace ahk.Geo.ahm.Sea.gcS
open Finset
open scoped BigOperators
private def triple(d:ℕ):=d*(d+1)*(d+2)
/-- The sixfold shelf volume, with the same closed form as `RibbonSea.jets6`. -/
def ink(d w:ℕ):ℕ:=
 if 2*d≤w then triple d
 else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+triple (w-d-1)
def row(x y j:ℕ):=ink (88022-x*j) (28893-y*j)
private def count(n:ℕ)(f:ℕ→ℕ):ℕ:=Nat.rec 0 (fun j acc=>acc+f j) n
private theorem count_eq(n:ℕ)(f:ℕ→ℕ):count n f= ∑j∈range n,f j:=by
 induction n with
 | zero=>simp[count]
 | succ n ih=>rw[sum_range_succ, ←ih];rfl
theorem blocks_le(f:ℕ→ℕ)(hf:Antitone f)(p n:ℕ):
  (∑i∈range (p*n),f (i+1))≤p * ∑j∈range n,f (p*j):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.mul_succ p n,sum_range_add,sum_range_succ,Nat.mul_add]
  apply Nat.add_le_add ih
  calc
   (∑j∈range p,f (p*n+j+1))≤ ∑_j∈range p,f (p*n):=
    sum_le_sum fun j _=>hf (by omega)
   _=p*f (p*n):=by simp[nsmul_eq_mul]
def gcU(x y p:ℕ):=min (88021/x) (28892/y)/p+1
def gcV(x y p:ℕ):=p*count (gcU x y p) (fun j=>row x y (p*j))
theorem gcW{x y p:ℕ}(ha:Antitone (row x y)):
  (∑i∈range (p*gcU x y p),row x y (i+1))≤gcV x y p:=by
 simpa only[gcV,count_eq] using blocks_le (row x y) ha p (gcU x y p)
def c6T(n x y p limit:ℕ):Prop:=
 limit*88024*92138846177904 +
   100000000*(gcV x y p+n*443663901883923216) ≤
  n*11168834*92151602049024*88024
instance (n x y p limit:ℕ):Decidable (c6T n x y p limit):=by
 unfold c6T
 infer_instance
theorem gcY:c6T 2 5 1 64 5080000:=by decide+kernel
theorem gcT(y:Fin 13):c6T 1 (max 1 (26-2*(y.val+1))) (y.val+1) 64 3960000:=by
 fin_cases y<;>decide+kernel
theorem gcX(y:Fin 14):c6T 1 (max 1 (27-2*(y.val+1))) (y.val+1) 64 4020000:=by
 fin_cases y<;>decide+kernel
/-- `t` is the sum of the ages in units of 10⁻⁸. The physical argument supplies `charge`. -/
theorem lower{n x y p limit:ℕ}{t:ℚ}(h:c6T n x y p limit)
  (charge:(n:ℚ)*11168834*92151602049024*88024 ≤
   t*88024*92138846177904 +
    100000000*((gcV x y p:ℚ)+n*443663901883923216)):
  (limit:ℚ)≤t:=by
 have h':(limit:ℚ)*88024*92138846177904 +
   100000000*((gcV x y p:ℚ)+n*443663901883923216) ≤
    (n:ℚ)*11168834*92151602049024*88024:=by
  unfold c6T at h
  exact_mod_cast h
 linarith only[h',charge]
end ahk.Geo.ahm.Sea.gcS
end
section
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
open baw baw.baA baw.avW abk.Geometry MvPolynomial Module Finset Flow baE
open scoped Classical Pointwise
variable[iρ:bpB]
variable{P:Ideal R}{F:R}{n C G M x y p tick:ℕ}{net:Net Ω (Fin 5)}
variable{E t:ℚ}{tab:aeP (Dual.val M)}
local notation "B₀" => bpB.b
local notation "area" => (4000000 * (B₀:ℚ))
private theorem bbO{d e w v:ℕ}(hd:d≤e)(hw:w≤v):
  bbN d w≤bbN e v:=by
 unfold bbN
 exact(sum_le_sum (s:=range (min d w)) (fun i _=>Nat.sub_le_sub_right hd i)).trans
  (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_min hd hw)) fun _ _ _=>Nat.zero_le _)
private theorem bbE{d e w v:ℕ}(hd:d≤e)(hw:w≤v):
  baq d w≤baq e v:=by
 rw[bbD,bbD]
 apply Nat.mul_le_mul_left
 unfold jets
 exact(sum_le_sum (s:=range d) (fun i _=>
  bbO (Nat.sub_le_sub_right hd i) (Nat.sub_le_sub_right hw (2*i)))).trans
  (sum_le_sum_of_subset_of_nonneg (range_mono hd) fun _ _ _=>Nat.zero_le _)
theorem vht(x y:ℕ):Antitone (row x y):=by
 intro i j hij
 exact bbE (Nat.sub_le_sub_left (Nat.mul_le_mul_left x hij) _)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left y hij) _)
theorem row_zero(hx:0<x)(hy:0<y)(hp:0<p){i:ℕ}
  (hi:p*gcU x y p≤ i):row x y i=0:=by
 have hr:min (88021/x) (28892/y)< i:=by
  refine lt_of_lt_of_le ?_ hi
  rw[mul_comm, ←Nat.div_lt_iff_lt_mul hp]
  exact Nat.lt_succ_self _
 rcases lt_or_ge (88021/x) i with h|h
 · have h₁:=(Nat.div_lt_iff_lt_mul hx).mp h
   rw[mul_comm] at h₁
   change baq (88022-x*i) (28893-y*i)=0
   rw[show 88022-x*i=0 by omega]
   simp[baq,three]
 have h₂:28892/y< i:=by omega
 have hz:=(Nat.div_lt_iff_lt_mul hy).mp h₂
 rw[mul_comm] at hz
 change baq (88022-x*i) (28893-y*i)=0
 rw[show 28893-y*i=0 by omega]
 cases 88022-x*i<;>simp[baq,three]
theorem aOu(hx:0<x)(hy:0<y)(hp:0<p)(n:ℕ):
  (∑i∈range n,row x y (i+1))≤gcV x y p:=by
 apply le_trans _ (gcW (p:=p) (vht x y))
 by_cases h:n≤p*gcU x y p
 · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _=>Nat.zero_le _)
 set k:=p*gcU x y p
 rw[show n=k+(n-k) by omega,sum_range_add]
 have hz (i:ℕ):row x y (k+i+1)=0:=row_zero hx hy hp (show k≤k+i+1 by omega)
 simp only[hz,sum_const_zero,add_zero,le_refl]
theorem simple(χ ψ A B:ℕ→ℕ)(hx:0<x)(hy:0<y)(hp:0<p)
  (hl:∀i,x≤χ i)(hr:∀i,y≤ψ i):
  Volume χ ψ A B≤gcV x y p*4000000*B₀:=by
 unfold Volume
 apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (aOu hx hy hp 28893)))
 rw[sum_mul,sum_mul]
 apply sum_le_sum
 intro i hi
 have hX:x*(i+1)≤ ∑j∈range (i+1),χ j:=by
  simpa[mul_comm] using sum_le_sum (s:=range (i+1)) (f:=fun _=>x) (g:=χ) (fun j _=>hl j)
 have hY:y*(i+1)≤ ∑j∈range (i+1),ψ j:=by
  simpa[mul_comm] using sum_le_sum (s:=range (i+1)) (f:=fun _=>y) (g:=ψ) (fun j _=>hr j)
 exact Nat.mul_le_mul (Nat.mul_le_mul (bbE (Nat.sub_le_sub_left hX _)
  (Nat.sub_le_sub_left hY _)) (Nat.sub_le ..)) (Nat.sub_le ..)
theorem Charge.vhr{h:ℕ}(hc:Charge M n t h)
  (hM:11168834≤M)(he:c6T n x y p tick)
  (hu:h≤gcV x y p*4000000*B₀):
  (tick:ℚ)/100000000≤t:=by
 have hb:0<(B₀:ℚ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) bpB.range.1)
 have hm:(n:ℚ)*11168834*92151602049024*88024*area ≤
   (n:ℚ)*M*92151602049024*88024*area:=by
  gcongr
  exact_mod_cast hM
 have hq:(h:ℚ)≤(gcV x y p:ℚ)*4000000*B₀:=by exact_mod_cast hu
 rw[div_le_iff₀ (by norm_num:(0:ℚ)<100000000),mul_comm t]
 apply lower he
 apply le_of_mul_le_mul_right _ (show 0<area by positivity)
 unfold Charge at hc
 linarith only[hm,hq,hc]
variable{α:Type} [DecidableEq α]{I:Finset α}{A:α→Ideal R}
 {D:α→R}{T:α→ℚ}
theorem vhs(ss:hEY net G C E tab)(hM:11168834≤M)
  (hc:∀a∈I,bax net C (A a) (D a) (T a))
  (hn:Set.InjOn A I)(hi:I.Nonempty)
  (hx:0<x)(hy:0<y)(hp:0<p)
  (hl:∀a∈I,x≤bbh (D a))(hr:∀a∈I,y≤bbi (D a))
  (he:c6T I.card x y p tick):
  (tick:ℚ)/100000000≤ ∑a∈I,T a:=by
 obtain⟨f,hf,h⟩:=charge ss hc hn hi
 exact h.vhr hM he (simple _ _ _ _ hx hy hp
  (fun i=>hl _ (hf i)) (fun i=>hr _ (hf i)))
end ahk.Geo.ahm.Sea.gcS
end
end
section
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
open baw baw.baA baw.avW abk.Geometry MvPolynomial Module Finset Flow baE
open scoped Classical Pointwise
variable[iρ:bpB]
variable{P P':Ideal R}{F F':R}{C G M x y p tick:ℕ}{net:Net Ω (Fin 5)}
variable{E t t':ℚ}{tab:aeP (Dual.val M)}
theorem pair(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:bax net C P F t)(h':bax net C P' F' t')
  (hne:P≠P')(hx:5≤bbh F)(hx':5≤bbh F'):
  5080000/100000000≤t+t':=by
 let J:Finset Bool:={false,true}
 let A:Bool→Ideal R:=fun z=>if z then P' else P
 let D:Bool→R:=fun z=>if z then F' else F
 let T:Bool→ℚ:=fun z=>if z then t' else t
 have hc:∀z∈J,bax net C (A z) (D z) (T z):=by
  intro z _
  cases z
  · exact h
  · exact h'
 have hn:Set.InjOn A J:=by
  intro u _ v _ hv
  cases u<;>cases v<;>try rfl
  · exact(hne hv).elim
  · exact(hne hv.symm).elim
 have hl:∀z∈J,5≤bbh (D z):=by
  intro z _
  cases z
  · exact hx
  · exact hx'
 have hg:=vhs ss hM hc hn (show J.Nonempty from ⟨false,by decide⟩)
   (x:=5) (y:=1) (p:=64) (tick:=5080000) (by decide) (by decide) (by decide)
   hl (fun z hz=>(hc z hz).pos) (by rw[show J.card=2 by decide];exact gcY)
 simpa[J,T] using hg
theorem single(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:bax net C P F t)
  (hx:0<x)(hy:0<y)(hp:0<p)
  (hl:x≤bbh F)(hr:y≤bbi F)
  (he:c6T 1 x y p tick):(tick:ℚ)/100000000≤t:=by
 have hc:∀z∈({()}:Finset Unit),bax net C P F t:=fun _ _=>h
 have hh:=vhs (A:=fun _=>P) (D:=fun _=>F) (T:=fun _=>t)
  ss hM hc (fun _ _ _ _ _=>Subsingleton.elim ..) (singleton_nonempty _)
  hx hy hp (fun _ _=>hl) (fun _ _=>hr) (tick:=tick) (by simpa using he)
 simpa using hh
theorem bax.xy(h:bax net C P F t):bbi F≤bbh F:=by
 apply degreeOf_le_iff.mpr
 intro m hm
 have hm':=Finset.le_sup (f:=fsQ slots) hm
 change m 0+m 1+m 2≤bbh F at hm'
 omega
theorem n8L(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:bax net C P F t)(hs:26≤bbh F+2*bbi F):
  3960000/100000000≤t:=by
 let i:Fin 13:=⟨min 12 (bbi F-1),by omega⟩
 have hy:=h.pos
 have hx:=h.xy
 have hl:max 1 (26-2*(i.val+1))≤bbh F:=by dsimp[i];omega
 have hr:i.val+1≤bbi F:=by dsimp[i];omega
 simpa only[Nat.cast_ofNat] using single ss hM h (by omega) (by omega) (by decide) hl hr (gcT i)
theorem aCv(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:bax net C P F t)(hs:27≤bbh F+2*bbi F):
  4020000/100000000≤t:=by
 let i:Fin 14:=⟨min 13 (bbi F-1),by omega⟩
 have hy:=h.pos
 have hx:=h.xy
 have hl:max 1 (27-2*(i.val+1))≤bbh F:=by dsimp[i];omega
 have hr:i.val+1≤bbi F:=by dsimp[i];omega
 simpa only[Nat.cast_ofNat] using single ss hM h (by omega) (by omega) (by decide) hl hr (gcX i)
end ahk.Geo.ahm.Sea.gcS
end
end
section
/- Early-axis selection, from prospect20/fifth20/FifthAxisQuota. -/
namespace ahk.Geo.ahm.Sea.gcS
open Finset
variable{ι:Type*}
/-- The early parent is unique whenever the sum of two parent ages is large enough. -/
theorem gc0{I:Finset ι}{eligible:ι→ Prop} [DecidablePred eligible]
  {t:ι→ℚ}{cut pair:ℚ}(hcut:2*cut<pair)
  (hp:∀a∈I,eligible a→ ∀b∈I,eligible b→a≠b→pair≤t a+t b):
  (I.filter fun a=>eligible a∧t a≤cut).card≤1:=by
 apply Finset.card_le_one.mpr
 intro a ha b hb
 obtain⟨haI,haE,haT⟩:=mem_filter.mp ha
 obtain⟨hbI,hbE,hbT⟩:=mem_filter.mp hb
 by_contra hne
 have h:=hp a haI haE b hbI hbE hne
 linarith only[haT,hbT,h,hcut]
/-- With one early parent, every other eligible parent has the complementary age. -/
theorem gcZ{I:Finset ι}{eligible:ι→ Prop}{t:ι→ℚ}{cut pair:ℚ}
  (hp:∀a∈I,eligible a→ ∀b∈I,eligible b→a≠b→pair≤t a+t b):
  (∀b∈I,eligible b→cut<t b) ∨
   ∃a∈I,eligible a∧t a≤cut ∧
    ∀b∈I,eligible b→a≠b→pair-cut≤t b:=by
 classical
 by_cases h:∃a∈I,eligible a∧t a≤cut
 · obtain⟨a,haI,haE,haT⟩:=h
   refine Or.inr ⟨a,haI,haE,haT, ?_⟩
   intro b hbI hbE hne
   have hsum:=hp a haI haE b hbI hbE hne
   linarith only[hsum,haT]
 · exact Or.inl fun b hbI hbE=>lt_of_not_ge fun hbT=>h ⟨b,hbI,hbE,hbT⟩
/-- A family capped in its entirety contributes at most one normalized unit. -/
theorem gc1{I:Finset ι}{active:ι→ Prop} [DecidablePred active]
  {aas fee coeff:ι→ℚ}(cap:(I.filter active).card≤1)
  (hN:∀a∈I,0≤aas a)
  (hfee:∀a∈I,active a→0<fee a∧aas a≤fee a)
  (hcoeff:∀a∈I,active a→coeff a≤1/fee a)
  (hzero:∀a∈I, ¬ active a→coeff a=0):
  ∑a∈I,coeff a*aas a≤1:=by
 calc
  ∑a∈I,coeff a*aas a≤ ∑a∈I,if active a then (1:ℚ) else 0:=by
   apply sum_le_sum
   intro a ha
   by_cases hg:active a
   · obtain⟨hp,hn⟩:=hfee a ha hg
     rw[ite_eq_left hg]
     refine(mul_le_mul_of_nonneg_right (hcoeff a ha hg) (hN a ha)).trans ?_
     rw[div_mul_eq_mul_div,one_mul]
     exact(div_le_one hp).mpr hn
   · rw[hzero a ha hg,zero_mul,ite_eq_right hg]
  _=((I.filter active).card:ℚ):=by
   simp only[Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  _≤1:=by exact_mod_cast cap
end ahk.Geo.ahm.Sea.gcS
end
section
noncomputable section
namespace ahk.Geo.ahm.Sea.gcS
open baw baw.baA baw.avW abk.Geometry MvPolynomial Module Finset Flow baE
open ahk.Certificate.a9e ahk.Certificate.a9e.Section
open scoped Classical Pointwise
variable[iρ:bpB]
variable{P P':Ideal R}{F:R}{H:Raw}{C G M d:ℕ}{net:Net Ω (Fin 5)}
variable{E:ℚ}{tab:aeP (Dual.val M)}
variable{i:Bin}
theorem ssC(i:Bin)(net:Net Ω (Fin 5))(C:ℕ)
  (hp:Parent P true)(q:baC P F d)(v:bay P F H)
  (hy:0<bbi F):bax net C P F (hE5 i net C P):=by
 have hd:=q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy) v.graph.law v.graph.akE
 have hn:P≠ ⊥ := by
  intro h
  have hf:=q.mem
  rw[h] at hf
  exact q.prime.ne_zero hf
 subst d
 refine⟨hp,q,⟨H,v⟩,hy,?_⟩
 rw[hE5,if_neg hn]
 exact le_max_right _ _
def kRo(P:Ideal R):Prop:=
 Parent P true∧ ∃(F:R) (H:Raw) (d:ℕ),
  baC P F d∧bay P F H∧0<bbi F∧5≤bbh F
theorem kRo.atTime(h:kRo P)(i:Bin)(net:Net Ω (Fin 5))(C:ℕ):
  ∃F,bax net C P F (hE5 i net C P)∧5≤bbh F:=by
 obtain⟨hp,F,H,d,hq,hv,hy,hx⟩:=h
 exact⟨F,ssC i net C hp hq hv hy,hx⟩
theorem vgJ(ss:hEY net G C E tab)(hM:11168834≤M)
  (i:Bin)(h:kRo P)(h':kRo P')(hne:P≠P'):
  5080000/100000000≤hE5 i net C P+hE5 i net C P':=by
 obtain⟨_,hp,hx⟩:=h.atTime i net C
 obtain⟨_,hq,hy⟩:=h'.atTime i net C
 exact pair ss hM hp hq hne hx hy
variable{I:Finset (Ideal R)}{valid:Ideal R→ Prop}
theorem kR4(ss:hEY net G C E tab)(hM:11168834≤M)
  (i:Bin)(he:∀P∈I,valid P→kRo P):
  (∀P∈I,valid P→1370000/100000000<hE5 i net C P) ∨
  ∃P∈I,valid P∧hE5 i net C P≤1370000/100000000 ∧
   ∀Q∈I,valid Q→ P≠Q→3710000/100000000≤hE5 i net C Q:=by
 have h:=gcZ (I:=I) (eligible:=valid) (t:=hE5 i net C)
  (cut:=1370000/100000000) (pair:=5080000/100000000)
  (fun P hp h Q hq k=>vgJ ss hM i (he P hp h) (he Q hq k))
 rw[show(5080000:ℚ)/100000000-1370000/100000000=3710000/100000000 by norm_num] at h
 exact h
theorem vgK(ss:hEY net G C E tab)(hM:11168834≤M)
  (i:Bin)[DecidablePred valid](he:∀P∈I,valid P→kRo P):
  (I.filter fun P=>valid P∧hE5 i net C P≤1370000/100000000).card≤1:=
 gc0 (I:=I) (eligible:=valid) (t:=hE5 i net C)
  (cut:=1370000/100000000) (pair:=5080000/100000000) (by norm_num)
  (fun P hp h Q hq k=>vgJ ss hM i (he P hp h) (he Q hq k))
end ahk.Geo.ahm.Sea.gcS
end
end
