-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart065
import ProximityPrize.SubmissionLower.LegacyPart111
import ProximityPrize.SubmissionLower.LegacyPart173
import Mathlib.Algebra.EuclideanDomain.Basic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace mAa
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open ge2 ge3 gfm gfn ge0 gfq gfs
open geU dRo.dTh
section ZeroVertDiffStructure
variable{L K:Type*} [Field L][IsAlgClosed L][Field K][Algebra L K]
 [Algebra (k74 L) K][IsScalarTower L (k74 L) K]
 [FiniteDimensional (k74 L) K][Algebra.IsSeparable (k74 L) K]
def mz9(L K:Type*)[Field L][Field K][Algebra L K][Algebra (k74 L) K]:Type _:=
 lx8 (RatFunc L) (ge5 L K)
namespace mz9
variable(L K:Type*)[Field L][Field K][Algebra L K][Algebra (k74 L) K]
instance instField:Field (mz9 L K):=
 inferInstanceAs (Field (lx8 (RatFunc L) (ge5 L K)))
instance k8u:Algebra (RatFunc L) (mz9 L K):=
 inferInstanceAs (Algebra (RatFunc L) (lx8 (RatFunc L) (ge5 L K)))
instance mzG:Algebra L (mz9 L K):=
 ((algebraMap (RatFunc L) (mz9 L K)).comp (algebraMap L (RatFunc L))).toAlgebra
instance mAK:IsScalarTower L (RatFunc L) (mz9 L K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance lgB:Algebra L[X] (mz9 L K):=
 ((algebraMap (RatFunc L) (mz9 L K)).comp (algebraMap L[X] (RatFunc L))).toAlgebra
instance mzN:IsScalarTower L[X] (RatFunc L) (mz9 L K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance mAJ:IsScalarTower L L[X] (mz9 L K):=
 IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap (RatFunc L) (mz9 L K) (algebraMap L (RatFunc L) c) =
   algebraMap (RatFunc L) (mz9 L K) (algebraMap L[X] (RatFunc L) (algebraMap L L[X] c))
  rw[←IsScalarTower.algebraMap_apply L L[X] (RatFunc L)]
instance lgz:Algebra (k1y L) (mz9 L K):=
 ((algebraMap (RatFunc L) (mz9 L K)).comp (algebraMap (k1y L) (RatFunc L))).toAlgebra
instance mzL:IsScalarTower (k1y L) (RatFunc L) (mz9 L K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance mAI:IsScalarTower L (k1y L) (mz9 L K):=
 IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap (RatFunc L) (mz9 L K) (algebraMap L (RatFunc L) c) =
   algebraMap (RatFunc L) (mz9 L K) (algebraMap (k1y L) (RatFunc L) (algebraMap L (k1y L) c))
  rw[←IsScalarTower.algebraMap_apply L (k1y L) (RatFunc L)]
instance instFiniteDimensional [FiniteDimensional (k74 L) K]:
  FiniteDimensional (RatFunc L) (mz9 L K):=
 lx4.lye (RatFunc L) (ge5 L K)
lemma mAh[FiniteDimensional (k74 L) K][Algebra.IsSeparable (k74 L) K]:
  Module.finrank (RatFunc L) (mz9 L K)≤Module.finrank (k74 L) K:=by
 have hmul:=lx4.lyg (RatFunc L) (ge5 L K)
 have hpos:1≤Module.finrank (RatFunc (lx8 (RatFunc L) (ge5 L K)))
   (lx4 (RatFunc L) (ge5 L K)):=Module.finrank_pos
 have hfz:Module.finrank (RatFunc (RatFunc L)) (ge5 L K)=Module.finrank (k74 L) K:=by
  change Module.finrank (k74 L) (gfr L K)=Module.finrank (k74 L) K
  exact(gfr.finrank_eq L K).2
 change Module.finrank (RatFunc L) (lx8 (RatFunc L) (ge5 L K))≤_
 nlinarith
lemma mAL[FiniteDimensional (k74 L) K][Algebra.IsSeparable (k74 L) K]
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L):
  Algebra.IsSeparable (RatFunc L) (mz9 L K):=by
 have hchar:ringChar (RatFunc L)=ringChar L:=ge4.lg8 L
 refine gfs.k3o ?_
 rw[hchar]
 rcases htame with h0 | hlt
 · exact Or.inl h0
 · exact Or.inr (lt_of_le_of_lt (mAh L K) hlt)
end mz9
private def mAg:ge5 L K ≃+* ge4 L K:=
 RingEquiv.refl K
private def mAM
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0):
  RatFunc (mz9 L K) ≃+* ge4 L K:=by
 have htameZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge5 L K)<ringChar (RatFunc L):=by
  rw[ge4.lg8 L]
  change ringChar L=0∨Module.finrank (k74 L) (gfr L K)<ringChar L
  rwa[(gfr.finrank_eq L K).2]
 have hfin1:Module.finrank (RatFunc (lx8 (RatFunc L) (ge5 L K)))
   (lx4 (RatFunc L) (ge5 L K))=1:=
  lx4.lyf (RatFunc L) (ge5 L K) htameZ hG0
 let f:RatFunc (mz9 L K) →+* ge4 L K:=
  (mAg (L:=L) (K:=K)).toRingHom.comp
   (lyH (RatFunc L) (ge5 L K)).toRingHom
 have hf_inj:Function.Injective f:=f.injective
 have hf_surj:Function.Surjective f:=by
  intro y
  let ψ:=Algebra.linearMap (RatFunc (lx8 (RatFunc L) (ge5 L K)))
   (lx4 (RatFunc L) (ge5 L K))
  have hψ_inj:Function.Injective ψ:=
   (algebraMap (RatFunc (lx8 (RatFunc L) (ge5 L K)))
    (lx4 (RatFunc L) (ge5 L K))).injective
  have hψ_surj:Function.Surjective ψ:=by
   have h:=LinearMap.finrank_range_add_finrank_ker ψ
   rw[LinearMap.ker_eq_bot.mpr hψ_inj,finrank_bot,add_zero,Module.finrank_self] at h
   have htop:LinearMap.range ψ= ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw[h,hfin1])
   exact LinearMap.range_eq_top.mp htop
  obtain⟨r,hr⟩:=hψ_surj (y:lx4 (RatFunc L) (ge5 L K))
  exact⟨r,hr⟩
 exact RingEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAQ
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0):
  mAM htame hG0 RatFunc.X =
   algebraMap (RatFunc L) (ge4 L K) (RatFunc.X:RatFunc L):=by
 change (lyH (RatFunc L) (ge5 L K) RatFunc.X:K) =
  algebraMap (k74 L) K (k74.X0 L)
 rw[lyI]
 change algebraMap (k74 L) (gfr L K) (k74.z0 L)=algebraMap (k74 L) K (k74.X0 L)
 exact gfr.lgk L K
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAO
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (r:RatFunc L):
  mAM htame hG0 (RatFunc.C (algebraMap (RatFunc L) (mz9 L K) r)) =
   algebraMap (RatFunc L) (ge5 L K) r:=by
 change (lyH (RatFunc L) (ge5 L K)
  (algebraMap (lx8 (RatFunc L) (ge5 L K))
   (RatFunc (lx8 (RatFunc L) (ge5 L K)))
   (algebraMap (RatFunc L) (lx8 (RatFunc L) (ge5 L K)) r)):K)=_
 rw[(lyH (RatFunc L) (ge5 L K)).commutes]
 rfl
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAP
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0):
  mAM htame hG0
    (RatFunc.C (algebraMap (RatFunc L) (mz9 L K) (RatFunc.X:RatFunc L))) =
   algebraMap (RatFunc (RatFunc L)) (ge4 L K) (RatFunc.X:RatFunc (RatFunc L)):=by
 rw[mAO]
 change algebraMap (k74 L) (gfr L K) (k74.X0 L)=algebraMap (k74 L) K (k74.z0 L)
 exact gfr.lgh L K
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAN
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (c:L):
  mAM htame hG0 (RatFunc.C (algebraMap L (mz9 L K) c)) =
   algebraMap (RatFunc L) (ge4 L K) (RatFunc.C c):=by
 have h1:algebraMap L (mz9 L K) c =
   algebraMap (RatFunc L) (mz9 L K) (RatFunc.C c):=rfl
 rw[h1,mAO]
 change algebraMap (k74 L) (gfr L K) (algebraMap L (k74 L) c) =
  algebraMap (k74 L) K (algebraMap L (k74 L) c)
 change algebraMap (k74 L) K ((lg9 L) (algebraMap L (k74 L) c))=_
 rw[(lg9 L).commutes c]
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAR
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (p:L[X]):
  mAM htame hG0
    (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K))
     (p.map (algebraMap L (mz9 L K)))) =
   algebraMap (RatFunc L) (ge4 L K) (algebraMap L[X] (RatFunc L) p):=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>simp only[Polynomial.map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
   RatFunc.algebraMap_C,RatFunc.algebraMap_X,
   mAN,mAQ]
private lemma mAT{R ι:Type*} [Ring R]
  (v:Valuation R (WithZero (Multiplicative ℤ)))(s:Finset ι)(f:ι→R):
  v (∑i∈s,f i)≤ s.sup fun i=>v (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a t ha ih=>
  rw[Finset.sum_insert ha,Finset.sup_insert]
  exact(v.map_add _ _).trans (max_le_max le_rfl ih)
private lemma mAX{a:WithZero (Multiplicative ℤ)}
  (ha0:a≠0)(ha:a<1):1<a⁻¹:=by
 rw[←WithZero.exp_log ha0] at ha ⊢
 rw[←WithZero.exp_zero,WithZero.exp_lt_exp] at ha
 rw[←WithZero.exp_neg, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
private lemma mAV{a b:WithZero (Multiplicative ℤ)}(hb0:b≠0):
  a/b≤1↔a≤b:=by
 rcases eq_or_ne a 0 with rfl | ha0
 · simp
 · rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0,div_eq_mul_inv,
    ←WithZero.exp_neg, ←WithZero.exp_add, ←WithZero.exp_zero,
    WithZero.exp_le_exp,WithZero.exp_le_exp]
   omega
private lemma mAW{a b:WithZero (Multiplicative ℤ)}(hb0:b≠0):
  a/b<1↔a<b:=by
 rcases eq_or_ne a 0 with rfl | ha0
 · simp[WithZero.pos_iff_ne_zero.mpr hb0]
 · rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0,div_eq_mul_inv,
    ←WithZero.exp_neg, ←WithZero.exp_add, ←WithZero.exp_zero,
    WithZero.exp_lt_exp,WithZero.exp_lt_exp]
   omega
private lemma mAY{a b c d:WithZero (Multiplicative ℤ)}
  (hab:a<b)(hcd:c≤d)(hd0:d≠0):a*c<b*d:=by
 have hb0:b≠0:=ne_of_gt (lt_of_le_of_lt bot_le hab)
 rcases eq_or_ne a 0 with rfl | ha0
 · rw[zero_mul];exact mul_pos (WithZero.pos_iff_ne_zero.mpr hb0) (WithZero.pos_iff_ne_zero.mpr hd0)
 rcases eq_or_ne c 0 with rfl | hc0
 · rw[mul_zero];exact mul_pos (WithZero.pos_iff_ne_zero.mpr hb0) (WithZero.pos_iff_ne_zero.mpr hd0)
 rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0,WithZero.exp_lt_exp] at hab
 rw[←WithZero.exp_log hc0, ←WithZero.exp_log hd0,WithZero.exp_le_exp] at hcd
 rw[←WithZero.exp_log ha0, ←WithZero.exp_log hb0, ←WithZero.exp_log hc0, ←WithZero.exp_log hd0,
  ←WithZero.exp_add, ←WithZero.exp_add,WithZero.exp_lt_exp]
 omega
private lemma mAS{E:Type*} [Field E]{c:E}(hc:c≠0):
  (RatFunc.C c:RatFunc E)≠0:=by
 rw[←RatFunc.algebraMap_C]
 exact(map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr
  (Polynomial.C_ne_zero.mpr hc)
section GaussValuation
variable{F':Type*} [Field F'][Algebra L F']
 [Algebra (RatFunc L) F'][IsScalarTower L (RatFunc L) F']
 [Algebra L[X] F'][IsScalarTower L[X] (RatFunc L) F'][IsScalarTower L L[X] F']
 [Algebra (k1y L) F'][IsScalarTower (k1y L) (RatFunc L) F']
 [IsScalarTower L (k1y L) F']
 [FiniteDimensional (RatFunc L) F'][Algebra.IsSeparable (RatFunc L) F']
def mAo(w:Place L F')(f:Polynomial F'):WithZero (Multiplicative ℤ):=
 f.support.sup fun j=>Place.val L F' w (f.coeff j)
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAD(w:Place L F'):mAo w 0=0:=by
 simp[mAo]
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAb(w:Place L F')(f:Polynomial F')(j:ℕ):
  Place.val L F' w (f.coeff j)≤ mAo w f:=by
 by_cases hj:j∈f.support
 · exact Finset.le_sup (f:=fun i=>Place.val L F' w (f.coeff i)) hj
 · rw[Polynomial.notMem_support_iff.mp hj,map_zero];exact bot_le
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAx(w:Place L F')(f:Polynomial F')(γ:WithZero (Multiplicative ℤ)):
  mAo w f≤γ↔ ∀j:ℕ,Place.val L F' w (f.coeff j)≤γ:=by
 constructor
 · intro h j;exact le_trans (mAb w f j) h
 · intro h;exact Finset.sup_le fun j _=>h j
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAu(w:Place L F')(f:Polynomial F'):
  mAo w f=0↔f=0:=by
 constructor
 · intro h
   ext j
   have hle:Place.val L F' w (f.coeff j)≤0:=h ▸ mAb w f j
   exact(Valuation.zero_iff _).mp (le_antisymm hle bot_le)
 · rintro rfl;exact mAD w
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAs(w:Place L F')(c:F'):
  mAo w (Polynomial.C c)=Place.val L F' w c:=by
 apply le_antisymm
 · rw[mAx]
   intro j
   rw[Polynomial.coeff_C]
   split_ifs with h
   · exact le_rfl
   · rw[map_zero];exact bot_le
 · simpa using mAb w (Polynomial.C c) 0
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAB(w:Place L F'):mAo w 1=1:=by
 rw[←Polynomial.C_1,mAs,map_one]
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAt(w:Place L F')(f g:Polynomial F'):
  mAo w (f+g)≤ max (mAo w f) (mAo w g):=by
 rw[mAx]
 intro j
 rw[Polynomial.coeff_add]
 exact(Valuation.map_add (Place.val L F' w) _ _).trans
  (max_le_max (mAb w f j) (mAb w g j))
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAA(w:Place L F')(f:Polynomial F'):
  mAo w (-f)=mAo w f:=by
 apply le_antisymm<;>(rw[mAx];intro j)
 · rw[Polynomial.coeff_neg,Valuation.map_neg];exact mAb w f j
 · have h:=mAb w (-f) j
   rwa[Polynomial.coeff_neg,Valuation.map_neg] at h
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAC(w:Place L F')(f g:Polynomial F'):
  mAo w (f-g)≤ max (mAo w f) (mAo w g):=by
 rw[sub_eq_add_neg, ←mAA w g];exact mAt w f (-g)
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAw(w:Place L F'){f:Polynomial F'}(hf:f≠0):
  ∃i₀:ℕ,Place.val L F' w (f.coeff i₀)=mAo w f ∧
   ∀i< i₀,Place.val L F' w (f.coeff i)< mAo w f:=by
 have hne:f.support.Nonempty:=Polynomial.support_nonempty.mpr hf
 obtain⟨j₀,hj₀_mem,hj₀_eq⟩:=Finset.exists_mem_eq_sup f.support hne
  (fun j=>Place.val L F' w (f.coeff j))
 have hex:∃n:ℕ,Place.val L F' w (f.coeff n)=mAo w f:=⟨j₀,hj₀_eq.symm⟩
 refine⟨Nat.find hex,Nat.find_spec hex,fun i hi=> ?_⟩
 exact lt_of_le_of_ne (mAb w f i) (Nat.find_min hex hi)
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAz(w:Place L F')(f g:Polynomial F'):
  mAo w (f*g)=mAo w f*mAo w g:=by
 rcases eq_or_ne f 0 with rfl | hf0
 · simp[mAD]
 rcases eq_or_ne g 0 with rfl | hg0
 · simp[mAD]
 apply le_antisymm
 · rw[mAx]
   intro k
   rw[Polynomial.coeff_mul]
   refine(mAT (Place.val L F' w) _ _).trans ?_
   refine Finset.sup_le fun ab _=> ?_
   rw[map_mul]
   exact mul_le_mul' (mAb w f ab.1) (mAb w g ab.2)
 · obtain⟨i₀,hi₀_eq,hi₀_min⟩:=mAw w hf0
   obtain⟨j₀,hj₀_eq,hj₀_min⟩:=mAw w hg0
   let S:=Finset.antidiagonal (i₀+j₀)
   have hmem:(i₀,j₀)∈S:=Finset.mem_antidiagonal.mpr rfl
   have hsplit:(f*g).coeff (i₀+j₀) =
     f.coeff i₀*g.coeff j₀ + ∑ab∈S.erase (i₀,j₀),f.coeff ab.1*g.coeff ab.2:=by
    rw[Polynomial.coeff_mul,Finset.add_sum_erase S (fun ab=>f.coeff ab.1*g.coeff ab.2) hmem]
   have hmain_pos:0<Place.val L F' w (f.coeff i₀*g.coeff j₀):=by
    rw[map_mul,hi₀_eq,hj₀_eq]
    exact mul_pos (WithZero.pos_iff_ne_zero.mpr (mt (mAu w f).mp hf0))
     (WithZero.pos_iff_ne_zero.mpr (mt (mAu w g).mp hg0))
   have hrest_lt:Place.val L F' w (∑ab∈S.erase (i₀,j₀),f.coeff ab.1*g.coeff ab.2) <
     Place.val L F' w (f.coeff i₀*g.coeff j₀):=by
    refine lt_of_le_of_lt (mAT (Place.val L F' w) _ _) ?_
    rw[Finset.sup_lt_iff hmain_pos]
    intro ab hab
    obtain⟨hne,hsum⟩:=Finset.mem_erase.mp hab
    rw[Finset.mem_antidiagonal] at hsum
    rw[map_mul,map_mul,hi₀_eq,hj₀_eq]
    have hgt:ab.1< i₀∨ab.2<j₀:=by
     by_contra hnot;push Not at hnot
     exact hne (Prod.ext (by omega) (by omega))
    rcases hgt with hlt | hlt
    · exact mAY (hi₀_min ab.1 hlt) (mAb w g ab.2)
       (mt (mAu w g).mp hg0)
    · rw[mul_comm (Place.val L F' w (f.coeff ab.1)),mul_comm (mAo w f)]
      exact mAY (hj₀_min ab.2 hlt) (mAb w f ab.1)
       (mt (mAu w f).mp hf0)
   have hcoeff_eq:Place.val L F' w ((f*g).coeff (i₀+j₀))=mAo w f*mAo w g:=by
    rw[hsplit,Valuation.map_add_of_distinct_val (Place.val L F' w) (ne_of_gt hrest_lt),
     max_eq_left (le_of_lt hrest_lt),map_mul,hi₀_eq,hj₀_eq]
   rw[←hcoeff_eq]
   exact mAb w (f*g) (i₀+j₀)
def mAE(w:Place L F'):Valuation (Polynomial F') (WithZero (Multiplicative ℤ)) where
 toFun:=mAo w
 map_zero':=mAD w
 map_one':=mAB w
 map_mul':=mAz w
 map_add_le_max':=mAt w
def mAF(w:Place L F'):Valuation (RatFunc F') (WithZero (Multiplicative ℤ)):=
 (mAE w).extendToLocalization
  (fun s hs=>by
   change mAo w s≠0
   exact mt (mAu w s).mp (nonZeroDivisors.ne_zero hs))
  (RatFunc F')
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAH(w:Place L F')(f:Polynomial F'):
  mAF w (algebraMap (Polynomial F') (RatFunc F') f)=mAo w f:=
 Valuation.extendToLocalization_apply_map_apply _ _ _ f
omit [IsAlgClosed L] [Algebra L F'] [IsScalarTower L (RatFunc L) F']
 [IsScalarTower L L[X] F'][IsScalarTower L (k1y L) F'] in
private lemma mAG(w:Place L F')(c:F'):
  mAF w (RatFunc.C c)=Place.val L F' w c:=by
 rw[←RatFunc.algebraMap_C,mAH,mAs]
omit [IsAlgClosed L] in
private lemma mAy(w:Place L F'){p:L[X]}(hp:p≠0):
  mAo w (p.map (algebraMap L F'))=1:=by
 apply le_antisymm
 · rw[mAx]
   intro j
   rw[Polynomial.coeff_map]
   rcases eq_or_ne (p.coeff j) 0 with h0 | hne
   · rw[h0,map_zero,map_zero];exact bot_le
   · rw[Place.k4h L F' w hne]
 · obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr hp
   have hcoeff_ne:p.coeff j≠0:=Polynomial.mem_support_iff.mp hj
   have hle:=mAb w (p.map (algebraMap L F')) j
   rwa[Polynomial.coeff_map,Place.k4h L F' w hcoeff_ne] at hle
omit [IsAlgClosed L] in
private lemma mAv(w:Place L F')(f:Polynomial F')(x₀:L):
  Place.val L F' w (f.eval (algebraMap L F' x₀))≤ mAo w f:=by
 rw[Polynomial.eval_eq_sum_range]
 refine(mAT (Place.val L F' w) _ _).trans ?_
 refine Finset.sup_le fun j _=> ?_
 rw[map_mul,map_pow]
 have hx_le:Place.val L F' w (algebraMap L F' x₀)≤1:=by
  rcases eq_or_ne x₀ 0 with rfl | hx0
  · rw[map_zero,map_zero];exact bot_le
  · rw[Place.k4h L F' w hx0]
 have hpow_le:Place.val L F' w (algebraMap L F' x₀)^j≤1:=pow_le_one' hx_le j
 exact(mul_le_mul' (mAb w f j) hpow_le).trans (by rw[mul_one])
private lemma mAd(w:Place L F'){c:F'}(hc:Place.val L F' w c≤1):
  ∃a:L,Place.val L F' w (c-algebraMap L F' a)<1:=by
 cases w with
 | inl v=>
  have hdeg1:Place.deg L F' (Sum.inl v)=1:=Place.k1T L F' (Sum.inl v)
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (gfb L F' ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional L (gfb L F' ⧸ v.asIdeal):=Place.k2n L F' (Sum.inl v)
  have hsurj:Function.Surjective (algebraMap L (gfb L F' ⧸ v.asIdeal)):=by
   have h:=LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap L (gfb L F' ⧸ v.asIdeal))
   rw[LinearMap.ker_eq_bot.mpr (algebraMap L _).injective,finrank_bot,add_zero,Module.finrank_self] at h
   have htop:LinearMap.range (Algebra.linearMap L (gfb L F' ⧸ v.asIdeal))= ⊤ :=
    Submodule.eq_top_of_finrank_eq (by change _=Place.deg L F' (Sum.inl v);rw[h,hdeg1])
   exact LinearMap.range_eq_top.mp htop
  obtain⟨num,den,hden_not,hc_eq⟩:=gfs.liE v hc
  have hden_q0:Ideal.Quotient.mk v.asIdeal den≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not
  obtain⟨a,ha⟩:=hsurj (Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den)
  refine⟨a, ?_⟩
  have hmul_eq:Ideal.Quotient.mk v.asIdeal (num-algebraMap L (gfb L F') a*den)=0:=by
   rw[map_sub,map_mul]
   have ha':Ideal.Quotient.mk v.asIdeal (algebraMap L (gfb L F') a) =
     Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den:=ha
   rw[ha',div_mul_cancel₀ _ hden_q0,sub_self]
  have hmem:num-algebraMap L (gfb L F') a*den∈v.asIdeal:=
   Ideal.Quotient.eq_zero_iff_mem.mp hmul_eq
  have hden0:algebraMap (gfb L F') F' den≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective (gfb L F') F')).mpr
    (fun h0=>hden_not (by rw[h0];exact v.asIdeal.zero_mem))
  have hden_val:v.valuation F' (algebraMap (gfb L F') F' den)=1:=by
   rw[IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   apply le_antisymm (v.intValuation_le_one den)
   by_contra hlt;push Not at hlt
   exact hden_not ((v.intValuation_lt_one_iff_mem den).mp hlt)
  have hrew:c-algebraMap L F' a =
    algebraMap (gfb L F') F' (num-algebraMap L (gfb L F') a*den) /
     algebraMap (gfb L F') F' den:=by
   rw[hc_eq,map_sub,map_mul, ←IsScalarTower.algebraMap_apply L (gfb L F') F']
   field_simp [hden0]
  change v.valuation F' (c-algebraMap L F' a)<1
  rw[hrew,map_div₀,hden_val,div_one,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
   IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact hmem
 | inr v=>
  have hdeg1:Place.deg L F' (Sum.inr v)=1:=Place.k1T L F' (Sum.inr v)
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (k1A L F' ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional L (k1A L F' ⧸ v.asIdeal):=Place.k2n L F' (Sum.inr v)
  have hsurj:Function.Surjective (algebraMap L (k1A L F' ⧸ v.asIdeal)):=by
   have h:=LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap L (k1A L F' ⧸ v.asIdeal))
   rw[LinearMap.ker_eq_bot.mpr (algebraMap L _).injective,finrank_bot,add_zero,Module.finrank_self] at h
   have htop:LinearMap.range (Algebra.linearMap L (k1A L F' ⧸ v.asIdeal))= ⊤ :=
    Submodule.eq_top_of_finrank_eq (by change _=Place.deg L F' (Sum.inr v);rw[h,hdeg1])
   exact LinearMap.range_eq_top.mp htop
  obtain⟨num,den,hden_not,hc_eq⟩:=gfs.liE v hc
  have hden_q0:Ideal.Quotient.mk v.asIdeal den≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not
  obtain⟨a,ha⟩:=hsurj (Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den)
  refine⟨a, ?_⟩
  have hmul_eq:Ideal.Quotient.mk v.asIdeal (num-algebraMap L (k1A L F') a*den)=0:=by
   rw[map_sub,map_mul]
   have ha':Ideal.Quotient.mk v.asIdeal (algebraMap L (k1A L F') a) =
     Ideal.Quotient.mk v.asIdeal num/Ideal.Quotient.mk v.asIdeal den:=ha
   rw[ha',div_mul_cancel₀ _ hden_q0,sub_self]
  have hmem:num-algebraMap L (k1A L F') a*den∈v.asIdeal:=
   Ideal.Quotient.eq_zero_iff_mem.mp hmul_eq
  have hden0:algebraMap (k1A L F') F' den≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective (k1A L F') F')).mpr
    (fun h0=>hden_not (by rw[h0];exact v.asIdeal.zero_mem))
  have hden_val:v.valuation F' (algebraMap (k1A L F') F' den)=1:=by
   rw[IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   apply le_antisymm (v.intValuation_le_one den)
   by_contra hlt;push Not at hlt
   exact hden_not ((v.intValuation_lt_one_iff_mem den).mp hlt)
  have hrew:c-algebraMap L F' a =
    algebraMap (k1A L F') F' (num-algebraMap L (k1A L F') a*den) /
     algebraMap (k1A L F') F' den:=by
   rw[hc_eq,map_sub,map_mul, ←IsScalarTower.algebraMap_apply L (k1A L F') F']
   field_simp [hden0]
  change v.valuation F' (c-algebraMap L F' a)<1
  rw[hrew,map_div₀,hden_val,div_one,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
   IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact hmem
private lemma mAe(w:Place L F'){f:Polynomial F'}
  (hf:mAo w f≤1):
  ∃p:L[X],mAo w (f-p.map (algebraMap L F'))<1:=by
 have hcoeff:∀j:ℕ, ∃a:L,Place.val L F' w (f.coeff j-algebraMap L F' a)<1:=fun j=>
  mAd w (le_trans (mAb w f j) hf)
 choose a ha using hcoeff
 let p:L[X]:= ∑j∈f.support,Polynomial.monomial j (a j)
 refine⟨p, ?_⟩
 have hlt_all:∀j:ℕ,Place.val L F' w ((f-p.map (algebraMap L F')).coeff j)<1:=fun j=>by
  rw[Polynomial.coeff_sub,Polynomial.coeff_map]
  by_cases hj:j∈f.support
  · have hpj:p.coeff j=a j:=by
     dsimp only[p]
     rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single j]
     · simp[Polynomial.lcoeff_apply]
     · intro i _ hij;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hij]
     · intro hnot;exact absurd hj hnot
    rw[hpj];exact ha j
  · have hpj:p.coeff j=0:=by
     dsimp only[p]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun i hi=> ?_
     have hij:i≠j:=fun h=>hj (h ▸ hi)
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hij]
    rw[Polynomial.notMem_support_iff.mp hj,hpj,map_zero,sub_self,map_zero]
    exact zero_lt_one
 refine Finset.sup_lt_iff zero_lt_one |>.mpr fun j _=>hlt_all j
end GaussValuation
private lemma mAU {E : Type*} [Field E]
    (v₁ v₂ : Valuation E (WithZero (Multiplicative ℤ)))
    (hsub : v₁.valuationSubring = v₂.valuationSubring)
    {π₁ π₂ : E} (hπ₁ : v₁ π₁ = WithZero.exp (-1)) (hπ₂ : v₂ π₂ = WithZero.exp (-1)) :
    ∀ x : E, v₁ x = v₂ x := by
  have hle_iff : ∀ x : E, v₁ x ≤ 1 ↔ v₂ x ≤ 1 := fun x => by
    have := SetLike.ext_iff.mp hsub x
    simpa only [Valuation.mem_valuationSubring_iff] using this
  have hlt_iff : ∀ x : E, v₁ x < 1 ↔ v₂ x < 1 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · constructor
      · intro hlt
        have hle := (hle_iff x).mp (le_of_lt hlt)
        refine lt_of_le_of_ne hle fun heq => ?_
        have hinv : v₂ x⁻¹ ≤ 1 := by rw [map_inv₀, heq, inv_one]
        have hinv1 := (hle_iff x⁻¹).mpr hinv
        rw [map_inv₀] at hinv1
        have hgt := mAX ((Valuation.ne_zero_iff v₁).mpr hx0) hlt
        exact not_lt_of_ge hinv1 hgt
      · intro hlt
        have hle := (hle_iff x).mpr (le_of_lt hlt)
        refine lt_of_le_of_ne hle fun heq => ?_
        have hinv : v₁ x⁻¹ ≤ 1 := by rw [map_inv₀, heq, inv_one]
        have hinv2 := (hle_iff x⁻¹).mp hinv
        rw [map_inv₀] at hinv2
        have hgt := mAX ((Valuation.ne_zero_iff v₂).mpr hx0) hlt
        exact not_lt_of_ge hinv2 hgt
  have hlt_one_le_exp : ∀ {a : WithZero (Multiplicative ℤ)}, a < 1 → a ≤ WithZero.exp (-1) := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact bot_le
    · rw [← WithZero.exp_log ha0] at ha ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
      rw [WithZero.exp_le_exp]; omega
  have hπ₁0 : π₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ₁; exact WithZero.zero_ne_coe hπ₁
  have hπ₂0 : π₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ₂; exact WithZero.zero_ne_coe hπ₂
  have hv₂_π₁ : v₂ π₁ = WithZero.exp (-1) := by
    have hlt2 : v₂ π₁ < 1 := (hlt_iff π₁).mp (by rw [hπ₁, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hle1 : v₂ π₁ ≤ WithZero.exp (-1) := hlt_one_le_exp hlt2
    have hlt1 : v₁ π₂ < 1 := (hlt_iff π₂).mpr (by rw [hπ₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hle2 : v₁ π₂ ≤ WithZero.exp (-1) := hlt_one_le_exp hlt1
    have hdiv1 : v₁ (π₂ / π₁) ≤ 1 := by
      rw [map_div₀, hπ₁]
      exact (mAV WithZero.coe_ne_zero).mpr hle2
    have hdiv2 : v₂ (π₂ / π₁) ≤ 1 := (hle_iff _).mp hdiv1
    rw [map_div₀, hπ₂, mAV ((Valuation.ne_zero_iff v₂).mpr hπ₁0)] at hdiv2
    exact le_antisymm hle1 hdiv2
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hv₁x0 : v₁ x ≠ 0 := (Valuation.ne_zero_iff v₁).mpr hx0
    let n : ℤ := - WithZero.log (v₁ x)
    have hunit1 : v₁ (x * π₁ ^ (-n)) = 1 := by
      rw [map_mul, map_zpow₀, hπ₁, ← WithZero.exp_log hv₁x0, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      change WithZero.exp (WithZero.log (v₁ x) + (-n) * (-1)) = 1
      rw [show WithZero.log (v₁ x) + (-n) * (-1) = 0 by dsimp only [n]; ring, WithZero.exp_zero]
    have hunit2 : v₂ (x * π₁ ^ (-n)) = 1 := by
      apply le_antisymm
      · exact (hle_iff _).mp (le_of_eq hunit1)
      · have hinv : v₂ (x * π₁ ^ (-n))⁻¹ ≤ 1 := (hle_iff _).mp (by rw [map_inv₀, hunit1, inv_one])
        rw [map_inv₀] at hinv
        by_contra hlt; push Not at hlt
        have hgt := mAX
          ((Valuation.ne_zero_iff v₂).mpr (mul_ne_zero hx0 (zpow_ne_zero _ hπ₁0))) hlt
        exact not_lt_of_ge hinv hgt
    rw [map_mul, map_zpow₀, hv₂_π₁, ← WithZero.exp_zsmul] at hunit2
    have hv₂_eq : v₂ x = WithZero.exp (-n) := by
      have hmul : v₂ x * WithZero.exp n = 1 := by
        change v₂ x * WithZero.exp ((-n) * (-1)) = 1 at hunit2
        rwa [show (-n) * (-1 : ℤ) = n by ring] at hunit2
      calc v₂ x = v₂ x * (WithZero.exp n * WithZero.exp (-n)) := by
            rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
        _ = (v₂ x * WithZero.exp n) * WithZero.exp (-n) := (mul_assoc _ _ _).symm
        _ = WithZero.exp (-n) := by rw [hmul, one_mul]
    rw [hv₂_eq, show -n = WithZero.log (v₁ x) by dsimp only [n]; ring, WithZero.exp_log hv₁x0]
section GaussPlaces
variable[Algebra.IsSeparable (RatFunc L) (mz9 L K)]
private def mAp
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K)):Valuation (ge4 L K) (WithZero (Multiplicative ℤ)):=
 (mAF w).comap (mAM htame hG0).symm.toRingHom
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAq
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K))(p:L[X])(hp:p≠0):
  mAp htame hG0 w (algebraMap (RatFunc L) (ge4 L K) (algebraMap L[X] (RatFunc L) p))=1:=by
 change mAF w ((mAM htame hG0).symm
  (algebraMap (RatFunc L) (ge4 L K) (algebraMap L[X] (RatFunc L) p)))=1
 rw[←mAR htame hG0 p,(mAM htame hG0).symm_apply_apply,
  mAH,mAy w hp]
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAr
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K))(r:RatFunc L)(hr:r≠0):
  mAp htame hG0 w (algebraMap (RatFunc L) (ge4 L K) r)=1:=by
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (A:=L[X]) r
 have hq0:q≠0:=nonZeroDivisors.ne_zero hq
 have hp0:p≠0:=fun h0=>hr (by rw[h0,map_zero,zero_div])
 rw[map_div₀,map_div₀,mAq htame hG0 w p hp0,
  mAq htame hG0 w q hq0,div_one]
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAf
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K)):
  ∃! v:Place (RatFunc L) (ge4 L K),
   (Place.val (RatFunc L) (ge4 L K) v).valuationSubring =
    (mAp htame hG0 w).valuationSubring:=by
 refine gfq.lal (C:=RatFunc L) (L:=ge4 L K)
  (mAp htame hG0 w).valuationSubring (fun r=> ?_) ?_
 · rw[Valuation.mem_valuationSubring_iff]
   rcases eq_or_ne r 0 with rfl | hr0
   · rw[map_zero,map_zero];exact bot_le
   · rw[mAr htame hG0 w r hr0]
 · obtain⟨π,_,hπ_val⟩:=Place.k2j L (mz9 L K) w
   intro htop
   have hmem:mAM htame hG0 (RatFunc.C π⁻¹) ∈
     (mAp htame hG0 w).valuationSubring:=by rw[htop];trivial
   rw[Valuation.mem_valuationSubring_iff] at hmem
   change mAF w ((mAM htame hG0).symm
    (mAM htame hG0 (RatFunc.C π⁻¹)))≤1 at hmem
   rw[(mAM htame hG0).symm_apply_apply,mAG,map_inv₀,
    hπ_val, ←WithZero.exp_neg,neg_neg, ←WithZero.exp_zero,WithZero.exp_le_exp] at hmem
   omega
private def mAi
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K)):Place (RatFunc L) (ge4 L K):=
 (mAf htame hG0 w).choose
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAm
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K)):
  (Place.val (RatFunc L) (ge4 L K) (mAi htame hG0 w)).valuationSubring =
   (mAp htame hG0 w).valuationSubring:=
 (mAf htame hG0 w).choose_spec.1
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAn
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K))(x:ge4 L K):
  Place.val (RatFunc L) (ge4 L K) (mAi htame hG0 w) x=mAp htame hG0 w x:=by
 obtain⟨π₁,_,hπ₁⟩:=Place.k2j (RatFunc L) (ge4 L K) (mAi htame hG0 w)
 obtain⟨π₂,_,hπ₂⟩:=Place.k2j L (mz9 L K) w
 have hπ₂':mAp htame hG0 w (mAM htame hG0 (RatFunc.C π₂))=WithZero.exp (-1):=by
  change mAF w ((mAM htame hG0).symm
   (mAM htame hG0 (RatFunc.C π₂)))=WithZero.exp (-1)
  rw[(mAM htame hG0).symm_apply_apply,mAG,hπ₂]
 exact mAU _ _ (mAm htame hG0 w) hπ₁ hπ₂' x
omit [IsAlgClosed L] [IsScalarTower L (k74 L) K] in
private lemma mAk
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0):
  Function.Injective (mAi htame hG0):=fun w₁ w₂ h=>by
 have hsub:(Place.val L (mz9 L K) w₁).valuationSubring =
   (Place.val L (mz9 L K) w₂).valuationSubring:=by
  ext c
  simp only[Valuation.mem_valuationSubring_iff]
  have h1:=mAn htame hG0 w₁ (mAM htame hG0 (RatFunc.C c))
  have h2:=mAn htame hG0 w₂ (mAM htame hG0 (RatFunc.C c))
  rw[h] at h1
  have hEq:=h1.symm.trans h2
  change mAF w₁ ((mAM htame hG0).symm
    (mAM htame hG0 (RatFunc.C c))) =
   mAF w₂ ((mAM htame hG0).symm
    (mAM htame hG0 (RatFunc.C c))) at hEq
  simp only[(mAM htame hG0).symm_apply_apply,mAG] at hEq
  rw[hEq]
 have huniq:=gfq.lal (C:=L) (L:=mz9 L K)
  (Place.val L (mz9 L K) w₁).valuationSubring
  (fun a=>by
   rw[Valuation.mem_valuationSubring_iff]
   rcases eq_or_ne a 0 with rfl | ha0
   · rw[map_zero,map_zero];exact bot_le
   · rw[Place.k4h L (mz9 L K) w₁ ha0])
  (fun htop=>by
   obtain⟨π,_,hπ⟩:=Place.k2j L (mz9 L K) w₁
   have hmem:π⁻¹∈(Place.val L (mz9 L K) w₁).valuationSubring:=by rw[htop];trivial
   rw[Valuation.mem_valuationSubring_iff,map_inv₀,hπ, ←WithZero.exp_neg,neg_neg,
    ←WithZero.exp_zero,WithZero.exp_le_exp] at hmem
   omega)
 exact huniq.unique rfl hsub.symm
omit [IsScalarTower L (k74 L) K] in
private lemma mAl
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K))(x:ge4 L K)(hx:mAp htame hG0 w x≤1):
  ∃r:RatFunc L,mAp htame hG0 w (x-algebraMap (RatFunc L) (ge4 L K) r)<1:=by
 let φ:=mAM htame hG0
 obtain⟨f₀,g₀,hg₀_mem,hfg⟩:=IsFractionRing.div_surjective (A:=Polynomial (mz9 L K)) (φ.symm x)
 have hg₀_ne:g₀≠0:=nonZeroDivisors.ne_zero hg₀_mem
 obtain⟨j₀,hj₀_eq,_⟩:=mAw w hg₀_ne
 let c₀:mz9 L K:=g₀.coeff j₀
 have hc₀_ne:c₀≠0:=fun h0=>by
  have:mAo w g₀=0:=by rw[←hj₀_eq,show g₀.coeff j₀=0 from h0,map_zero]
  exact hg₀_ne ((mAu w g₀).mp this)
 let f₁:Polynomial (mz9 L K):=Polynomial.C c₀⁻¹*f₀
 let g₁:Polynomial (mz9 L K):=Polynomial.C c₀⁻¹*g₀
 have hg₁_val:mAo w g₁=1:=by
  dsimp only[g₁]
  rw[mAz,mAs,map_inv₀, ←hj₀_eq,
   inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc₀_ne)]
 have hfg₁:φ.symm x=algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) f₁ /
   algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) g₁:=by
  have hc₀R:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (Polynomial.C c₀⁻¹)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc₀_ne))
  have hg₀R:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) g₀≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
  change φ.symm x =
   algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (Polynomial.C c₀⁻¹*f₀) /
    algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (Polynomial.C c₀⁻¹*g₀)
  rw[map_mul,map_mul,mul_div_mul_left _ _ hc₀R,hfg]
 have hf₁_le:mAo w f₁≤1:=by
  have hx':mAF w (φ.symm x)≤1:=hx
  rw[hfg₁,map_div₀,mAH,mAH,
   hg₁_val,div_one] at hx'
  exact hx'
 obtain⟨p,hp⟩:=mAe w hf₁_le
 obtain⟨q,hq⟩:=mAe w (le_of_eq hg₁_val)
 have hq_ne:q≠0:=fun h0=>by
  rw[h0,Polynomial.map_zero,sub_zero,hg₁_val] at hq;exact lt_irrefl 1 hq
 have hq_val:mAo w (q.map (algebraMap L (mz9 L K)))=1:=mAy w hq_ne
 have hp_le:mAo w (p.map (algebraMap L (mz9 L K)))≤1:=by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw[Polynomial.map_zero,mAD];exact bot_le
  · rw[mAy w hp0]
 let r:RatFunc L:=algebraMap L[X] (RatFunc L) p/algebraMap L[X] (RatFunc L) q
 refine⟨r, ?_⟩
 change mAF w (φ.symm (x-algebraMap (RatFunc L) (ge4 L K) r))<1
 rw[map_sub]
 have hr_symm:φ.symm (algebraMap (RatFunc L) (ge4 L K) r) =
   algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (p.map (algebraMap L (mz9 L K))) /
    algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (q.map (algebraMap L (mz9 L K))):=by
  dsimp only[r]
  rw[map_div₀,map_div₀, ←mAR htame hG0 p,
   ←mAR htame hG0 q]
  change φ.symm (φ _)/φ.symm (φ _)=_
  rw[φ.symm_apply_apply,φ.symm_apply_apply]
 rw[hfg₁,hr_symm]
 have hg₁R:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) g₁≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0=>by
   rw[h0,mAD] at hg₁_val;exact zero_ne_one hg₁_val)
 have hqR:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K))
   (q.map (algebraMap L (mz9 L K)))≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0=>by
   rw[h0,mAD] at hq_val;exact zero_ne_one hq_val)
 let ι:=algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K))
 let pm:=p.map (algebraMap L (mz9 L K))
 let qm:=q.map (algebraMap L (mz9 L K))
 have hsub_eq:ι f₁/ι g₁-ι pm/ι qm =
   ι ((f₁-pm)*qm-pm*(g₁-qm))/ι (g₁*qm):=by
  have ad4:ι ((f₁-pm)*qm-pm*(g₁-qm)) =
    (ι f₁-ι pm)*ι qm-ι pm*(ι g₁-ι qm):=by
   rw[map_sub,map_mul,map_mul,map_sub,map_sub]
  have hden:ι (g₁*qm)=ι g₁*ι qm:=map_mul ι g₁ qm
  have hg₁R':ι g₁≠0:=hg₁R
  have hqR':ι qm≠0:=hqR
  rw[ad4,hden,div_sub_div _ _ hg₁R' hqR']
  congr 1;ring
 change mAF w (ι f₁/ι g₁-ι pm/ι qm)<1
 rw[hsub_eq,map_div₀]
 dsimp only[ι]
 rw[mAH,mAH,
  mAz,hg₁_val,hq_val,mul_one,div_one]
 refine(mAC w _ _).trans_lt (max_lt ?_ ?_)
 · rw[mAz,hq_val,mul_one];exact hp
 · rw[mAz]
   exact(mul_le_mul' hp_le le_rfl).trans_lt (by rw[one_mul];exact hq)
omit [IsScalarTower L (k74 L) K] in
private lemma mAj
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (w:Place L (mz9 L K)):
  Place.deg (RatFunc L) (ge4 L K) (mAi htame hG0 w)=1:=by
 have hfd:=Place.k2n (RatFunc L) (ge4 L K) (mAi htame hG0 w)
 cases hv:mAi htame hG0 w with
 | inl v=>
  change Module.finrank (RatFunc L) (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal)=1
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional (RatFunc L) (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal):=by
   simpa[hv] using hfd
  have hsurj:Function.Surjective (algebraMap (RatFunc L) (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal)):=by
   intro q
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   have ha_le:mAp htame hG0 w (algebraMap (gfb (RatFunc L) (ge4 L K)) (ge4 L K) a)≤1:=by
    rw[←mAn htame hG0 w,hv];exact v.valuation_le_one a
   obtain⟨r,hr⟩:=mAl htame hG0 w _ ha_le
   refine⟨r, ?_⟩
   rw[←sub_eq_zero]
   change Ideal.Quotient.mk v.asIdeal (algebraMap (RatFunc L) (gfb (RatFunc L) (ge4 L K)) r) -
    Ideal.Quotient.mk v.asIdeal a=0
   rw[←map_sub,Ideal.Quotient.eq_zero_iff_mem, ←v.intValuation_lt_one_iff_mem,
    ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=ge4 L K)]
   change v.valuation (ge4 L K) (algebraMap (gfb (RatFunc L) (ge4 L K)) (ge4 L K)
    (algebraMap (RatFunc L) (gfb (RatFunc L) (ge4 L K)) r-a))<1
   rw[map_sub, ←IsScalarTower.algebraMap_apply (RatFunc L) (gfb (RatFunc L) (ge4 L K)) (ge4 L K)]
   have hlt:v.valuation (ge4 L K)
     (algebraMap (gfb (RatFunc L) (ge4 L K)) (ge4 L K) a -
      algebraMap (RatFunc L) (ge4 L K) r)<1:=by
    change Place.val (RatFunc L) (ge4 L K) (Sum.inl v) _<1
    rw[←hv,mAn htame hG0 w];exact hr
   rwa[←Valuation.map_neg,neg_sub] at hlt
  have hinj:Function.Injective (Algebra.ofId (RatFunc L) (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal)):=
   (algebraMap (RatFunc L) (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal)).injective
  let e:RatFunc L ≃ₗ[RatFunc L] (gfb (RatFunc L) (ge4 L K) ⧸ v.asIdeal):=
   (AlgEquiv.ofBijective (Algebra.ofId (RatFunc L) _) ⟨hinj,hsurj⟩).toLinearEquiv
  exact e.finrank_eq.symm.trans (Module.finrank_self _)
 | inr v=>
  change Module.finrank (RatFunc L) (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal)=1
  have:v.asIdeal.IsMaximal:=v.isMaximal
  let:Field (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have:FiniteDimensional (RatFunc L) (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal):=by
   simpa[hv] using hfd
  have hsurj:Function.Surjective (algebraMap (RatFunc L) (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal)):=by
   intro q
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   have ha_le:mAp htame hG0 w (algebraMap (k1A (RatFunc L) (ge4 L K)) (ge4 L K) a)≤1:=by
    rw[←mAn htame hG0 w,hv];exact v.valuation_le_one a
   obtain⟨r,hr⟩:=mAl htame hG0 w _ ha_le
   refine⟨r, ?_⟩
   rw[←sub_eq_zero]
   change Ideal.Quotient.mk v.asIdeal (algebraMap (RatFunc L) (k1A (RatFunc L) (ge4 L K)) r) -
    Ideal.Quotient.mk v.asIdeal a=0
   rw[←map_sub,Ideal.Quotient.eq_zero_iff_mem, ←v.intValuation_lt_one_iff_mem,
    ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=ge4 L K)]
   change v.valuation (ge4 L K) (algebraMap (k1A (RatFunc L) (ge4 L K)) (ge4 L K)
    (algebraMap (RatFunc L) (k1A (RatFunc L) (ge4 L K)) r-a))<1
   rw[map_sub, ←IsScalarTower.algebraMap_apply (RatFunc L) (k1A (RatFunc L) (ge4 L K)) (ge4 L K)]
   have hlt:v.valuation (ge4 L K)
     (algebraMap (k1A (RatFunc L) (ge4 L K)) (ge4 L K) a -
      algebraMap (RatFunc L) (ge4 L K) r)<1:=by
    change Place.val (RatFunc L) (ge4 L K) (Sum.inr v) _<1
    rw[←hv,mAn htame hG0 w];exact hr
   rwa[←Valuation.map_neg,neg_sub] at hlt
  have hinj:Function.Injective (Algebra.ofId (RatFunc L) (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal)):=
   (algebraMap (RatFunc L) (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal)).injective
  let e:RatFunc L ≃ₗ[RatFunc L] (k1A (RatFunc L) (ge4 L K) ⧸ v.asIdeal):=
   (AlgEquiv.ofBijective (Algebra.ofId (RatFunc L) _) ⟨hinj,hsurj⟩).toLinearEquiv
  exact e.finrank_eq.symm.trans (Module.finrank_self _)
omit [IsScalarTower L (k74 L) K] in
private lemma mAc
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (v:Place (RatFunc L) (ge4 L K))
  (hnontriv:∃c:mz9 L K,c≠0 ∧
   Place.val (RatFunc L) (ge4 L K) v (mAM htame hG0 (RatFunc.C c))≠1):
  ∃w:Place L (mz9 L K),v=mAi htame hG0 w:=by
 let φ:=mAM htame hG0
 obtain⟨c₀,hc₀,hv_c₀⟩:=hnontriv
 let ιF':mz9 L K →+* ge4 L K:=φ.toRingHom.comp RatFunc.C
 let V_FX:=(Place.val (RatFunc L) (ge4 L K) v).valuationSubring
 let W:ValuationSubring (mz9 L K):=V_FX.comap ιF'
 have hL_W:∀a:L,algebraMap L (mz9 L K) a∈W:=fun a=>by
  change Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C (algebraMap L (mz9 L K) a)))≤1
  rw[mAN]
  rcases eq_or_ne a 0 with rfl | ha0
  · rw[map_zero,map_zero,map_zero];exact bot_le
  · rw[Place.k4h (RatFunc L) (ge4 L K) v (mAS ha0)]
 have hW_ne_top:W≠ ⊤ := fun htop=>by
  have h1:Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C c₀))≤1:=by
   have hm:c₀∈W:=by rw[htop];trivial
   exact hm
  have h2:Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C c₀⁻¹))≤1:=by
   have hm:c₀⁻¹∈W:=by rw[htop];trivial
   exact hm
  rw[map_inv₀,map_inv₀,map_inv₀] at h2
  have hge1:1≤Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C c₀)):=by
   by_contra hlt;push Not at hlt
   have hgt:=mAX
    ((Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff φ φ.injective).mpr (mAS hc₀))) hlt
   exact not_lt_of_ge h2 hgt
  exact hv_c₀ (le_antisymm h1 hge1)
 obtain⟨w,hw_eq,_⟩:=gfq.lal (C:=L)
  (L:=mz9 L K) W hL_W hW_ne_top
 refine⟨w, ?_⟩
 have hval_poly_unit:∀f:Polynomial (mz9 L K),mAo w f=1 →
   Place.val (RatFunc L) (ge4 L K) v
    (φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) f))=1:=by
  intro f hf1
  obtain⟨p,hp⟩:=mAe w (le_of_eq hf1)
  have hp_ne:p≠0:=fun h0=>by
   rw[h0,Polynomial.map_zero,sub_zero,hf1] at hp;exact lt_irrefl 1 hp
  have hp_val1:Place.val (RatFunc L) (ge4 L K) v
    (φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K))
     (p.map (algebraMap L (mz9 L K)))))=1:=by
   rw[mAR]
   exact Place.k4h (RatFunc L) (ge4 L K) v
    ((map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp_ne)
  let diff:=f-p.map (algebraMap L (mz9 L K))
  have hdiff_lt:Place.val (RatFunc L) (ge4 L K) v
    (φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) diff))<1:=by
   have hsum:φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) diff) =
     ∑j∈diff.support,φ (RatFunc.C (diff.coeff j)) *
      (algebraMap (RatFunc L) (ge4 L K) (RatFunc.X:RatFunc L))^j:=by
    conv_lhs=>rw[Polynomial.as_sum_support_C_mul_X_pow diff]
    rw[map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _=> ?_
    rw[map_mul,map_pow,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
     mAQ]
   rw[hsum]
   refine lt_of_le_of_lt (mAT _ _ _) ?_
   rw[Finset.sup_lt_iff zero_lt_one]
   intro j _
   rw[map_mul,map_pow,Place.k4h (RatFunc L) (ge4 L K) v RatFunc.X_ne_zero,
    one_pow,mul_one]
   have hj_lt:Place.val L (mz9 L K) w (diff.coeff j)<1:=
    lt_of_le_of_lt (mAb w diff j) hp
   rcases eq_or_ne (diff.coeff j) 0 with h0 | hj0
   · rw[h0,map_zero,map_zero,map_zero];exact zero_lt_one
   · have hleW:diff.coeff j∈W:=by
      rw[←hw_eq,Valuation.mem_valuationSubring_iff];exact le_of_lt hj_lt
     have hnot_inv:(diff.coeff j)⁻¹∉W:=by
      rw[←hw_eq,Valuation.mem_valuationSubring_iff,map_inv₀]
      exact not_le_of_gt (mAX ((Valuation.ne_zero_iff _).mpr hj0) hj_lt)
     refine lt_of_le_of_ne hleW fun heq=>hnot_inv ?_
     change Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C (diff.coeff j)⁻¹))≤1
     rw[map_inv₀,map_inv₀,map_inv₀,heq,inv_one]
  have hrew:φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) f) =
    φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K))
     (p.map (algebraMap L (mz9 L K)))) +
    φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) diff):=by
   rw[←map_add, ←map_add,show p.map (algebraMap L (mz9 L K))+diff=f by dsimp only[diff];ring]
  rw[hrew,Valuation.map_add_of_distinct_val _ (ne_of_gt (by rw[hp_val1];exact hdiff_lt)),
   max_eq_left (le_of_lt (by rw[hp_val1];exact hdiff_lt)),hp_val1]
 have hsub_eq:V_FX=(mAp htame hG0 w).valuationSubring:=by
  ext x
  simp only[V_FX,Valuation.mem_valuationSubring_iff]
  obtain⟨f₀,g₀,hg₀_mem,hfg⟩:=IsFractionRing.div_surjective (A:=Polynomial (mz9 L K)) (φ.symm x)
  have hg₀_ne:g₀≠0:=nonZeroDivisors.ne_zero hg₀_mem
  rcases eq_or_ne f₀ 0 with rfl | hf₀_ne
  · have hx0:x=0:=φ.symm.injective (by rw[map_zero, ←hfg,map_zero,zero_div])
    rw[hx0,map_zero,map_zero]
  · obtain⟨i₀,hi₀_eq,_⟩:=mAw w hf₀_ne
    obtain⟨j₀,hj₀_eq,_⟩:=mAw w hg₀_ne
    let cf:mz9 L K:=f₀.coeff i₀
    let cg:mz9 L K:=g₀.coeff j₀
    have hcf0:cf≠0:=fun h0=>hf₀_ne ((mAu w f₀).mp (by
     rw[←hi₀_eq,show f₀.coeff i₀=0 from h0,map_zero]))
    have hcg0:cg≠0:=fun h0=>hg₀_ne ((mAu w g₀).mp (by
     rw[←hj₀_eq,show g₀.coeff j₀=0 from h0,map_zero]))
    have hf₁_u:mAo w (Polynomial.C cf⁻¹*f₀)=1:=by
     rw[mAz,mAs,map_inv₀, ←hi₀_eq,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hcf0)]
    have hg₁_u:mAo w (Polynomial.C cg⁻¹*g₀)=1:=by
     rw[mAz,mAs,map_inv₀, ←hj₀_eq,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hcg0)]
    have hx_decomp:x=φ (RatFunc.C (cf/cg)) *
      (φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (Polynomial.C cf⁻¹*f₀)) /
       φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) (Polynomial.C cg⁻¹*g₀))):=by
     apply φ.symm.injective
     rw[map_mul φ.symm,map_div₀ φ.symm,φ.symm_apply_apply,φ.symm_apply_apply,φ.symm_apply_apply, ←hfg]
     rw[map_mul,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_div₀,map_inv₀,map_inv₀]
     have hcfR:RatFunc.C cf≠0:=mAS hcf0
     have hcgR:RatFunc.C cg≠0:=mAS hcg0
     have hg₀R:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) g₀≠0:=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
     field_simp [hcfR,hcgR,hg₀R]
    have hLHS:Place.val (RatFunc L) (ge4 L K) v x =
      Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C (cf/cg))):=by
     conv_lhs=>rw[hx_decomp]
     rw[map_mul (Place.val (RatFunc L) (ge4 L K) v),
      map_div₀ (Place.val (RatFunc L) (ge4 L K) v),
      hval_poly_unit _ hf₁_u,hval_poly_unit _ hg₁_u,div_one,mul_one]
    have hRHS:mAp htame hG0 w x=Place.val L (mz9 L K) w (cf/cg):=by
     change mAF w (φ.symm x)=_
     rw[←hfg,map_div₀,mAH,mAH,
      ←hi₀_eq, ←hj₀_eq,map_div₀]
    rw[hLHS,hRHS]
    exact(SetLike.ext_iff.mp hw_eq (cf/cg)).symm
 exact(mAf htame hG0 w).unique hsub_eq (mAm htame hG0 w)
end GaussPlaces
omit [IsScalarTower L (k74 L) K] in
theorem mAZ
  (htame:ringChar L=0∨Module.finrank (k74 L) K<ringChar L)
  (hG0:Divisor.deg (RatFunc L) (ge5 L K) (gfz (RatFunc L) (ge5 L K))=0)
  (yVal:ge4 L K)(hY0:yVal≠0)
  {ι:Type*}(Γ_C:Finset ι)(z_of:ι→ L)(hz_inj:Set.InjOn z_of Γ_C)
  (s_of:ι→ L[X])(v_of:ι→ Place (RatFunc L) (ge4 L K))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L K) (v_of γ)
    (algebraMap (RatFunc (RatFunc L)) (ge4 L K) RatFunc.X -
     algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ)))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L K) (v_of γ)
    (yVal-algebraMap (RatFunc L) (ge4 L K) (algebraMap L[X] (RatFunc L) (s_of γ)))<1)
  (x₀ w₀:L):
  ((Γ_C.filter fun γ=>(s_of γ).eval x₀=w₀).card:ℤ) ≤
    Divisor.deg (RatFunc L) (ge4 L K) (lyz (RatFunc L) (ge4 L K) yVal) ∨
  ((Γ_C.filter fun γ=>(s_of γ).eval x₀≠w₀).card:ℤ) ≤
    Divisor.deg (RatFunc L) (ge4 L K) (lyz (RatFunc L) (ge4 L K) yVal):=by
 let:Algebra.IsSeparable (RatFunc L) (mz9 L K):=mz9.mAL L K htame
 let φ:=mAM htame hG0
 let gp:=mAi htame hG0
 have hgp_inj:Function.Injective gp:=mAk htame hG0
 obtain⟨P₀,Q₀,hQ₀_mem,hPQ₀⟩:=
  IsFractionRing.div_surjective (A:=Polynomial (mz9 L K)) (φ.symm yVal)
 have hQ₀_ne:Q₀≠0:=nonZeroDivisors.ne_zero hQ₀_mem
 let g_gcd:Polynomial (mz9 L K):=EuclideanDomain.gcd P₀ Q₀
 have hg_ne:g_gcd≠0:=fun h0=>hQ₀_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P₀ Q₀))
 obtain⟨P,hP_eq⟩:=EuclideanDomain.gcd_dvd_left P₀ Q₀
 obtain⟨Q,hQ_eq⟩:=EuclideanDomain.gcd_dvd_right P₀ Q₀
 have hQ_ne:Q≠0:=fun h0=>hQ₀_ne (by rw[hQ_eq,h0,mul_zero])
 have hP_ne:P≠0:=fun h0=>hY0 (φ.symm.injective (by
  rw[map_zero, ←hPQ₀,hP_eq,h0,mul_zero,map_zero,zero_div]))
 have hcop:IsCoprime P Q:=by
  refine⟨EuclideanDomain.gcdA P₀ Q₀,EuclideanDomain.gcdB P₀ Q₀, ?_⟩
  apply mul_left_cancel₀ hg_ne
  have hbez:=EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀
  calc g_gcd*(EuclideanDomain.gcdA P₀ Q₀*P+EuclideanDomain.gcdB P₀ Q₀*Q)
    = (g_gcd*P)*EuclideanDomain.gcdA P₀ Q₀+(g_gcd*Q)*EuclideanDomain.gcdB P₀ Q₀:=by ring
   _=P₀*EuclideanDomain.gcdA P₀ Q₀+Q₀*EuclideanDomain.gcdB P₀ Q₀:=by rw[←hP_eq, ←hQ_eq]
   _=g_gcd:=hbez.symm
   _=g_gcd*1:=(mul_one _).symm
 have hY_eq:yVal=φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) P) /
   φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) Q):=by
  apply φ.symm.injective
  have hgR:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) g_gcd≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne
  have hP_eq':P₀=g_gcd*P:=hP_eq
  have hQ_eq':Q₀=g_gcd*Q:=hQ_eq
  rw[map_div₀ φ.symm,φ.symm_apply_apply,φ.symm_apply_apply, ←hPQ₀]
  conv_lhs=>rw[hP_eq',hQ_eq']
  rw[map_mul,map_mul,mul_div_mul_left _ _ hgR]
 let φP:ge4 L K:=φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) P)
 let φQ:ge4 L K:=φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) Q)
 have hφP_ne:φP≠0:=(map_ne_zero_iff φ φ.injective).mpr
  ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP_ne)
 have hφQ_ne:φQ≠0:=(map_ne_zero_iff φ φ.injective).mpr
  ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne)
 have hm_supp_fin:{w:Place L (mz9 L K) |
   min (Place.ord (RatFunc L) (ge4 L K) (gp w) φP)
    (Place.ord (RatFunc L) (ge4 L K) (gp w) φQ)≠0}.Finite:=by
  have h1:=Place.finite_support (RatFunc L) (ge4 L K) φP hφP_ne
  have h2:=Place.finite_support (RatFunc L) (ge4 L K) φQ hφQ_ne
  refine Set.Finite.of_finite_image (f:=gp) ((h1.union h2).subset ?_)
   (fun _ _ _ _ h=>hgp_inj h)
  rintro _ ⟨w,hw,rfl⟩
  by_contra hnot
  rw[Set.mem_union] at hnot;push Not at hnot
  have hp0:Place.ord (RatFunc L) (ge4 L K) (gp w) φP=0:=by simpa using hnot.1
  have hq0:Place.ord (RatFunc L) (ge4 L K) (gp w) φQ=0:=by simpa using hnot.2
  exact hw (by rw[hp0,hq0,min_self])
 let mDiv:Divisor L (mz9 L K):=
  Finsupp.onFinset hm_supp_fin.toFinset
   (fun w=>min (Place.ord (RatFunc L) (ge4 L K) (gp w) φP)
    (Place.ord (RatFunc L) (ge4 L K) (gp w) φQ))
   (fun w hw=>hm_supp_fin.mem_toFinset.mpr hw)
 have hmDiv_apply:∀w:Place L (mz9 L K),mDiv w =
   min (Place.ord (RatFunc L) (ge4 L K) (gp w) φP)
    (Place.ord (RatFunc L) (ge4 L K) (gp w) φQ):=fun _=>rfl
 have hmDiv_exp:∀w:Place L (mz9 L K),
   WithZero.exp (-mDiv w)=max (mAo w P) (mAo w Q):=fun w=>by
  have hvalP:Place.val (RatFunc L) (ge4 L K) (gp w) φP=mAo w P:=by
   rw[mAn htame hG0 w];change mAF w (φ.symm (φ _))=_
   rw[φ.symm_apply_apply,mAH]
  have hvalQ:Place.val (RatFunc L) (ge4 L K) (gp w) φQ=mAo w Q:=by
   rw[mAn htame hG0 w];change mAF w (φ.symm (φ _))=_
   rw[φ.symm_apply_apply,mAH]
  rw[←hvalP, ←hvalQ,Place.ggk (RatFunc L) (ge4 L K) (gp w) hφP_ne,
   Place.ggk (RatFunc L) (ge4 L K) (gp w) hφQ_ne,hmDiv_apply w]
  rcases le_total (Place.ord (RatFunc L) (ge4 L K) (gp w) φP)
    (Place.ord (RatFunc L) (ge4 L K) (gp w) φQ) with hle | hle
  · rw[min_eq_left hle,max_eq_left (WithZero.exp_le_exp.mpr (by omega))]
  · rw[min_eq_right hle,max_eq_right (WithZero.exp_le_exp.mpr (by omega))]
 have hdeg_Y_eq:Divisor.deg (RatFunc L) (ge4 L K) (lyz (RatFunc L) (ge4 L K) yVal) =
   - Divisor.deg L (mz9 L K) mDiv:=by
  let mPush:Divisor (RatFunc L) (ge4 L K):=mDiv.mapDomain gp
  have hdeg_mPush:Divisor.deg (RatFunc L) (ge4 L K) mPush=Divisor.deg L (mz9 L K) mDiv:=by
   unfold Divisor.deg
   rw[Finsupp.sum_mapDomain_index_inj hgp_inj,Finsupp.sum,Finsupp.sum]
   refine Finset.sum_congr rfl fun w _=> ?_
   rw[mAj htame hG0 w,Place.k1T L (mz9 L K) w]
  have hdiv_eq:lyz (RatFunc L) (ge4 L K) yVal =
    k3D (RatFunc L) (ge4 L K) φQ-mPush:=by
   ext v
   rw[Finsupp.sub_apply,lyB hY0 v,k3E (RatFunc L) (ge4 L K) hφQ_ne v,
    hY_eq,Place.ord_div (RatFunc L) (ge4 L K) v hφP_ne hφQ_ne]
   by_cases hex:∃w:Place L (mz9 L K),v=gp w
   · obtain⟨w,rfl⟩:=hex
     have hmPush_w:mPush (gp w)=mDiv w:=Finsupp.mapDomain_apply_of_injective hgp_inj mDiv w
     rw[hmPush_w,hmDiv_apply w]
     omega
   · have hmPush_0:mPush v=0:=by
      by_contra hne
      have hmem:v∈mPush.support:=Finsupp.mem_support_iff.mpr hne
      obtain⟨w,_,rfl⟩:=Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      exact hex ⟨w,rfl⟩
     rw[hmPush_0,sub_zero]
     have hv_triv:∀c:mz9 L K,c≠0 →
       Place.val (RatFunc L) (ge4 L K) v (φ (RatFunc.C c))=1:=by
      intro c hc
      by_contra hne
      exact hex (mAc htame hG0 v ⟨c,hc,hne⟩)
     have hv_poly_le:∀f:Polynomial (mz9 L K),
       Place.val (RatFunc L) (ge4 L K) v
        (φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) f))≤1:=fun f=>by
      have hsum:φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) f) =
        ∑j∈f.support,φ (RatFunc.C (f.coeff j)) *
         (algebraMap (RatFunc L) (ge4 L K) (RatFunc.X:RatFunc L))^j:=by
       conv_lhs=>rw[Polynomial.as_sum_support_C_mul_X_pow f]
       rw[map_sum,map_sum]
       refine Finset.sum_congr rfl fun j _=> ?_
       rw[map_mul,map_pow,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
        mAQ]
      rw[hsum]
      refine(mAT _ _ _).trans (Finset.sup_le fun j _=> ?_)
      rw[map_mul,map_pow,Place.k4h (RatFunc L) (ge4 L K) v RatFunc.X_ne_zero,
       one_pow,mul_one]
      rcases eq_or_ne (f.coeff j) 0 with h0 | hj0
      · rw[h0,map_zero,map_zero,map_zero];exact bot_le
      · rw[hv_triv _ hj0]
     have hordP_nn:0≤Place.ord (RatFunc L) (ge4 L K) v φP:=by
      have h1:=hv_poly_le P
      rw[Place.ggk (RatFunc L) (ge4 L K) v hφP_ne,
       ←WithZero.exp_zero,WithZero.exp_le_exp] at h1
      omega
     have hordQ_nn:0≤Place.ord (RatFunc L) (ge4 L K) v φQ:=by
      have h1:=hv_poly_le Q
      rw[Place.ggk (RatFunc L) (ge4 L K) v hφQ_ne,
       ←WithZero.exp_zero,WithZero.exp_le_exp] at h1
      omega
     have hnot_both:¬ (0<Place.ord (RatFunc L) (ge4 L K) v φP ∧
       0<Place.ord (RatFunc L) (ge4 L K) v φQ):=by
      rintro ⟨hp_pos,hq_pos⟩
      obtain⟨A,B,hAB⟩:=hcop
      have h1_eq:(1:ge4 L K) =
        φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) A)*φP +
         φ (algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) B)*φQ:=by
       dsimp only[φP,φQ]
       rw[←map_mul φ, ←map_mul φ, ←map_add φ, ←map_mul, ←map_mul, ←map_add,hAB,map_one,map_one]
      have hvP_lt:Place.val (RatFunc L) (ge4 L K) v φP<1:=by
       rw[Place.ggk (RatFunc L) (ge4 L K) v hφP_ne,
        ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
      have hvQ_lt:Place.val (RatFunc L) (ge4 L K) v φQ<1:=by
       rw[Place.ggk (RatFunc L) (ge4 L K) v hφQ_ne,
        ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
      have hlt1:Place.val (RatFunc L) (ge4 L K) v 1<1:=by
       rw[h1_eq]
       refine(Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
       · rw[map_mul]
         exact(mul_le_mul' (hv_poly_le A) le_rfl).trans_lt (by rw[one_mul];exact hvP_lt)
       · rw[map_mul]
         exact(mul_le_mul' (hv_poly_le B) le_rfl).trans_lt (by rw[one_mul];exact hvQ_lt)
      rw[map_one] at hlt1;exact lt_irrefl 1 hlt1
     omega
  rw[hdiv_eq,Divisor.k1Z,k1X (RatFunc L) (ge4 L K) hφQ_ne,zero_sub,hdeg_mPush]
 have hex_w:∀γ∈Γ_C, ∃w:Place L (mz9 L K),v_of γ=gp w:=fun γ hγ=>by
  refine mAc htame hG0 (v_of γ)
   ⟨algebraMap (RatFunc L) (mz9 L K) (RatFunc.X-RatFunc.C (z_of γ)), ?_, ?_⟩
  · refine(map_ne_zero_iff _ (algebraMap (RatFunc L) (mz9 L K)).injective).mpr ?_
    rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
    exact(map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr
     (Polynomial.X_sub_C_ne_zero (z_of γ))
  · have hrew:φ (RatFunc.C (algebraMap (RatFunc L) (mz9 L K) (RatFunc.X-RatFunc.C (z_of γ)))) =
      algebraMap (RatFunc (RatFunc L)) (ge4 L K) RatFunc.X -
       algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ)):=by
     rw[map_sub,map_sub,map_sub,mAP]
     congr 1
     exact mAN htame hG0 (z_of γ)
    rw[hrew]
    exact ne_of_lt (hv_z γ hγ)
 let w_sub:{γ // γ∈Γ_C}→ Place L (mz9 L K):=fun γ=>(hex_w γ.1 γ.2).choose
 have hw_sub_eq:∀γ:{γ // γ∈Γ_C},v_of γ.1=gp (w_sub γ):=
  fun γ=>(hex_w γ.1 γ.2).choose_spec
 have hw_sub_inj:Function.Injective w_sub:=fun γ₁ γ₂ hEq=>by
  apply Subtype.ext
  refine hz_inj γ₁.2 γ₂.2 ?_
  have aPv:v_of γ₁.1=v_of γ₂.1:=by rw[hw_sub_eq γ₁,hw_sub_eq γ₂,hEq]
  have h1:=hv_z γ₁.1 γ₁.2
  have h2:=hv_z γ₂.1 γ₂.2
  rw[←aPv] at h2
  have hdiff:Place.val (RatFunc L) (ge4 L K) (v_of γ₁.1)
    (algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ₂.1-z_of γ₁.1)))<1:=by
   have hrew:algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ₂.1-z_of γ₁.1)) =
     (algebraMap (RatFunc (RatFunc L)) (ge4 L K) RatFunc.X -
      algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ₁.1))) -
     (algebraMap (RatFunc (RatFunc L)) (ge4 L K) RatFunc.X -
      algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ₂.1))):=by
    rw[map_sub,map_sub];ring
   rw[hrew,sub_eq_add_neg]
   exact(Valuation.map_add _ _ _).trans_lt (max_lt h1 (by rw[Valuation.map_neg];exact h2))
  by_contra hne
  have h1':Place.val (RatFunc L) (ge4 L K) (v_of γ₁.1)
    (algebraMap (RatFunc L) (ge4 L K) (RatFunc.C (z_of γ₂.1-z_of γ₁.1)))=1:=
   Place.k4h (RatFunc L) (ge4 L K) (v_of γ₁.1)
    (mAS (sub_ne_zero.mpr (Ne.symm hne)))
  rw[h1'] at hdiff;exact lt_irrefl 1 hdiff
 have hgauss_lt:∀γ:{γ // γ∈Γ_C},
   mAo (w_sub γ) (P-(s_of γ.1).map (algebraMap L (mz9 L K))*Q) <
    WithZero.exp (-mDiv (w_sub γ)):=by
  intro γ
  have hY_lt:=hv_Y γ.1 γ.2
  rw[hw_sub_eq γ,mAn htame hG0 (w_sub γ)] at hY_lt
  change mAF (w_sub γ)
    (φ.symm (yVal-algebraMap (RatFunc L) (ge4 L K) (algebraMap L[X] (RatFunc L) (s_of γ.1))))<1 at hY_lt
  have hrew:φ.symm (yVal-algebraMap (RatFunc L) (ge4 L K) (algebraMap L[X] (RatFunc L) (s_of γ.1))) =
    algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K))
      (P-(s_of γ.1).map (algebraMap L (mz9 L K))*Q) /
     algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) Q:=by
   rw[map_sub,hY_eq,map_div₀,φ.symm_apply_apply,φ.symm_apply_apply,
    ←mAR htame hG0 (s_of γ.1),φ.symm_apply_apply,
    map_sub,map_mul]
   have hQR:algebraMap (Polynomial (mz9 L K)) (RatFunc (mz9 L K)) Q≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne
   field_simp [hQR]
  rw[hrew,map_div₀,mAH,mAH] at hY_lt
  have hQg_ne:mAo (w_sub γ) Q≠0:=
   mt (mAu (w_sub γ) Q).mp hQ_ne
  have hltQ:mAo (w_sub γ) (P-(s_of γ.1).map (algebraMap L (mz9 L K))*Q) <
    mAo (w_sub γ) Q:=(mAW hQg_ne).mp hY_lt
  rw[hmDiv_exp (w_sub γ)]
  exact lt_of_lt_of_le hltQ (le_max_right _ _)
 have hcount_from_elem:∀(e:mz9 L K) (_he0:e≠0)
   (_hle_all:∀w:Place L (mz9 L K),
    Place.val L (mz9 L K) w e≤WithZero.exp (-mDiv w))
   (T:Finset {γ // γ∈Γ_C})
   (_hlt_T:∀γ∈T,Place.val L (mz9 L K) (w_sub γ) e<WithZero.exp (-mDiv (w_sub γ))),
   (T.card:ℤ)≤ -Divisor.deg L (mz9 L K) mDiv:=by
  intro e he0 hle_all T hlt_T
  let E_div:Divisor L (mz9 L K):=k3D L (mz9 L K) e-mDiv
  have hE_nn:∀w:Place L (mz9 L K),0≤E_div w:=fun w=>by
   dsimp only[E_div]
   rw[Finsupp.sub_apply,k3E L (mz9 L K) he0 w]
   have h1:=hle_all w
   rw[Place.ggk L (mz9 L K) w he0,WithZero.exp_le_exp] at h1
   omega
  have hE_ge1:∀γ∈T,1≤E_div (w_sub γ):=fun γ hγ=>by
   dsimp only[E_div]
   rw[Finsupp.sub_apply,k3E L (mz9 L K) he0 (w_sub γ)]
   have h1:=hlt_T γ hγ
   rw[Place.ggk L (mz9 L K) (w_sub γ) he0,WithZero.exp_lt_exp] at h1
   omega
  have hdeg_E:Divisor.deg L (mz9 L K) E_div= -Divisor.deg L (mz9 L K) mDiv:=by
   dsimp only[E_div]
   rw[Divisor.k1Z,k1X L (mz9 L K) he0,zero_sub]
  rw[←hdeg_E]
  unfold Divisor.deg
  rw[Finsupp.sum]
  have hsub_supp:T.image w_sub⊆E_div.support:=by
   intro w hw
   obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hw
   exact Finsupp.mem_support_iff.mpr (by have:=hE_ge1 γ hγ;omega)
  calc (T.card:ℤ)
    = ((T.image w_sub).card:ℤ):=by rw[Finset.card_image_of_injective T hw_sub_inj]
   _= ∑_∈T.image w_sub,(1:ℤ):=by simp
   _≤ ∑w∈T.image w_sub,E_div w*(Place.deg L (mz9 L K) w:ℤ):=by
     refine Finset.sum_le_sum fun w hw=> ?_
     obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hw
     rw[Place.k1T L (mz9 L K) (w_sub γ),Nat.cast_one,mul_one]
     exact hE_ge1 γ hγ
   _≤ ∑w∈E_div.support,E_div w*(Place.deg L (mz9 L K) w:ℤ):=
     Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun w _ _=>
      mul_nonneg (hE_nn w) (Nat.cast_nonneg _)
 rw[hdeg_Y_eq]
 let val_R:mz9 L K:=
  P.eval (algebraMap L (mz9 L K) x₀) -
   algebraMap L (mz9 L K) w₀*Q.eval (algebraMap L (mz9 L K) x₀)
 by_cases hR0:val_R≠0
 · left
   let T:Finset {γ // γ∈Γ_C}:=Finset.univ.filter fun γ=>(s_of γ.1).eval x₀=w₀
   have hcard_eq:(Γ_C.filter fun γ=>(s_of γ).eval x₀=w₀).card=T.card:=by
    refine Finset.card_bij (fun γ hγ=>⟨γ,(Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
    · intro γ hγ;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hγ).2⟩
    · intro _ _ _ _ h;exact congr_arg Subtype.val h
    · intro γ hγ;exact⟨γ.1,Finset.mem_filter.mpr ⟨γ.2,(Finset.mem_filter.mp hγ).2⟩,rfl⟩
   rw[hcard_eq]
   refine hcount_from_elem val_R hR0 ?_ T ?_
   · intro w
     rw[hmDiv_exp w]
     have h1:Place.val L (mz9 L K) w (P.eval (algebraMap L (mz9 L K) x₀))≤ mAo w P:=
      mAv w P x₀
     have h2:Place.val L (mz9 L K) w
       (algebraMap L (mz9 L K) w₀*Q.eval (algebraMap L (mz9 L K) x₀))≤ mAo w Q:=by
      rw[map_mul]
      have hw₀_le:Place.val L (mz9 L K) w (algebraMap L (mz9 L K) w₀)≤1:=by
       rcases eq_or_ne w₀ 0 with rfl | hw0
       · rw[map_zero,map_zero];exact bot_le
       · rw[Place.k4h L (mz9 L K) w hw0]
      exact(mul_le_mul' hw₀_le (mAv w Q x₀)).trans (by rw[one_mul])
     change Place.val L (mz9 L K) w (P.eval (algebraMap L (mz9 L K) x₀) -
      algebraMap L (mz9 L K) w₀*Q.eval (algebraMap L (mz9 L K) x₀))≤_
     rw[sub_eq_add_neg]
     exact(Valuation.map_add _ _ _).trans
      (max_le (le_trans h1 (le_max_left _ _)) (by rw[Valuation.map_neg];exact le_trans h2 (le_max_right _ _)))
   · intro γ hγ
     have hev_eq:(s_of γ.1).eval x₀=w₀:=(Finset.mem_filter.mp hγ).2
     have hR_eq:val_R =
       (P-(s_of γ.1).map (algebraMap L (mz9 L K))*Q).eval (algebraMap L (mz9 L K) x₀):=by
      dsimp only[val_R]
      rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_map_apply,hev_eq]
     rw[hR_eq]
     exact lt_of_le_of_lt (mAv (w_sub γ) _ x₀) (hgauss_lt γ)
 · right
   push Not at hR0
   have hP_eval:P.eval (algebraMap L (mz9 L K) x₀) =
     algebraMap L (mz9 L K) w₀*Q.eval (algebraMap L (mz9 L K) x₀):=
    sub_eq_zero.mp hR0
   have hQ_eval_ne:Q.eval (algebraMap L (mz9 L K) x₀)≠0:=by
    intro hQ0
    obtain⟨A,B,hAB⟩:=hcop
    have hev:=congr_arg (Polynomial.eval (algebraMap L (mz9 L K) x₀)) hAB
    rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_one,
     hP_eval,hQ0,mul_zero,mul_zero,mul_zero,add_zero] at hev
    exact zero_ne_one hev
   let T:Finset {γ // γ∈Γ_C}:=Finset.univ.filter fun γ=>(s_of γ.1).eval x₀≠w₀
   have hcard_eq:(Γ_C.filter fun γ=>(s_of γ).eval x₀≠w₀).card=T.card:=by
    refine Finset.card_bij (fun γ hγ=>⟨γ,(Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
    · intro γ hγ;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hγ).2⟩
    · intro _ _ _ _ h;exact congr_arg Subtype.val h
    · intro γ hγ;exact⟨γ.1,Finset.mem_filter.mpr ⟨γ.2,(Finset.mem_filter.mp hγ).2⟩,rfl⟩
   rw[hcard_eq]
   refine hcount_from_elem (Q.eval (algebraMap L (mz9 L K) x₀)) hQ_eval_ne ?_ T ?_
   · intro w
     rw[hmDiv_exp w]
     exact le_trans (mAv w Q x₀) (le_max_right _ _)
   · intro γ hγ
     have hne_w₀:(s_of γ.1).eval x₀≠w₀:=(Finset.mem_filter.mp hγ).2
     have hev_diff:(P-(s_of γ.1).map (algebraMap L (mz9 L K))*Q).eval
        (algebraMap L (mz9 L K) x₀) =
       algebraMap L (mz9 L K) (w₀-(s_of γ.1).eval x₀) *
        Q.eval (algebraMap L (mz9 L K) x₀):=by
      rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_map_apply,hP_eval,map_sub];ring
     have hval_eq:Place.val L (mz9 L K) (w_sub γ) (Q.eval (algebraMap L (mz9 L K) x₀)) =
       Place.val L (mz9 L K) (w_sub γ)
        ((P-(s_of γ.1).map (algebraMap L (mz9 L K))*Q).eval
         (algebraMap L (mz9 L K) x₀)):=by
      rw[hev_diff,map_mul,
       Place.k4h L (mz9 L K) (w_sub γ) (sub_ne_zero.mpr (Ne.symm hne_w₀)),one_mul]
     rw[hval_eq]
     exact lt_of_le_of_lt (mAv (w_sub γ) _ x₀) (hgauss_lt γ)
end ZeroVertDiffStructure
end
end mAa
