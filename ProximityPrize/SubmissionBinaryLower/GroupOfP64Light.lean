import ProximityPrize.SubmissionBinaryLower.P64Charging
import ArkLib.Data.Polynomial.ResultantDegree
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uoN
open Polynomial BCHKSSubstitutionVanish usk
section Helpers
variable {F:Type} [Field F]
noncomputable def urG (Q:Polynomial (Polynomial (Polynomial F))) (x₀:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.evalRingHom (Polynomial.C x₀)) Q
noncomputable def kGf (H:Polynomial (Polynomial F)) (y z:F):F:=
 Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom z) H)
lemma zxA (A:Polynomial (Polynomial F)) (x z:F):
  Polynomial.eval x (Polynomial.map (Polynomial.evalRingHom z) A) =
   Polynomial.eval z (Polynomial.eval (Polynomial.C x) A):=by
 induction A using Polynomial.induction_on' with
 | add A B hA hB=> simp[hA,hB]
 | monomial n a=> simp[Polynomial.map_monomial,Polynomial.eval_monomial]
lemma kGl (Q:Polynomial (Polynomial (Polynomial F)))
  (P:Polynomial F) (x₀ z:F):
  Polynomial.eval x₀ (triEval Q z P) =
   kGf (urG Q x₀) (Polynomial.eval x₀ P) z:=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    Polynomial.eval x₀ (triEval (Q+R) z P) =
      Polynomial.eval x₀ (triEval Q z P) +
       Polynomial.eval x₀ (triEval R z P):=by simp[triEval,YQA]
    _=kGf (urG Q x₀) (Polynomial.eval x₀ P) z +
       kGf (urG R x₀) (Polynomial.eval x₀ P) z:=by rw[hQ,hR]
    _=kGf (urG (Q+R) x₀) (Polynomial.eval x₀ P) z:=by
       simp[urG,kGf]
 | monomial n A=>
   simp[triEval,YQA,urG,kGf,Polynomial.map_monomial,
    Polynomial.eval_monomial,zxA]
theorem kGm (c:Polynomial (Polynomial F)) (x:F) (D:ℕ)
  (h: ∀ a,(c.coeff a).natDegree<=D):(c.eval (Polynomial.C x)).natDegree<=D:=by
 rw[Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro a _
 rw[← Polynomial.C_pow]
 exact (Polynomial.natDegree_mul_le).trans (by simpa using h a)
theorem zxB [Fintype F] (p:Polynomial (RatFunc F)) (a7:p≠0)
  (hdeg:p.natDegree<Fintype.card F):
  ∃ x₀:F,Polynomial.eval (algebraMap F (RatFunc F) x₀) p≠0:=by
 by_contra hgood
 push Not at hgood
 exact a7 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
  p (FaithfulSMul.algebraMap_injective F (RatFunc F)) hgood hdeg)
theorem u7K {P H:F[X]} {m n:ℕ} {y:F}
  (hPdeg:P.natDegree<=m) (a7:H.natDegree<=n)
  (hsize:0 < m+n) (hP:P.eval y=0) (hH:H.eval y=0):
  Polynomial.resultant P H m n=0:=by
 by_cases hne:P≠0\/H≠0
 ·have a8:Polynomial.resultant P H=0:=by
   rw[Polynomial.resultant_eq_zero_iff]
   refine ⟨hne,?_⟩
   rintro ⟨a,b,hab⟩
   have heval:=congrArg (fun q:F[X]=> q.eval y) hab
   simp[Polynomial.eval_add,Polynomial.eval_mul,hP,hH] at heval
  have hm:P.natDegree+(m-P.natDegree)=m:=Nat.add_sub_of_le hPdeg
  have hn:H.natDegree+(n-H.natDegree)=n:=Nat.add_sub_of_le a7
  rw[← hm,← hn,Polynomial.resultant_add_left_deg]
  ·rw[Polynomial.resultant_add_right_deg]
   ·simp[a8]
   ·exact le_rfl
  ·exact le_rfl
 ·push Not at hne
  rcases hne with ⟨rfl,rfl⟩
  rcases m with _|m<;>rcases n with _|n<;>simp_all
end Helpers
section LemmaR
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem kGn (R G:Polynomial (Polynomial (Polynomial F)))
  (aj:Irreducible R) (hpos:0<R.natDegree) (av: ¬ R∣G)
  (DZR DZG DX:ℕ)
  (aq: ∀ j a,((R.coeff j).coeff a).natDegree<=DZR)
  (ap: ∀ j a,((G.coeff j).coeff a).natDegree<=DZG)
  (aD: ∀ j,(R.coeff j).natDegree<=DX) (aG: ∀ j,(G.coeff j).natDegree<=DX)
  (hF:(G.natDegree+R.natDegree)*DX<Fintype.card F)
  (S:Finset F) (P:F->Polynomial F)
  (hvan: ∀ z∈S,triEval R z (P z)=0/\triEval G z (P z)=0):
  S.card<=G.natDegree*DZR+R.natDegree*DZG:=by
 classical
 let m:=R.natDegree
 let n:=G.natDegree
 have a7:R.IsPrimitive:=aj.isPrimitive (by omega)
 let A:=Polynomial (Polynomial F)
 let K:=FractionRing A
 have ak:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let RK:K[X]:=R.map (algebraMap A K)
 let GK:K[X]:=G.map (algebraMap A K)
 have am:Irreducible RK:=a7.irreducible_iff_irreducible_map_fraction_map.mp aj
 have ao: ¬ RK∣GK:=fun h=> av (a7.dvd_of_fraction_map_dvd_fraction_map h)
 have hcop:IsCoprime RK GK:=by
  by_contra hnot
  exact ao ((am.dvd_iff_not_isCoprime).2 hnot)
 have aA:RK.resultant GK≠0:=Polynomial.resultant_ne_zero RK GK hcop
 have ab:RK.natDegree=m:=Polynomial.natDegree_map_eq_of_injective ak R
 have a9:GK.natDegree=n:=Polynomial.natDegree_map_eq_of_injective ak G
 have aC:Polynomial.resultant R G m n≠0:=by
  intro hz
  apply aA
  have ai:=Polynomial.resultant_map_map R G m n (algebraMap A K)
  rw[hz,map_zero] at ai
  change RK.resultant GK RK.natDegree GK.natDegree=0
  rw[ab,a9]
  exact ai
 have a8:(Polynomial.resultant R G m n).natDegree<=n*DX+m*DX:=
  Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R G m n DX DX aD aG
 let g:Polynomial F →+* RatFunc F:=algebraMap _ _
 have hg:Function.Injective g:=IsFractionRing.injective _ _
 have aB:(Polynomial.resultant R G m n).map g≠0:=(Polynomial.map_ne_zero_iff hg).mpr aC
 have aw:((Polynomial.resultant R G m n).map g).natDegree<Fintype.card F:=by
  rw[Polynomial.natDegree_map_eq_of_injective hg]
  calc
   _<=n*DX+m*DX:=a8
   _=(n+m)*DX:=by ring
   _<_:=hF
 obtain ⟨x₁,hx₁⟩:=zxB _ aB aw
 let Res₁:Polynomial F:=(Polynomial.resultant R G m n).eval (Polynomial.C x₁)
 have hRes₁:Res₁≠0:=by
  intro hz
  apply hx₁
  rw[← Polynomial.eval₂_eq_eval_map]
  have aF:g (Polynomial.C x₁)=algebraMap F (RatFunc F) x₁:=by simp[g]
  rw[← aF,Polynomial.eval₂_hom]
  change g Res₁=0
  rw[hz,map_zero]
 have hRes₁eq:Res₁=Polynomial.resultant (urG R x₁) (urG G x₁) m n:=by
  simp only[Res₁,urG]
  rw[← Polynomial.coe_evalRingHom,← Polynomial.resultant_map_map]
 have aq': ∀ j,((urG R x₁).coeff j).natDegree<=DZR:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact kGm _ x₁ DZR (aq j)
 have ap': ∀ j,((urG G x₁).coeff j).natDegree<=DZG:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact kGm _ x₁ DZG (ap j)
 have hRes₁deg:Res₁.natDegree<=n*DZR+m*DZG:=by
  rw[hRes₁eq]
  exact Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ m n DZR DZG aq' ap'
 have al: ∀ z∈S,Res₁.eval z=0:=by
  intro z hz
  rw[hRes₁eq,← Polynomial.coe_evalRingHom,← Polynomial.resultant_map_map]
  apply u7K (y:=(P z).eval x₁)
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·omega
  ·have h:=kGl R (P z) x₁ z
   rw[(hvan z hz).1] at h
   simpa [kGf] using h.symm
  ·have h:=kGl G (P z) x₁ z
   rw[(hvan z hz).2] at h
   simpa [kGf] using h.symm
 calc
  S.card<=Res₁.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hRes₁]
    exact al z hz
  _<=Res₁.roots.card:=Multiset.toFinset_card_le _
  _<=Res₁.natDegree:=Polynomial.card_roots' _
  _<=n*DZR+m*DZG:=hRes₁deg
end LemmaR
section Pairs
variable {F:Type} [Field F] [Fintype F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
omit [Fintype F] in
theorem zxC (Q R:Tri) (hR:R∈factors Q)
  (h0:R.natDegree=0) (z:F) (P:F[X]) (a9:triEval R z P=0):
  YQA Q z=0:=by
 have a8:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have a7:YQA R z=0:=by
  have:triEval R z P=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[a8]
   simp[triEval,YQA]
  rw[this] at a9
  rw[a8]
  simp[YQA,a9]
 obtain ⟨c,hc⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp hR)
 rw[hc,← YQP,map_mul,YQP,a7,zero_mul]
omit [Fintype F] in
theorem zxD (Q R G:Tri) (hR:R∈factors Q) (hG:G∈factors Q) (a7:R≠G):
  ¬ R∣G:=by
 intro hdvd
 have hR':=Multiset.mem_toFinset.mp hR
 have hG':=Multiset.mem_toFinset.mp hG
 have a8:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R hR').irreducible
 have a9:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) G hG').irreducible
 have h:=normalize_eq_normalize hdvd (a8.dvd_symm a9 hdvd)
 rw[UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) R hR',
  UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) G hG'] at h
 exact a7 h
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma kGo (R:Tri) (j a:ℕ):
  ((R.coeff j).coeff a).natDegree<=ucT.YZ.uiM R 1:=by
 by_cases hj:R.coeff j=0
 ·simp[hj]
 ·have h1:=ucT.YZ.ukg R 1 j hj
  have h2:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (R.coeff j) a
  omega
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma u32 (R:Tri) (k j:ℕ):
  (R.coeff j).natDegree<=ucT.Weighted.ubm R k:=by
 by_cases hj:R.coeff j=0
 ·simp[hj]
 ·have:=ucT.Weighted.ukg R k j hj
  omega
noncomputable def zxx (Q:Tri) (S:Finset F) (P:F->F[X]) (e:Tri × Tri):Finset F:=
 (YQE Q S P).filter fun z=> triEval e.1 z (P z)=0/\triEval e.2 z (P z)=0
theorem kGu (Q:Tri) (hQ:Q≠0) (k:ℕ)
  (hF:2*Q.natDegree*ucT.Weighted.ubm Q k<Fintype.card F)
  (S:Finset F) (P:F->F[X]):
  (YQE Q S P).card<=Q.natDegree*ucT.YZ.uiM Q 1:=by
 classical
 set s:=factors Q
 set hR:Tri->ℕ:=fun R=> R.natDegree
 set dR:Tri->ℕ:=fun R=> ucT.YZ.uiM R 1
 set wQ:=ucT.Weighted.ubm Q k
 have ai: ∀ R∈s,hR R<=Q.natDegree:=fun R hR'=>
  (Finset.single_le_sum (f:=hR) (fun _ _=> Nat.zero_le _) hR').trans (YR0 Q hQ)
 have aj: ∀ R∈s,ucT.Weighted.ubm R k<=wQ:=fun R hR'=>
  (Finset.single_le_sum (f:=fun R=> ucT.Weighted.ubm R k)
   (fun _ _=> Nat.zero_le _) hR').trans (YRd Q hQ k)
 have al: ∀ e∈s.offDiag,(zxx Q S P e).card<=hR e.2*dR e.1+hR e.1*dR e.2:=by
  rintro ⟨R,G⟩ he
  rw[Finset.mem_offDiag] at he
  obtain ⟨a7,a8,a9⟩:=he
  by_cases h0:R.natDegree=0
  ·have:zxx Q S P (R,G) = ∅ :=by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    simp only[zxx,YQE,Finset.mem_filter] at hz
    exact hz.1.2.1 (zxC Q R a7 h0 z (P z) hz.2.1)
   simp[this]
  have aq:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp a7)).irreducible
  apply kGn R G aq (by omega) (zxD Q R G a7 a8 a9) _ _ wQ
   (kGo R) (kGo G)
   (fun j=> (u32 R k j).trans (aj R a7))
   (fun j=> (u32 G k j).trans (aj G a8))
  ·have h1:=ai R a7
   have h2:=ai G a8
   calc
    (G.natDegree+R.natDegree)*wQ<=(2*Q.natDegree)*wQ:=
      Nat.mul_le_mul_right _ (by simp only[hR] at h1 h2;omega)
    _<_:=hF
  ·intro z hz
   simp only[zxx,Finset.mem_filter] at hz
   exact hz.2
 have hdouble:2*(YQE Q S P).card<= ∑ e∈s.offDiag,(zxx Q S P e).card:=by
  have ab: ∀ e∈s.offDiag,(zxx Q S P e).card =
    ∑ z∈YQE Q S P,
     if triEval e.1 z (P z)=0/\triEval e.2 z (P z)=0 then 1 else 0:=by
   intro e _
   rw[zxx,Finset.card_filter]
  rw[Finset.sum_congr rfl ab,Finset.sum_comm,
   show 2*(YQE Q S P).card = ∑ z∈YQE Q S P,2 by simp[mul_comm]]
  apply Finset.sum_le_sum
  intro z hz
  rw[← Finset.card_filter]
  have hz':=hz
  simp only[YQE,Finset.mem_filter] at hz'
  obtain ⟨_,_,R,a7,G,a8,a9,ap,av⟩:=hz'
  have hsub:({(R,G),(G,R)}:Finset (Tri × Tri)) ⊆
    s.offDiag.filter fun e=> triEval e.1 z (P z)=0/\triEval e.2 z (P z)=0:=by
   intro e he
   simp only[Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl|rfl
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact ⟨⟨a7,a8,a9⟩,ap,av⟩
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact ⟨⟨a8,a7,Ne.symm a9⟩,av,ap⟩
  have ak:({(R,G),(G,R)}:Finset (Tri × Tri)).card=2:=by
   rw[Finset.card_pair]
   intro h
   exact a9 (Prod.ext_iff.mp h).1
  rw[← ak]
  exact Finset.card_le_card hsub
 have ao: ∑ e∈s.offDiag,(hR e.2*dR e.1+hR e.1*dR e.2) =
   2 * ∑ e∈s.offDiag,hR e.2*dR e.1:=by
  rw[Finset.sum_add_distrib,two_mul]
  congr 1
  apply Finset.sum_nbij' Prod.swap Prod.swap
  ·intro e he
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at he ⊢
   exact ⟨he.2.1,he.1,fun h=> he.2.2 h.symm⟩
  ·intro e he
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at he ⊢
   exact ⟨he.2.1,he.1,fun h=> he.2.2 h.symm⟩
  ·intro e _;rfl
  ·intro e _;rfl
  ·intro e _;rfl
 have hoff: ∑ e∈s.offDiag,hR e.2*dR e.1<=(∑ R∈s,hR R) * ∑ R∈s,dR R:=by
  calc
   ∑ e∈s.offDiag,hR e.2*dR e.1<= ∑ e∈s ×ˢ s,hR e.2*dR e.1:=
     Finset.sum_le_sum_of_subset_of_nonneg (fun e he=> by
      rw[Finset.mem_offDiag] at he
      exact Finset.mem_product.mpr ⟨he.1,he.2.1⟩) (by simp)
   _=(∑ R∈s,hR R) * ∑ R∈s,dR R:=by
     rw[Finset.sum_product]
     simp only[← Finset.sum_mul,← Finset.mul_sum]
 have hb:=Finset.sum_le_sum al
 have hmul:(∑ R∈s,hR R) * ∑ R∈s,dR R<=Q.natDegree*ucT.YZ.uiM Q 1:=
  Nat.mul_le_mul (YR0 Q hQ) (sum_yz_le Q hQ 1)
 rw[ao] at hb
 omega
end Pairs
end uoN
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace unf
open Polynomial BCHKSSubstitutionVanish ucV uoN
section Line
variable {F:Type} [Field F]
noncomputable def kGc (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  F[X]:=
 (urG G x).eval y
lemma zxE (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]) (z:F):
  (kGc G x y).eval z=kGf (urG G x) (y.eval z) z:=by
 unfold kGc kGf
 rw[eval_map,← coe_evalRingHom,← Polynomial.eval₂_hom]
lemma zxF (G:Polynomial (Polynomial (Polynomial F))) (x z:F) (y P:F[X])
  (h0:triEval G z P=0) (a7:P.eval x=y.eval z):(kGc G x y).eval z=0:=by
 rw[zxE,← a7,← kGl,h0,eval_zero]
lemma kGt (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  kGc G x y=((YQz G x y).coeff 0).coeff 0:=by
 rw[YQM,coeff_zero_eq_eval_zero,eval_comp]
 simp[kGc,evalXAt,urG]
lemma zxG {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F)
  (y:F[X]):kGc G x y=0↔0<lineOrd G x y:=by
 rw[kGt,← Nat.one_le_iff_ne_zero.trans (Nat.pos_iff_ne_zero.symm),
  ← YQC hG]
 constructor
 ·intro h a b hab
  have ha:a=0:=by omega
  have hb:b=0:=by omega
  subst ha hb
  exact h
 ·intro h
  exact h 0 0 (by omega)
end Line
section Counts
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
noncomputable def lam (ω:ι ↪ F) (y:ι->F[X]) (R:Polynomial (Polynomial (Polynomial F))):
  Finset ι:=
 Finset.univ.filter fun i=> 0<lineOrd R (ω i) (y i)
theorem kGv (ω:ι ↪ F) (y:ι->F[X])
  (R:Polynomial (Polynomial (Polynomial F))) (hR:R≠0) (d:ℕ)
  (hdeg: ∀ i,(kGc R (ω i) (y i)).natDegree<=d) (Vs:Finset F) (P:F->F[X])
  (Az:F->Finset ι) (h0: ∀ z∈Vs,triEval R z (P z)=0)
  (a7: ∀ z∈Vs,∀ i∈Az z,(P z).eval (ω i)=(y i).eval z):
  ∑ z∈Vs,(Az z \ lam ω y R).card<=
   (Finset.univ \ lam ω y R).card*d:=by
 classical
 have a8: ∑ z∈Vs,(Az z \ lam ω y R).card =
   ∑ i∈Finset.univ \ lam ω y R,(Vs.filter fun z=> i∈Az z).card:=by
  have h1: ∀ z,(Az z \ lam ω y R).card =
    ∑ i∈Finset.univ \ lam ω y R,if i∈Az z then 1 else 0:=by
   intro z
   rw[← Finset.card_filter]
   congr 1
   ext i
   simp[and_comm]
  have h2: ∀ i,(Vs.filter fun z=> i∈Az z).card =
    ∑ z∈Vs,if i∈Az z then 1 else 0:=fun i=> Finset.card_filter _ _
  simp only[h1,h2]
  exact Finset.sum_comm
 rw[a8,← smul_eq_mul]
 apply Finset.sum_le_card_nsmul
 intro i hi
 have hg:kGc R (ω i) (y i)≠0:=by
  rw[Ne,zxG hR]
  simpa [lam] using hi
 calc
  (Vs.filter fun z=> i∈Az z).card<=(kGc R (ω i) (y i)).roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Finset.mem_filter] at hz
    rw[Multiset.mem_toFinset,mem_roots hg,IsRoot.def]
    exact zxF R (ω i) z (y i) (P z) (h0 z hz.1) (a7 z hz.1 i hz.2)
  _<=(kGc R (ω i) (y i)).roots.card:=Multiset.toFinset_card_le _
  _<=(kGc R (ω i) (y i)).natDegree:=card_roots' _
  _<=_:=hdeg i
end Counts
section FullLine
variable {F:Type} [Field F] [DecidableEq F]
theorem zxH {R:Polynomial (Polynomial (Polynomial F))} (a8:Irreducible R)
  (ai:1<=R.natDegree) (x:F) (y:F[X]) (a9:lineOrd R x y=R.natDegree):
  ∃ c:F[X],c≠0/\c.natDegree<=ucT.YZ.uiM R 1/\
   evalXAt R x=C c*((Polynomial.X:Polynomial (Polynomial F))-C y)^R.natDegree:=by
 have ak:R≠0:=a8.ne_zero
 have hE:evalXAt R x≠0:=YQW a8 ai x
 set h:=R.natDegree
 set E':=(evalXAt R x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)
 have aj:=(YQC ak x y h).mpr a9.ge
 have hE'deg:E'.natDegree<=h:=by
  simp only[E',natDegree_comp,natDegree_X_add_C,mul_one]
  exact natDegree_map_le
 have hE':E'=C (E'.coeff h)*(Polynomial.X:Polynomial (Polynomial F))^h:=by
  refine Polynomial.ext_iff.2 fun b=> ?_
  rw[coeff_C_mul_X_pow]
  split_ifs with hb
  ·rw[hb]
  ·rcases Nat.lt_or_gt_of_ne hb with hlt|hgt
   ·have:=aj 0 b (by omega)
    rwa [YQM] at this
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 have a7:evalXAt R x=C (E'.coeff h)*((Polynomial.X:Polynomial (Polynomial F))-C y)^h:=by
  have ab:evalXAt R x=E'.comp ((Polynomial.X:Polynomial (Polynomial F))-C y):=by
   simp only[E',comp_assoc]
   simp
  rw[ab,hE']
  simp[mul_comp]
 refine ⟨E'.coeff h,?_,?_,a7⟩
 ·intro h0
  apply hE
  rw[a7,h0]
  simp
 ·have hc:E'.coeff h=(evalXAt R x).coeff h:=by
   rw[a7,coeff_C_mul]
   have:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).coeff h=1:=by
    have hm:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).Monic:=(monic_X_sub_C y).pow h
    have hd:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).natDegree=h:=by
     rw[natDegree_pow,natDegree_X_sub_C,mul_one]
    have:=hm.coeff_natDegree
    rwa [hd] at this
   rw[this,mul_one]
  rw[hc]
  simp only[evalXAt,coeff_map,coe_evalRingHom]
  calc
   ((R.coeff h).eval (C x)).natDegree<=Polynomial.Bivariate.degreeX (R.coeff h):=
     kGm _ x _
      (fun a=> Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a)
   _<=ucT.YZ.uiM R 1:=by
     by_cases hj:R.coeff h=0
     ·simp[hj,Polynomial.Bivariate.degreeX]
     ·have:=ucT.YZ.ukg R 1 h hj
      omega
theorem kGw {ι:Type} [DecidableEq ι] (ω:ι ↪ F) (y:ι->F[X])
  {R:Polynomial (Polynomial (Polynomial F))} (ab:Irreducible R) (a9:1<=R.natDegree)
  (i:ι) (a8:lineOrd R (ω i) (y i)=R.natDegree) (Vs:Finset F) (P:F->F[X])
  (Az:F->Finset ι) (h0: ∀ z∈Vs,triEval R z (P z)=0)
  (ak: ∀ z∈Vs,(P z).eval (ω i)=(y i).eval z->i∈Az z):
  (Vs.filter fun z=> i ∉ Az z).card<=ucT.YZ.uiM R 1:=by
 classical
 obtain ⟨c,aj,a7,ai⟩:=zxH ab a9 (ω i) (y i) a8
 calc
  (Vs.filter fun z=> i ∉ Az z).card<=c.roots.toFinset.card:=by
   apply Finset.card_le_card
   intro z hz
   rw[Finset.mem_filter] at hz
   rw[Multiset.mem_toFinset,mem_roots aj,IsRoot.def]
   by_contra hcz
   apply hz.2
   apply ak z hz.1
   have h1:=kGl R (P z) (ω i) z
   rw[h0 z hz.1,eval_zero] at h1
   have h2:urG R (ω i)=evalXAt R (ω i):=rfl
   rw[h2,ai] at h1
   simp only[kGf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
    map_C,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_sub,eval_X] at h1
   have:=(mul_eq_zero.mp h1.symm).resolve_left hcz
   exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp this)
  _<=c.roots.card:=Multiset.toFinset_card_le _
  _<=c.natDegree:=card_roots' _
  _<=_:=a7
end FullLine
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def dXPoly (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem coeff_dXPoly (f:Polynomial (Polynomial A)) (j:ℕ):
  (dXPoly f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[dXPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases hj:j∈f.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro b _ hb
   simp[hb]
  ·intro h
   exact absurd hj h
 ·rw[Finset.sum_eq_zero]
  ·rw[Polynomial.notMem_support_iff.mp hj,Polynomial.derivative_zero]
  ·intro b hb
   have:b≠j:=fun h=> hj (h ▸ hb)
   simp[this]
theorem zxz (f:Polynomial (Polynomial A)):
  (dXPoly f).natDegree<=f.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[coeff_dXPoly,Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj),
  Polynomial.derivative_zero]
theorem zxy {B:Type*} [CommRing B] (φ:A →+* B) (f:Polynomial (Polynomial A)):
  (dXPoly f).map (Polynomial.mapRingHom φ) =
   dXPoly (f.map (Polynomial.mapRingHom φ)):=by
 refine Polynomial.ext_iff.2 fun j=> ?_
 simp[Polynomial.coeff_map,Polynomial.derivative_map]
theorem zxI
  (f:Polynomial (Polynomial A)) (P:Polynomial A) (hf:f.derivative=0):
  Polynomial.derivative (f.eval P)=(dXPoly f).eval P:=by
 rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree),
  Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (zxz f)
   (Nat.lt_succ_self f.natDegree)),
  Polynomial.derivative_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Polynomial.derivative_mul,coeff_dXPoly]
 have a7:f.coeff j*Polynomial.derivative (P^j)=0:=by
  cases j with
  | zero=> simp
  | succ i=>
   have h:=congrArg (fun g=> g.coeff i) hf
   simp only[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h
   rw[Polynomial.derivative_pow]
   calc
    f.coeff (i+1) *
      (Polynomial.C ((↑(i+1):A))*P^(i+1-1)*Polynomial.derivative P) =
     (f.coeff (i+1)*(↑i+1))*(P^(i+1-1)*Polynomial.derivative P):=by
      rw[Polynomial.C_eq_natCast]
      push_cast
      ring
    _=0:=by rw[h,zero_mul]
 rw[a7,add_zero]
end DerivX
section Dead
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem zxJ (R:Polynomial (Polynomial (Polynomial F)))
  (hX:dXPoly R≠0):
  Polynomial.Bivariate.degreeX (dXPoly R)<Polynomial.Bivariate.degreeX R:=by
 classical
 obtain ⟨j₀,hj₀⟩:=Polynomial.support_nonempty.mpr hX
 have a9: ∀ j∈(dXPoly R).support,
   ((dXPoly R).coeff j).natDegree<Polynomial.Bivariate.degreeX R:=by
  intro j hj
  have a7:(dXPoly R).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  rw[coeff_dXPoly] at a7 ⊢
  have hc:R.coeff j≠0:=by
   intro hz
   rw[hz,Polynomial.derivative_zero] at a7
   exact a7 rfl
  have hdeg:(R.coeff j).natDegree≠0:=by
   intro hz
   apply a7
   rw[Polynomial.eq_C_of_natDegree_eq_zero hz,Polynomial.derivative_C]
  have h1:=Polynomial.natDegree_derivative_lt hdeg
  have h2:(R.coeff j).natDegree<=Polynomial.Bivariate.degreeX R:=by
   unfold Polynomial.Bivariate.degreeX
   exact Finset.le_sup (f:=fun n=> (R.coeff n).natDegree)
    (Polynomial.mem_support_iff.mpr hc)
  omega
 have a8:0<Polynomial.Bivariate.degreeX R:=by
  have:=a9 j₀ hj₀
  omega
 unfold Polynomial.Bivariate.degreeX
 exact (Finset.sup_lt_iff (by exact a8)).mpr a9
theorem zxK (R:Polynomial (Polynomial (Polynomial F)))
  (hX:dXPoly R≠0): ¬ R∣dXPoly R:=by
 rintro ⟨M,hM⟩
 have hR:R≠0:=by
  rintro rfl
  simp at hM
  exact hX hM
 have a7:M≠0:=by
  rintro rfl
  simp at hM
  exact hX hM
 have hdeg:=Polynomial.Bivariate.degreeX_mul R M hR a7
 rw[← hM] at hdeg
 have:=zxJ R hX
 omega
theorem kGs (R:Polynomial (Polynomial (Polynomial F)))
  (aj:Irreducible R) (ai:0<R.natDegree) (hY:R.derivative=0)
  (hX:dXPoly R≠0) (DX:ℕ) (a8: ∀ j,(R.coeff j).natDegree<=DX)
  (hF:2*R.natDegree*DX<Fintype.card F) (S:Finset F) (P:F->Polynomial F)
  (hvan: ∀ z∈S,triEval R z (P z)=0):
  S.card<=2*R.natDegree*ucT.YZ.uiM R 1:=by
 classical
 have a9: ∀ z∈S,triEval (dXPoly R) z (P z)=0:=by
  intro z hz
  have h0:=hvan z hz
  have ap:(R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))).derivative=0:=by
   rw[Polynomial.derivative_map,hY,Polynomial.map_zero]
  have a7:=zxI
   (R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))) (P z) ap
  rw[← zxy] at a7
  unfold triEval YQA at h0 ⊢
  rw[← a7,h0,Polynomial.derivative_zero]
 have ab: ∀ j a,((R.coeff j).coeff a).natDegree<=ucT.YZ.uiM R 1:=
  kGo R
 have ak: ∀ j a,(((dXPoly R).coeff j).coeff a).natDegree<=
   ucT.YZ.uiM R 1:=by
  intro j a
  rw[coeff_dXPoly,Polynomial.coeff_derivative]
  calc
   ((R.coeff j).coeff (a+1)*(↑a+1)).natDegree<=
     ((R.coeff j).coeff (a+1)).natDegree+((↑a+1:Polynomial F)).natDegree:=
    Polynomial.natDegree_mul_le
   _<=ucT.YZ.uiM R 1+0:=by
    apply Nat.add_le_add (ab j (a+1))
    rw[show ((↑a+1:Polynomial F))=Polynomial.C ((↑a+1:F)) by simp]
    simp
   _=_:=by simp
 have ao: ∀ j,((dXPoly R).coeff j).natDegree<=DX:=by
  intro j
  rw[coeff_dXPoly]
  exact (Polynomial.natDegree_derivative_le _).trans (by have:=a8 j;omega)
 have am:=zxz R
 have hcard:=kGn R (dXPoly R) aj ai (zxK R hX) _ _ DX ab ak
  a8 ao (by nlinarith) S P (fun z hz=> ⟨hvan z hz,a9 z hz⟩)
 have:=Nat.mul_le_mul_right (ucT.YZ.uiM R 1) am
 nlinarith
end Dead
end unf
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uzz
open Polynomial ReedSolomon ReedSolomon.HiddenDerivative
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
lemma u4u {p:F[X]} {c D:ℕ} (h:p.degree<c) (hc:c<=D+1):
  p.natDegree<=D:=by
 by_cases hp:p=0
 ·simp[hp]
 ·have:=(natDegree_lt_iff_degree_lt hp).mpr h
  omega
end uzz
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3e
open Polynomial BCHKSSubstitutionVanish ucV unf uzz uiw
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
noncomputable def kGj (u₀ u₁:ι->F) (i:ι):F[X]:=
 (Polynomial.C (u₀ i):F[X])+Polynomial.X*Polynomial.C (u₁ i)
