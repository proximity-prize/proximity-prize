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
noncomputable def urG (Q:Polynomial (Polynomial (Polynomial F))) (AFb:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.evalRingHom (Polynomial.C AFb)) Q
noncomputable def Dao (H:Polynomial (Polynomial F)) (y z:F):F:=
 Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom z) H)
lemma SBH (A:Polynomial (Polynomial F)) (x z:F):
  Polynomial.eval x (Polynomial.map (Polynomial.evalRingHom z) A)=
   Polynomial.eval z (Polynomial.eval (Polynomial.C x) A):=by
 induction A using Polynomial.induction_on' with
 | add A B hA hB=>simp[hA,hB]
 | monomial n a=>simp[Polynomial.map_monomial,Polynomial.eval_monomial]
lemma G2N (Q:Polynomial (Polynomial (Polynomial F)))
  (P:Polynomial F) (AFb z:F):
  Polynomial.eval AFb (triEval Q z P)=
   Dao (urG Q AFb) (Polynomial.eval AFb P) z:=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    Polynomial.eval AFb (triEval (Q+R) z P)=
      Polynomial.eval AFb (triEval Q z P)+
       Polynomial.eval AFb (triEval R z P):=by simp[triEval,BFx]
    _=Dao (urG Q AFb) (Polynomial.eval AFb P) z+
       Dao (urG R AFb) (Polynomial.eval AFb P) z:=by rw[hQ,hR]
    _=Dao (urG (Q+R) AFb) (Polynomial.eval AFb P) z:=by
       simp[urG,Dao]
 | monomial n A=>
   simp[triEval,BFx,urG,Dao,Polynomial.map_monomial,
    Polynomial.eval_monomial,SBH]
theorem G3G (c:Polynomial (Polynomial F)) (x:F) (D:ℕ)
  (h:∀ a,(c.coeff a).natDegree≤D):(c.eval (Polynomial.C x)).natDegree≤D:=by
 rw[Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro a _
 rw[← Polynomial.C_pow]
 exact (Polynomial.natDegree_mul_le).trans (by simpa using h a)
theorem SCJ [Fintype F] (p:Polynomial (RatFunc F)) (UA:p≠0)
  (AOH:p.natDegree<Fintype.card F):
  ∃ AFb:F,Polynomial.eval (algebraMap F (RatFunc F) AFb) p≠0:=by
 by_contra Dof
 push Not at Dof
 exact UA (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
  p (FaithfulSMul.algebraMap_injective F (RatFunc F)) Dof AOH)
theorem u7K {P H:F[X]} {m n:ℕ} {y:F}
  (Azg:P.natDegree≤m) (DFg:H.natDegree≤n)
  (CjN:0<m+n) (hP:P.eval y=0) (hH:H.eval y=0):
  Polynomial.resultant P H m n=0:=by
 by_cases UA:P≠0∨H≠0
 ·have I8Z:Polynomial.resultant P H=0:=by
   rw[Polynomial.resultant_eq_zero_iff]
   refine ⟨UA,?_⟩
   rintro ⟨a,b,hab⟩
   have FKJ:=congrArg (fun q:F[X]=>q.eval y) hab
   simp[Polynomial.eval_add,Polynomial.eval_mul,hP,hH] at FKJ
  have hm:P.natDegree+(m-P.natDegree)=m:=Nat.add_sub_of_le Azg
  have hn:H.natDegree+(n-H.natDegree)=n:=Nat.add_sub_of_le DFg
  rw[← hm,← hn,Polynomial.resultant_add_left_deg]
  ·rw[Polynomial.resultant_add_right_deg]
   ·simp[I8Z]
   ·exact le_rfl
  ·exact le_rfl
 ·push Not at UA
  rcases UA with ⟨rfl,rfl⟩
  rcases m with _ | m<;>rcases n with _ | n<;>simp_all
end Helpers
section LemmaR
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem IAl (R G:Polynomial (Polynomial (Polynomial F)))
  (ADE:Irreducible R) (AGG:0<R.natDegree) (CDI:¬ R∣G)
  (DZR DZG DX:ℕ)
  (K4:∀ j a,((R.coeff j).coeff a).natDegree≤DZR)
  (Lq:∀ j a,((G.coeff j).coeff a).natDegree≤DZG)
  (hXR:∀ j,(R.coeff j).natDegree≤DX) (hXG:∀ j,(G.coeff j).natDegree≤DX)
  (hF:(G.natDegree+R.natDegree)*DX<Fintype.card F)
  (S:Finset F) (P:F→Polynomial F)
  (Amv:∀ z∈S,triEval R z (P z)=0∧triEval G z (P z)=0):
  S.card≤G.natDegree*DZR+R.natDegree*DZG:=by
 classical
 let m:=R.natDegree
 let n:=G.natDegree
 have CMj:R.IsPrimitive:=ADE.isPrimitive (by omega)
 let A:=Polynomial (Polynomial F)
 let K:=FractionRing A
 have hinj:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let RK:K[X]:=R.map (algebraMap A K)
 let GK:K[X]:=G.map (algebraMap A K)
 have Ai0:Irreducible RK:=CMj.irreducible_iff_irreducible_map_fraction_map.mp ADE
 have IuV:¬ RK∣GK:=fun h=>CDI (CMj.dvd_of_fraction_map_dvd_fraction_map h)
 have BHW:IsCoprime RK GK:=by
  by_contra hnot
  exact IuV ((Ai0.dvd_iff_not_isCoprime).2 hnot)
 have FKV:RK.resultant GK≠0:=Polynomial.resultant_ne_zero RK GK BHW
 have L8:RK.natDegree=m:=Polynomial.natDegree_map_eq_of_injective hinj R
 have L7:GK.natDegree=n:=Polynomial.natDegree_map_eq_of_injective hinj G
 have D7H:Polynomial.resultant R G m n≠0:=by
  intro hz
  apply FKV
  have Clf:=Polynomial.resultant_map_map R G m n (algebraMap A K)
  rw[hz,map_zero] at Clf
  change RK.resultant GK RK.natDegree GK.natDegree=0
  rw[L8,L7]
  exact Clf
 have L5:(Polynomial.resultant R G m n).natDegree≤n*DX+m*DX:=
  Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R G m n DX DX hXR hXG
 let g:Polynomial F→+*RatFunc F:=algebraMap _ _
 have hg:Function.Injective g:=IsFractionRing.injective _ _
 have I8U:(Polynomial.resultant R G m n).map g≠0:=(Polynomial.map_ne_zero_iff hg).mpr D7H
 have FKS:((Polynomial.resultant R G m n).map g).natDegree<Fintype.card F:=by
  rw[Polynomial.natDegree_map_eq_of_injective hg]
  calc
   _≤n*DX+m*DX:=L5
   _=(n+m)*DX:=by ring
   _<_:=hF
 obtain ⟨ALm,hx₁⟩:=SCJ _ I8U FKS
 let K2:Polynomial F:=(Polynomial.resultant R G m n).eval (Polynomial.C ALm)
 have L6:K2≠0:=by
  intro hz
  apply hx₁
  rw[← Polynomial.eval₂_eq_eval_map]
  have heq:g (Polynomial.C ALm)=algebraMap F (RatFunc F) ALm:=by simp[g]
  rw[← heq,Polynomial.eval₂_hom]
  change g K2=0
  rw[hz,map_zero]
 have K5:K2=Polynomial.resultant (urG R ALm) (urG G ALm) m n:=by
  simp only[K2,urG]
  rw[← Polynomial.coe_evalRingHom,← Polynomial.resultant_map_map]
 have LI:∀ j,((urG R ALm).coeff j).natDegree≤DZR:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact G3G _ ALm DZR (K4 j)
 have LC:∀ j,((urG G ALm).coeff j).natDegree≤DZG:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact G3G _ ALm DZG (Lq j)
 have Kj:K2.natDegree≤n*DZR+m*DZG:=by
  rw[K5]
  exact Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ m n DZR DZG LI LC
 have D25:∀ z∈S,K2.eval z=0:=by
  intro z hz
  rw[K5,← Polynomial.coe_evalRingHom,← Polynomial.resultant_map_map]
  apply u7K (y:=(P z).eval ALm)
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·omega
  ·have h:=G2N R (P z) ALm z
   rw[(Amv z hz).1] at h
   simpa [Dao] using h.symm
  ·have h:=G2N G (P z) ALm z
   rw[(Amv z hz).2] at h
   simpa [Dao] using h.symm
 calc
  S.card≤K2.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Multiset.mem_toFinset,Polynomial.mem_roots L6]
    exact D25 z hz
  _≤K2.roots.card:=Multiset.toFinset_card_le _
  _≤K2.natDegree:=Polynomial.card_roots' _
  _≤n*DZR+m*DZG:=Kj
end LemmaR
section Pairs
variable {F:Type} [Field F] [Fintype F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
omit [Fintype F] in
theorem SyE (Q R:Tri) (hR:R∈factors Q)
  (h0:R.natDegree=0) (z:F) (P:F[X]) (hRz:triEval R z P=0):
  BFx Q z=0:=by
 have hRC:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have Gcf:BFx R z=0:=by
  have:triEval R z P=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[hRC]
   simp[triEval,BFx]
  rw[this] at hRz
  rw[hRC]
  simp[BFx,hRz]
 obtain ⟨c,hc⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp hR)
 rw[hc,← IDx,map_mul,IDx,Gcf,zero_mul]
omit [Fintype F] in
theorem STq (Q R G:Tri) (hR:R∈factors Q) (hG:G∈factors Q) (UA:R≠G):
  ¬ R∣G:=by
 intro AuL
 have hR':=Multiset.mem_toFinset.mp hR
 have K9:=Multiset.mem_toFinset.mp hG
 have Lg:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R hR').irreducible
 have LR:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) G K9).irreducible
 have h:=normalize_eq_normalize AuL (Lg.dvd_symm LR AuL)
 rw[UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) R hR',
  UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) G K9] at h
 exact UA h
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma IA2 (R:Tri) (j a:ℕ):
  ((R.coeff j).coeff a).natDegree≤ucT.YZ.uiM R 1:=by
 by_cases hj:R.coeff j=0
 ·simp[hj]
 ·have h1:=ucT.YZ.ukg R 1 j hj
  have h2:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (R.coeff j) a
  omega
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma u32 (R:Tri) (k j:ℕ):
  (R.coeff j).natDegree≤ucT.Weighted.Vi R k:=by
 by_cases hj:R.coeff j=0
 ·simp[hj]
 ·have:=ucT.Weighted.ukg R k j hj
  omega
noncomputable def FG1 (Q:Tri) (S:Finset F) (P:F→F[X]) (e:Tri × Tri):Finset F:=
 (Cw9 Q S P).filter fun z=>triEval e.1 z (P z)=0∧triEval e.2 z (P z)=0
theorem Rk5 (Q:Tri) (hQ:Q≠0) (k:ℕ)
  (hF:2*Q.natDegree*ucT.Weighted.Vi Q k<Fintype.card F)
  (S:Finset F) (P:F→F[X]):
  (Cw9 Q S P).card≤Q.natDegree*ucT.YZ.uiM Q 1:=by
 classical
 set s:=factors Q
 set hR:Tri→ℕ:=fun R=>R.natDegree
 set dR:Tri→ℕ:=fun R=>ucT.YZ.uiM R 1
 set wQ:=ucT.Weighted.Vi Q k
 have K8:∀ R∈s,hR R≤Q.natDegree:=fun R hR'=>
  (Finset.single_le_sum (f:=hR) (fun _ _=>Nat.zero_le _) hR').trans (Jr8 Q hQ)
 have HsB:∀ R∈s,ucT.Weighted.Vi R k≤wQ:=fun R hR'=>
  (Finset.single_le_sum (f:=fun R=>ucT.Weighted.Vi R k)
   (fun _ _=>Nat.zero_le _) hR').trans (S1c Q hQ k)
 have D24:∀ e∈s.offDiag,(FG1 Q S P e).card≤hR e.2*dR e.1+hR e.1*dR e.2:=by
  rintro ⟨R,G⟩ he
  rw[Finset.mem_offDiag] at he
  obtain ⟨hRs,hGs,UA⟩:=he
  by_cases h0:R.natDegree=0
  ·have:FG1 Q S P (R,G)=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    simp only[FG1,Cw9,Finset.mem_filter] at hz
    exact hz.1.2.1 (SyE Q R hRs h0 z (P z) hz.2.1)
   simp[this]
  have ADE:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp hRs)).irreducible
  apply IAl R G ADE (by omega) (STq Q R G hRs hGs UA) _ _ wQ
   (IA2 R) (IA2 G)
   (fun j=>(u32 R k j).trans (HsB R hRs))
   (fun j=>(u32 G k j).trans (HsB G hGs))
  ·have h1:=K8 R hRs
   have h2:=K8 G hGs
   calc
    (G.natDegree+R.natDegree)*wQ≤(2*Q.natDegree)*wQ:=
      Nat.mul_le_mul_right _ (by simp only[hR] at h1 h2;omega)
    _<_:=hF
  ·intro z hz
   simp only[FG1,Finset.mem_filter] at hz
   exact hz.2
 have Lw:2*(Cw9 Q S P).card≤∑ e∈s.offDiag,(FG1 Q S P e).card:=by
  have Ilk:∀ e∈s.offDiag,(FG1 Q S P e).card=
    ∑ z∈Cw9 Q S P,
     if triEval e.1 z (P z)=0∧triEval e.2 z (P z)=0 then 1 else 0:=by
   intro e _
   rw[FG1,Finset.card_filter]
  rw[Finset.sum_congr rfl Ilk,Finset.sum_comm,
   show 2*(Cw9 Q S P).card=∑ z∈Cw9 Q S P,2 by simp[mul_comm]]
  apply Finset.sum_le_sum
  intro z hz
  rw[← Finset.card_filter]
  have hz':=hz
  simp only[Cw9,Finset.mem_filter] at hz'
  obtain ⟨_,_,R,hRs,G,hGs,UA,hR0,hG0⟩:=hz'
  have AQ2:({(R,G),(G,R)}:Finset (Tri × Tri)) ⊆
    s.offDiag.filter fun e=>triEval e.1 z (P z)=0∧triEval e.2 z (P z)=0:=by
   intro e he
   simp only[Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl | rfl
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact ⟨⟨hRs,hGs,UA⟩,hR0,hG0⟩
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact ⟨⟨hGs,hRs,Ne.symm UA⟩,hG0,hR0⟩
  have AeP:({(R,G),(G,R)}:Finset (Tri × Tri)).card=2:=by
   rw[Finset.card_pair]
   intro h
   exact UA (Prod.ext_iff.mp h).1
  rw[← AeP]
  exact Finset.card_le_card AQ2
 have LL:∑ e∈s.offDiag,(hR e.2*dR e.1+hR e.1*dR e.2)=
   2*∑ e∈s.offDiag,hR e.2*dR e.1:=by
  rw[Finset.sum_add_distrib,two_mul]
  congr 1
  apply Finset.sum_nbij' Prod.swap Prod.swap
  ·intro e he
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at he ⊢
   exact ⟨he.2.1,he.1,fun h=>he.2.2 h.symm⟩
  ·intro e he
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at he ⊢
   exact ⟨he.2.1,he.1,fun h=>he.2.2 h.symm⟩
  ·intro e _;rfl
  ·intro e _;rfl
  ·intro e _;rfl
 have Ado:∑ e∈s.offDiag,hR e.2*dR e.1≤(∑ R∈s,hR R)*∑ R∈s,dR R:=by
  calc
   ∑ e∈s.offDiag,hR e.2*dR e.1≤∑ e∈s ×ˢ s,hR e.2*dR e.1:=
     Finset.sum_le_sum_of_subset_of_nonneg (fun e he=>by
      rw[Finset.mem_offDiag] at he
      exact Finset.mem_product.mpr ⟨he.1,he.2.1⟩) (by simp)
   _=(∑ R∈s,hR R)*∑ R∈s,dR R:=by
     rw[Finset.sum_product]
     simp only[← Finset.sum_mul,← Finset.mul_sum]
 have hb:=Finset.sum_le_sum D24
 have hmul:(∑ R∈s,hR R)*∑ R∈s,dR R≤Q.natDegree*ucT.YZ.uiM Q 1:=
  Nat.mul_le_mul (Jr8 Q hQ) (LJS Q hQ 1)
 rw[LL] at hb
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
noncomputable def Dm6 (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  F[X]:=
 (urG G x).eval y
lemma SBt (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]) (z:F):
  (Dm6 G x y).eval z=Dao (urG G x) (y.eval z) z:=by
 unfold Dm6 Dao
 rw[eval_map,← coe_evalRingHom,← Polynomial.eval₂_hom]
lemma SON (G:Polynomial (Polynomial (Polynomial F))) (x z:F) (y P:F[X])
  (h0:triEval G z P=0) (AV1:P.eval x=y.eval z):(Dm6 G x y).eval z=0:=by
 rw[SBt,← AV1,← G2N,h0,eval_zero]
lemma Mpb (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  Dm6 G x y=((AaO G x y).coeff 0).coeff 0:=by
 rw[G2a,coeff_zero_eq_eval_zero,eval_comp]
 simp[Dm6,yN,urG]
lemma SOL {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F)
  (y:F[X]):Dm6 G x y=0↔0<YJ G x y:=by
 rw[Mpb,← Nat.one_le_iff_ne_zero.trans (Nat.pos_iff_ne_zero.symm),
  ← CRI hG]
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
noncomputable def lam (ω:ι ↪ F) (y:ι→F[X]) (R:Polynomial (Polynomial (Polynomial F))):
  Finset ι:=
 Finset.univ.filter fun i=>0<YJ R (ω i) (y i)
theorem S0d (ω:ι ↪ F) (y:ι→F[X])
  (R:Polynomial (Polynomial (Polynomial F))) (hR:R≠0) (d:ℕ)
  (AOH:∀ i,(Dm6 R (ω i) (y i)).natDegree≤d) (Vs:Finset F) (P:F→F[X])
  (Az:F→Finset ι) (h0:∀ z∈Vs,triEval R z (P z)=0)
  (AV1:∀ z∈Vs,∀ i∈Az z,(P z).eval (ω i)=(y i).eval z):
  ∑ z∈Vs,(Az z \ lam ω y R).card≤
   (Finset.univ \ lam ω y R).card*d:=by
 classical
 have hdc:∑ z∈Vs,(Az z \ lam ω y R).card=
   ∑ i∈Finset.univ \ lam ω y R,(Vs.filter fun z=>i∈Az z).card:=by
  have h1:∀ z,(Az z \ lam ω y R).card=
    ∑ i∈Finset.univ \ lam ω y R,if i∈Az z then 1 else 0:=by
   intro z
   rw[← Finset.card_filter]
   congr 1
   ext i
   simp[and_comm]
  have h2:∀ i,(Vs.filter fun z=>i∈Az z).card=
    ∑ z∈Vs,if i∈Az z then 1 else 0:=fun i=>Finset.card_filter _ _
  simp only[h1,h2]
  exact Finset.sum_comm
 rw[hdc,← smul_eq_mul]
 apply Finset.sum_le_card_nsmul
 intro i hi
 have hg:Dm6 R (ω i) (y i)≠0:=by
  rw[Ne,SOL hR]
  simpa [lam] using hi
 calc
  (Vs.filter fun z=>i∈Az z).card≤(Dm6 R (ω i) (y i)).roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Finset.mem_filter] at hz
    rw[Multiset.mem_toFinset,mem_roots hg,IsRoot.def]
    exact SON R (ω i) z (y i) (P z) (h0 z hz.1) (AV1 z hz.1 i hz.2)
  _≤(Dm6 R (ω i) (y i)).roots.card:=Multiset.toFinset_card_le _
  _≤(Dm6 R (ω i) (y i)).natDegree:=card_roots' _
  _≤_:=AOH i
end Counts
section FullLine
variable {F:Type} [Field F] [DecidableEq F]
theorem SBp {R:Polynomial (Polynomial (Polynomial F))} (ADE:Irreducible R)
  (AGG:1≤R.natDegree) (x:F) (y:F[X]) (C7R:YJ R x y=R.natDegree):
  ∃ c:F[X],c≠0∧c.natDegree≤ucT.YZ.uiM R 1∧
   yN R x=C c*((Polynomial.X:Polynomial (Polynomial F))-C y)^R.natDegree:=by
 have hR0:R≠0:=ADE.ne_zero
 have hE:yN R x≠0:=Jlr ADE AGG x
 set h:=R.natDegree
 set E':=(yN R x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)
 have AdN:=(CRI hR0 x y h).mpr C7R.ge
 have Lx:E'.natDegree≤h:=by
  simp only[E',natDegree_comp,natDegree_X_add_C,mul_one]
  exact natDegree_map_le
 have LP:E'=C (E'.coeff h)*(Polynomial.X:Polynomial (Polynomial F))^h:=by
  refine Polynomial.ext_iff.2 fun b=>?_
  rw[coeff_C_mul_X_pow]
  split_ifs with hb
  ·rw[hb]
  ·rcases Nat.lt_or_gt_of_ne hb with hlt | hgt
   ·have:=AdN 0 b (by omega)
    rwa [G2a] at this
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 have K3:yN R x=C (E'.coeff h)*((Polynomial.X:Polynomial (Polynomial F))-C y)^h:=by
  have hinv:yN R x=E'.comp ((Polynomial.X:Polynomial (Polynomial F))-C y):=by
   simp only[E',comp_assoc]
   simp
  rw[hinv,LP]
  simp[mul_comp]
 refine ⟨E'.coeff h,?_,?_,K3⟩
 ·intro h0
  apply hE
  rw[K3,h0]
  simp
 ·have hc:E'.coeff h=(yN R x).coeff h:=by
   rw[K3,coeff_C_mul]
   have:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).coeff h=1:=by
    have hm:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).Monic:=(monic_X_sub_C y).pow h
    have hd:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).natDegree=h:=by
     rw[natDegree_pow,natDegree_X_sub_C,mul_one]
    have:=hm.coeff_natDegree
    rwa [hd] at this
   rw[this,mul_one]
  rw[hc]
  simp only[yN,coeff_map,coe_evalRingHom]
  calc
   ((R.coeff h).eval (C x)).natDegree≤Polynomial.Bivariate.degreeX (R.coeff h):=
     G3G _ x _
      (fun a=>Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a)
   _≤ucT.YZ.uiM R 1:=by
     by_cases hj:R.coeff h=0
     ·simp[hj,Polynomial.Bivariate.degreeX]
     ·have:=ucT.YZ.ukg R 1 h hj
      omega
theorem RlA {ι:Type} [DecidableEq ι] (ω:ι ↪ F) (y:ι→F[X])
  {R:Polynomial (Polynomial (Polynomial F))} (ADE:Irreducible R) (AGG:1≤R.natDegree)
  (i:ι) (C7R:YJ R (ω i) (y i)=R.natDegree) (Vs:Finset F) (P:F→F[X])
  (Az:F→Finset ι) (h0:∀ z∈Vs,triEval R z (P z)=0)
  (hAz:∀ z∈Vs,(P z).eval (ω i)=(y i).eval z→i∈Az z):
  (Vs.filter fun z=>i ∉ Az z).card≤ucT.YZ.uiM R 1:=by
 classical
 obtain ⟨c,hc0,hcdeg,K3⟩:=SBp ADE AGG (ω i) (y i) C7R
 calc
  (Vs.filter fun z=>i ∉ Az z).card≤c.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Finset.mem_filter] at hz
    rw[Multiset.mem_toFinset,mem_roots hc0,IsRoot.def]
    by_contra hcz
    apply hz.2
    apply hAz z hz.1
    have h1:=G2N R (P z) (ω i) z
    rw[h0 z hz.1,eval_zero] at h1
    have h2:urG R (ω i)=yN R (ω i):=rfl
    rw[h2,K3] at h1
    simp only[Dao,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
     map_C,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_sub,eval_X] at h1
    have:=(mul_eq_zero.mp h1.symm).resolve_left hcz
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp this)
  _≤c.roots.card:=Multiset.toFinset_card_le _
  _≤c.natDegree:=card_roots' _
  _≤_:=hcdeg
end FullLine
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def Bx8 (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem EVq (f:Polynomial (Polynomial A)) (j:ℕ):
  (Bx8 f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[Bx8,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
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
   have:b≠j:=fun h=>hj (h ▸ hb)
   simp[this]
theorem Mrs (f:Polynomial (Polynomial A)):
  (Bx8 f).natDegree≤f.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[EVq,Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj),
  Polynomial.derivative_zero]
theorem Ode {B:Type*} [CommRing B] (φ:A→+*B) (f:Polynomial (Polynomial A)):
  (Bx8 f).map (Polynomial.mapRingHom φ)=
   Bx8 (f.map (Polynomial.mapRingHom φ)):=by
 refine Polynomial.ext_iff.2 fun j=>?_
 simp[Polynomial.coeff_map,Polynomial.derivative_map]
theorem RtW
  (f:Polynomial (Polynomial A)) (P:Polynomial A) (hf:f.derivative=0):
  Polynomial.derivative (f.eval P)=(Bx8 f).eval P:=by
 rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree),
  Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Mrs f)
   (Nat.lt_succ_self f.natDegree)),
  Polynomial.derivative_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Polynomial.derivative_mul,EVq]
 have hzero:f.coeff j*Polynomial.derivative (P^j)=0:=by
  cases j with
  | zero=>simp
  | succ i=>
   have h:=congrArg (fun g=>g.coeff i) hf
   simp only[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h
   rw[Polynomial.derivative_pow]
   calc
    f.coeff (i+1)*
      (Polynomial.C ((↑(i+1):A))*P^(i+1-1)*Polynomial.derivative P)=
     (f.coeff (i+1)*(↑i+1))*(P^(i+1-1)*Polynomial.derivative P):=by
      rw[Polynomial.C_eq_natCast]
      push_cast
      ring
    _=0:=by rw[h,zero_mul]
 rw[hzero,add_zero]
end DerivX
section Dead
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem RtH (R:Polynomial (Polynomial (Polynomial F)))
  (hX:Bx8 R≠0):
  Polynomial.Bivariate.degreeX (Bx8 R)<Polynomial.Bivariate.degreeX R:=by
 classical
 obtain ⟨BPm,hj₀⟩:=Polynomial.support_nonempty.mpr hX
 have hlt:∀ j∈(Bx8 R).support,
   ((Bx8 R).coeff j).natDegree<Polynomial.Bivariate.degreeX R:=by
  intro j hj
  have UA:(Bx8 R).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  rw[EVq] at UA ⊢
  have hc:R.coeff j≠0:=by
   intro hz
   rw[hz,Polynomial.derivative_zero] at UA
   exact UA rfl
  have AOH:(R.coeff j).natDegree≠0:=by
   intro hz
   apply UA
   rw[Polynomial.eq_C_of_natDegree_eq_zero hz,Polynomial.derivative_C]
  have h1:=Polynomial.natDegree_derivative_lt AOH
  have h2:(R.coeff j).natDegree≤Polynomial.Bivariate.degreeX R:=by
   unfold Polynomial.Bivariate.degreeX
   exact Finset.le_sup (f:=fun n=>(R.coeff n).natDegree)
    (Polynomial.mem_support_iff.mpr hc)
  omega
 have AGG:0<Polynomial.Bivariate.degreeX R:=by
  have:=hlt BPm hj₀
  omega
 unfold Polynomial.Bivariate.degreeX
 exact (Finset.sup_lt_iff (by exact AGG)).mpr hlt
theorem STp (R:Polynomial (Polynomial (Polynomial F)))
  (hX:Bx8 R≠0):¬ R∣Bx8 R:=by
 rintro ⟨M,hM⟩
 have hR:R≠0:=by
  rintro rfl
  simp at hM
  exact hX hM
 have hM0:M≠0:=by
  rintro rfl
  simp at hM
  exact hX hM
 have AOH:=Polynomial.Bivariate.degreeX_mul R M hR hM0
 rw[← hM] at AOH
 have:=RtH R hX
 omega
theorem MsT (R:Polynomial (Polynomial (Polynomial F)))
  (ADE:Irreducible R) (AGG:0<R.natDegree) (hY:R.derivative=0)
  (hX:Bx8 R≠0) (DX:ℕ) (K7:∀ j,(R.coeff j).natDegree≤DX)
  (hF:2*R.natDegree*DX<Fintype.card F) (S:Finset F) (P:F→Polynomial F)
  (Amv:∀ z∈S,triEval R z (P z)=0):
  S.card≤2*R.natDegree*ucT.YZ.uiM R 1:=by
 classical
 have L9:∀ z∈S,triEval (Bx8 R) z (P z)=0:=by
  intro z hz
  have h0:=Amv z hz
  have hRz:(R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))).derivative=0:=by
   rw[Polynomial.derivative_map,hY,Polynomial.map_zero]
  have K6:=RtW
   (R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))) (P z) hRz
  rw[← Ode] at K6
  unfold triEval BFx at h0 ⊢
  rw[← K6,h0,Polynomial.derivative_zero]
 have K4:∀ j a,((R.coeff j).coeff a).natDegree≤ucT.YZ.uiM R 1:=
  IA2 R
 have Lo:∀ j a,(((Bx8 R).coeff j).coeff a).natDegree≤
   ucT.YZ.uiM R 1:=by
  intro j a
  rw[EVq,Polynomial.coeff_derivative]
  calc
   ((R.coeff j).coeff (a+1)*(↑a+1)).natDegree≤
     ((R.coeff j).coeff (a+1)).natDegree+((↑a+1:Polynomial F)).natDegree:=
    Polynomial.natDegree_mul_le
   _≤ucT.YZ.uiM R 1+0:=by
    apply Nat.add_le_add (K4 j (a+1))
    rw[show ((↑a+1:Polynomial F))=Polynomial.C ((↑a+1:F)) by simp]
    simp
   _=_:=by simp
 have Ln:∀ j,((Bx8 R).coeff j).natDegree≤DX:=by
  intro j
  rw[EVq]
  exact (Polynomial.natDegree_derivative_le _).trans (by have:=K7 j;omega)
 have Ls:=Mrs R
 have AeP:=IAl R (Bx8 R) ADE AGG (STp R hX) _ _ DX K4 Lo
  K7 Ln (by nlinarith) S P (fun z hz=>⟨Amv z hz,L9 z hz⟩)
 have:=Nat.mul_le_mul_right (ucT.YZ.uiM R 1) Ls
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
lemma u4u {p:F[X]} {c D:ℕ} (h:p.degree<c) (hc:c≤D+1):
  p.natDegree≤D:=by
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
noncomputable def FH2 (Kc Kl:ι→F) (i:ι):F[X]:=
 (Polynomial.C (Kc i):F[X])+Polynomial.X*Polynomial.C (Kl i)
