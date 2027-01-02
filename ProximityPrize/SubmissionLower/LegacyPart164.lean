-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart156
import ProximityPrize.SubmissionLower.LegacyPart157
import Mathlib.Tactic.ClearExcept
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section ZMerged_Low48BentCycle
section Merged_Low48BentCycle
set_option autoImplicit false
namespace mtD
noncomputable section
open lEO lYW MvPolynomial
open lYX (Exponent lYT dLq lZI)
open lYY (Grade ahI l1L squarefree l1v d4m l0a Represents lZf line l0X lZu mhS mj5 mj1 mjJ previous mjN mkv l1z mjM mku l0p l1J lZv l0Y)
open scoped BigOperators Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
abbrev Family:=Fin 5→ Set Exponent
def mtF(B:Family)(t:Grade):Set Exponent:=
 {m | ∃u:(i:Fin 5)→Fin (t i)→Exponent,
  (∀i j,u i j∈B i)∧m= ∑i, ∑j,u i j}
instance mtG (B:Family) [∀i,Finite (B i)] (t:Grade):
  Finite (mtF B t):=by
 let addExponents (u:(i:Fin 5)→Fin (t i)→B i):Exponent:=
  ∑i, ∑j,(u i j).val
 have heq:mtF B t=Set.range addExponents:=by
  ext m
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact⟨fun i j=>⟨u i j,hu i j⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact⟨fun i j=>(u i j).val,fun i j=>(u i j).property,rfl⟩
 rw[heq]
 exact(Set.finite_range _).to_subtype
def mtW(B:Family) [∀i,Finite (B i)](P:Ideal lYV)(I:Finset (Fin 5)):ℚ:=
 (∑J∈I.powerset,(-1:ℚ)^(I.card-J.card) *
  (MvPolynomial.affineHilbertPolynomial (Ideal.comap
   (MvPolynomial.monomialMap lEJ (mtF B (l0X J)))
   P)).coeff I.card)/(2:ℚ)^I.card
abbrev Generator(B:Family):=(i:Fin 5)×B i
abbrev mtE(B:Family):=MvPolynomial (Generator B) lEJ
instance (B:Family) [∀i,Finite (B i)]:Finite (Generator B):=by
 infer_instance
def anp(B:Family):Generator B→Fin 5:=Sigma.fst
def mt0(B:Family):mtE B →ₐ[lEJ] lYV:=
 aeval fun v=>monomial v.2.val 1
def mtP(B:Family)(P:Ideal lYV):Ideal (mtE B):=
 ((P.comap (mt0 B)).homogeneousCore (d4m (anp B))).toIdeal
def mtH(B:Family) [∀i,Finite (B i)](P:Ideal lYV)(t:Grade):=
 P.comap (monomialMap lEJ (mtF B t))
theorem mtS(B:Family)(P:Ideal lYV):
  (mtP B P).IsHomogeneous (d4m (anp B)):=
 ((P.comap (mt0 B)).homogeneousCore (d4m (anp B))).isHomogeneous
theorem mtT(B:Family){P Q:Ideal lYV}(h:P≤Q):
  mtP B P≤ mtP B Q:=
 Ideal.homogeneousCore_mono _ (Ideal.comap_mono h)
theorem mtV{B:Family}{P:Ideal lYV}{a:mtE B}
  {t:Grade}(ha:a∈d4m (anp B) t):
  a∈mtP B P↔mt0 B a∈P:=by
 constructor
 · intro h
   exact Ideal.toIdeal_homogeneousCore_le (d4m (anp B)) (P.comap (mt0 B)) h
 · intro h
   exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t,ha⟩ h
open lYY (l0c l1a l1x)
private theorem mtQ{B:Family}{P Q:Ideal lYV}{g:mtE B}
  {e:Grade}(hg:g∈d4m (anp B) e)
  (h:∀a:lYV,a*mt0 B g∈P↔a∈Q):
  (mtP B P).colon {g}=mtP B Q:=by
 ext a
 rw[mem_iff_weightedHomogeneousComponent_mem _ _
   (l0c (anp B) (mtS B P) hg),
  mem_iff_weightedHomogeneousComponent_mem _ _ (mtS B Q)]
 apply forall_congr'
 intro t
 let z:=weightedHomogeneousComponent (l1v (anp B)) t a
 have hz:z∈d4m (anp B) t:=weightedHomogeneousComponent_mem _ _ _
 have hg':g.IsWeightedHomogeneous (l1v (anp B)) e:=hg
 have hzg:z*g∈d4m (anp B) (t+e):=
  (weightedHomogeneousComponent_isWeightedHomogeneous t a).mul hg'
 change z∈(mtP B P).colon {g}↔z∈mtP B Q
 rw[Submodule.mem_colon_singleton,smul_eq_mul,mtV hzg,
  mtV hz,map_mul,h]
private theorem mtN(B:Family)(i:Fin 5)(D:lYV)
  (hD:∀m∈D.support,m∈B i):
  ∃g:mtE B,g∈d4m (anp B) (l1L i)∧mt0 B g=D:=by
 classical
 let gen (m:D.support):Generator B:=⟨i,⟨m,hD m m.property⟩⟩
 refine⟨∑m:D.support,C (D.coeff m)*MvPolynomial.X (gen m), ?_, ?_⟩
 · apply Submodule.sum_mem
   intro m _
   have hc:(C (D.coeff m):mtE B).IsWeightedHomogeneous (l1v (anp B)) 0:=
    isWeightedHomogeneous_C _ _
   have hx:(MvPolynomial.X (gen m):mtE B).IsWeightedHomogeneous (l1v (anp B)) (l1L i):=
    isWeightedHomogeneous_X lEJ (l1v (anp B)) (gen m)
   rw[mem_weightedHomogeneousSubmodule]
   simpa only[zero_add] using hc.mul hx
 · simp only[map_sum,map_mul,mt0,aeval_C,algebraMap_eq,aeval_X,
    C_mul_monomial,mul_one,gen]
   rw[Finset.sum_coe_sort D.support (fun m=>monomial m (D.coeff m))]
   exact D.support_sum_monomial_coeff
theorem mtM(B:Family)(P:Ideal lYV)(i:Fin 5)(D:lYV)
  (hD:∀m∈D.support,m∈B i)
  (hD₂:∀m∈(D^2).support,m∈B i)(hr:IsLeftRegular (Ideal.Quotient.mk P D)):
  ∃f g:mtE B,
   f∈d4m (anp B) (l1L i)∧g∈d4m (anp B) (l1L i) ∧
   (mtP B P).colon {f}=mtP B P ∧
   mtP B P⊔Ideal.span {f}≤ mtP B (dLq P (D^2)) ∧
   (mtP B (dLq P (D^2))).colon {g}=mtP B (dLq P D) ∧
   mtP B (dLq P (D^2))⊔Ideal.span {g}≤ mtP B (dLq P D):=by
 classical
 obtain⟨f,hf,hfmap⟩:=mtN B i (D^2) hD₂
 obtain⟨g,hg,hgmap⟩:=mtN B i D hD
 refine⟨f,g,hf,hg, ?_, ?_, ?_, ?_⟩
 · apply mtQ hf
   intro a
   rw[hfmap]
   have h:IsLeftRegular (Ideal.Quotient.mk P (D^2)):=by
    rw[map_pow]
    exact IsLeftRegular.pow 2 hr
   exact l1a h a
 · refine sup_le (mtT B le_sup_left) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
   rw[mtV hf,hfmap]
   exact(le_sup_right:Ideal.span {D^2}≤dLq P (D^2))
    (Ideal.mem_span_singleton_self _)
 · apply mtQ hg
   intro a
   rw[hgmap]
   exact l1x hr a
 · refine sup_le (mtT B (sup_le le_sup_left ?_))
    ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
   · exact((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨D,(pow_two D).symm⟩)).trans le_sup_right
   · rw[mtV hg,hgmap]
     exact(le_sup_right:Ideal.span {D}≤dLq P D) (Ideal.mem_span_singleton_self _)
theorem diagonal_add(B:Family)(s t:Grade):
  mtF B (s+t:Grade)=mtF B s+mtF B t:=by
 ext m
 constructor
 · rintro ⟨u,hu,rfl⟩
   let v (i:Fin 5) (j:Fin (s i)):=u i (Fin.castAdd (t i) j)
   let w (i:Fin 5) (j:Fin (t i)):=u i (Fin.natAdd (s i) j)
   refine⟨∑i, ∑j,v i j,⟨v,fun i j=>hu i _,rfl⟩,
    ∑i, ∑j,w i j,⟨w,fun i j=>hu i _,rfl⟩, ?_⟩
   simp only[v,w, ←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl (fun i _=>(Fin.sum_univ_add (u i)).symm)
 · rintro ⟨a,⟨v,hv,rfl⟩,b,⟨w,hw,rfl⟩,rfl⟩
   refine⟨fun i=>Fin.append (v i) (w i), ?_, ?_⟩
   · intro i
     exact Fin.addCases (fun j=>by simpa only[Fin.append_left] using hv i j)
      (fun j=>by simpa only[Fin.append_right] using hw i j)
   · change (∑i, ∑j,v i j)+(∑i, ∑j,w i j) =
       ∑i, ∑j:Fin (s i+t i),Fin.append (v i) (w i) j
     rw[←Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun i _=> ?_
     simpa only[Fin.append_left,Fin.append_right] using
      (Fin.sum_univ_add (Fin.append (v i) (w i))).symm
private theorem diagonal_zero(B:Family):mtF B (0:Grade)=0:=by
 ext m
 rw[Set.mem_zero]
 constructor
 · rintro ⟨u,_,rfl⟩
   simp
 · rintro rfl
   exact⟨fun _ j=>j.elim0,fun _ j=>j.elim0,by simp⟩
theorem mtK(B:Family)(t:Grade)(n:ℕ):
  mtF B (n•t:Grade)=n•mtF B t:=by
 induction n with
 | zero=>simpa only[zero_smul] using diagonal_zero B
 | succ n ih=>simp only[succ_nsmul,diagonal_add,ih]
private theorem mt6(B:Family)(h0:∀i,0∈B i)(t:Grade):0∈mtF B t:=
 ⟨fun _ _=>0,fun i _=>h0 i,by simp⟩
theorem mtO{B:Family}(h0:∀i,0∈B i)(v:Generator B):
  v.2.val∈mtF B (l1v (anp B) v):=by
 classical
 let a (i:Fin 5):Exponent:=if i=v.1 then v.2.val else 0
 refine⟨fun i _=>a i, ?_, ?_⟩
 · intro i _
   by_cases h:i=v.1
   · subst i
     simpa only[a,ite_eq_left rfl] using v.2.property
   · simpa only[a,ite_eq_right h] using h0 i
 · symm
   calc
    (∑i, ∑_j:Fin (l1v (anp B) v i),a i) =
      ∑i,(l1v (anp B) v i)•a i:=
     Finset.sum_congr rfl fun i _=>Fin.sum_const _ _
    _=v.2.val:=by
     change (∑i,(Finsupp.single v.1 (1:ℕ) i)•a i)=_
     refine(Finset.sum_eq_single v.1 ?_ ?_).trans ?_
     · intro i _ h
       simp[a,h]
     · simp
     · simp[a]
private theorem mt4(B:Family)(d:Generator B →₀ ℕ)(c:lEJ):
  mt0 B (monomial d c) =
   monomial (Finsupp.weight (fun v:Generator B=>v.2.val) d) c:=by
 rw[mt0,aeval_monomial,Finsupp.prod,Finsupp.weight_apply,Finsupp.sum]
 simp only[monomial_pow,one_pow, ←monomial_sum_one,algebraMap_eq,C_mul_monomial,mul_one]
private theorem mt1(B:Family)(h0:∀i,0∈B i)(d:Generator B →₀ ℕ):
  Finsupp.weight (fun v:Generator B=>v.2.val) d ∈
   mtF B (Finsupp.weight (l1v (anp B)) d):=by
 induction d using Finsupp.induction_linear with
 | zero=>simpa only[map_zero] using mt6 B h0 (0:Grade)
 | add a b ha hb=>simpa only[map_add,diagonal_add] using Set.add_mem_add ha hb
 | single v n=>
   have hmem:n•v.2.val∈n•mtF B (l1v (anp B) v):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      simpa only[succ_nsmul] using Set.add_mem_add ih (mtO h0 v)
   simpa only[Finsupp.weight_single,mtK] using hmem
private theorem mt3{B:Family}{g:Grade}{m:Exponent}
  (hm:m∈mtF B g):
  ∃a:mtE B,a∈d4m (anp B) g∧mt0 B a=monomial m 1:=by
 classical
 obtain⟨u,hu,rfl⟩:=hm
 let v (i:Fin 5) (j:Fin (g i)):Generator B:=⟨i,⟨u i j,hu i j⟩⟩
 let d:Generator B →₀ ℕ:= ∑i, ∑j,Finsupp.single (v i j) 1
 have hg:Finsupp.weight (l1v (anp B)) d=g:=by
  simp only[d,map_sum,Finsupp.weight_single,one_smul,l1v,anp,v,Fin.sum_const]
  ext i
  rw[Finsupp.finsetSum_apply]
  simp[l1L,Finsupp.single_apply]
 refine⟨monomial d 1,isWeightedHomogeneous_monomial _ _ _ hg, ?_⟩
 simp only[mt4,d,map_sum,Finsupp.weight_single,one_smul,v]
private theorem mt2(B:Family)(h0:∀i,0∈B i)(g:Grade):
  (d4m (anp B) g).map (mt0 B).toLinearMap =
   restrictSupport lEJ (mtF B g):=by
 apply le_antisymm
 · have hpiece:d4m (anp B) g =
     restrictSupport lEJ {d | Finsupp.weight (l1v (anp B)) d=g}:=
    weightedHomogeneousSubmodule_eq_finsupp_supported _ _ _
   rw[Submodule.map_le_iff_le_comap,hpiece,restrictSupport_eq_span,Submodule.span_le]
   rintro _ ⟨d,hd,rfl⟩
   change mt0 B (monomial d 1)∈restrictSupport lEJ (mtF B g)
   rw[mt4,monomial_mem_restrictSupport]
   exact Or.inl ((show Finsupp.weight (l1v (anp B)) d=g from hd) ▸
    mt1 B h0 d)
 · rw[restrictSupport_eq_span,Submodule.span_le]
   rintro _ ⟨m,hm,rfl⟩
   obtain⟨a,ha,heq⟩:=mt3 hm
   exact⟨a,ha,heq⟩
open mjC (affine_image mky)
theorem mtJ(B:Family) [∀i,Finite (B i)](h0:∀i,0∈B i)
  (P:Ideal lYV)(t:Grade)(n:ℕ):
  l0a (anp B) (mtP B P) (n•t) =
   affineHilbertFunction (mtH B P t) n:=by
 let S:=mtF B t
 change Module.finrank lEJ
   ((d4m (anp B) (n•t)).map (Ideal.Quotient.mkₐ lEJ (mtP B P)).toLinearMap) =
  Module.finrank lEJ
   ((restrictTotalDegree S lEJ n).map
    (Ideal.Quotient.mkₐ lEJ (mtH B P t)).toLinearMap)
 have hle:mtP B P≤P.comap (mt0 B):=
  Ideal.toIdeal_homogeneousCore_le (d4m (anp B)) _
 have hgraded:=mky (d4m (anp B) (n•t)) (mtP B P) P
  (mt0 B) hle (fun _ ha=>(mtV ha).mpr)
 have haffine:=mky (restrictTotalDegree S lEJ n) (mtH B P t) P
  (monomialMap lEJ S) le_rfl (fun _ _ h=>h)
 rw[hgraded,haffine,mt2 B h0 (n•t),affine_image S (mt6 B h0 t) n,
  mtK]
theorem mtU(B:Family) [∀i,Finite (B i)](P:Ideal lYV){p:ahI}
  (hp:Represents p (fun t=>l0a (anp B) (mtP B P) t))
  (t:Grade)(ht:∀j,0<t j)
  (hdiag:∀N,l0a (anp B) (mtP B P) (N•t) =
   affineHilbertFunction (mtH B P t) N):
  line t p=affineHilbertPolynomial (mtH B P t):=by
 obtain⟨N₀,hN₀⟩:=hp
 refine eq_affineHilbertPolynomial_of_eval_eq (N₀:=N₀) fun N hN=> ?_
 rw[l0p,hN₀ _ (fun j=>hN.trans (Nat.le_mul_of_pos_right N (ht j)))]
 exact congrArg (fun n:ℕ=>(n:ℚ)) (hdiag N)
theorem mtI(B:Family) [∀i,Finite (B i)](P:Ideal lYV)(t:Grade){d:ℕ}
  (hd:lYT P d):(affineHilbertPolynomial (mtH B P t)).natDegree≤d:=by
 let f:=monomialMap lEJ (mtF B t)
 let φ:=Ideal.quotientMapₐ P f le_rfl
 exact(natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective).trans
  (lYZ.l0b hd)
theorem mtR(B:Family) [∀i,Finite (B i)](P:Ideal lYV){d:ℕ}(hd:lYT P d)
  {p:ahI}(hp:Represents p (fun t=>l0a (anp B) (mtP B P) t))
  (hdiag:∀t:Grade,(∀j,0<t j)→ ∀N,
   l0a (anp B) (mtP B P) (N•t) =
    affineHilbertFunction (mtH B P t) N):
  p.totalDegree≤d:=by
 apply l1J
 intro t ht
 rw[mtU B P hp t ht (hdiag t ht)]
 exact mtI B P t hd
theorem mtX(B:Family) [∀i,Finite (B i)](P:Ideal lYV)(I:Finset (Fin 5)){p:ahI}
  (hp:Represents p (fun t=>l0a (anp B) (mtP B P) t))
  (hdiag:∀t:Grade,(∀j,0<t j)→ ∀N,
   l0a (anp B) (mtP B P) (N•t) =
    affineHilbertFunction (mtH B P t) N):
  mtW B P I=p.coeff (squarefree I)/(2:ℚ)^I.card:=by
 unfold mtW
 rw[←lZv I p]
 congr 1
 refine Finset.sum_congr rfl fun J _=> ?_
 have ht (j:Fin 5):0<l0X J j:=by
  rw[l0Y]
  split<;>decide
 have he:=mtU B P hp (l0X J) ht
  (hdiag (l0X J) ht)
 rw[he]
 rfl
private theorem mt5{p q:ahI}{a:Grade}
  (hp:p.totalDegree≤a.degree)(hq:q.totalDegree≤a.degree)
  (h:lZf (p-q)):q.coeff a≤p.coeff a:=by
 have hd:(p-q).totalDegree≤a.degree:=
  (totalDegree_sub p q).trans (max_le hp hq)
 exact sub_nonneg.mp (by simpa only[coeff_sub] using h a hd)
theorem mtZ(B:Family) [∀i,Finite (B i)](h0:∀i,0∈B i)
  (P:Ideal lYV)(I:Finset (Fin 5))(i:Fin 5)
  (hi:i∉I)(hdim:lYT P (I.card+1))(D:lYV)
  (hD:∀m∈D.support,m∈B i)(hD₂:∀m∈(D^2).support,m∈B i)
  (hreg:IsLeftRegular (Ideal.Quotient.mk P D)):
  mtW B (dLq P D) I≤ mtW B P (insert i I):=by
 let hcounts:=mjB.proof
 have hdiag (Q:Ideal lYV) (t:Grade) (_:∀j,0<t j) (n:ℕ):=
  mtJ B h0 Q t n
 let P₁:=dLq P D
 let P₂:=dLq P (D^2)
 obtain⟨f,g,hf,hg,hcf,hle₁,hcg,hle₂⟩:=mtM B P i D hD hD₂ hreg
 obtain⟨hhom₁,hex₁⟩:=mhS (anp B) (mtP B P)
  (mtS B P) i f hf
 obtain⟨hhom₂,hex₂⟩:=mhS (anp B) (mtP B P₂)
  (mtS B P₂) i g hg
 rw[hcf] at hex₁
 rw[hcg] at hex₂
 obtain⟨p,_,hp,_,_⟩:=mj5 hcounts (Generator B) (anp B) (mtP B P) (mtP B P)
  (mtS B P) (mtS B P) le_rfl
 obtain⟨q,p₂,hq,hp₂,hpos₂⟩:=mj5 hcounts (Generator B) (anp B)
  (mtP B P⊔Ideal.span {f}) (mtP B P₂) hhom₁
  (mtS B P₂) hle₁
 obtain⟨r,p₁,hr,hp₁,hpos₁⟩:=mj5 hcounts (Generator B) (anp B)
  (mtP B P₂⊔Ideal.span {g}) (mtP B P₁) hhom₂
  (mtS B P₁) hle₂
 have hqeq:q=mjJ i p:=mj1 i hq hp hp hex₁
 have hreq:r=p₂-previous i p₁:=mj1 i hr hp₂ hp₁ hex₂
 have hreg₂:IsLeftRegular (Ideal.Quotient.mk P (D^2)):=by
  rw[map_pow]
  exact IsLeftRegular.pow 2 hreg
 have hdp:=mtR B P hdim hp (hdiag P)
 have hdp₁:=mtR B P₁ (lZI hreg hdim) hp₁ (hdiag P₁)
 have hdp₂:=mtR B P₂ (lZI hreg₂ hdim) hp₂ (hdiag P₂)
 have hdq:q.totalDegree≤I.card:=by
  rw[hqeq]
  exact mjN i hdp
 have hdr:r.totalDegree≤I.card:=by
  rw[hreq]
  exact(totalDegree_sub _ _).trans (max_le hdp₂ (mkv i hdp₁))
 have hdeg:=l1z I
 have hm₂:=mt5 (hdq.trans_eq hdeg.symm) (hdp₂.trans_eq hdeg.symm) hpos₂
 have hm₁:=mt5 (hdr.trans_eq hdeg.symm) (hdp₁.trans_eq hdeg.symm) hpos₁
 rw[hqeq,mjM i hi hdp] at hm₂
 rw[hreq,coeff_sub,mku i (squarefree I) (hdp₁.trans_eq hdeg.symm)] at hm₁
 have hscaled:2*p₁.coeff (squarefree I)≤p.coeff (squarefree (insert i I)):=by
  linarith only[hm₁,hm₂]
 rw[mtX B P₁ I hp₁ (hdiag P₁),mtX B P (insert i I) hp (hdiag P)]
 rw[Finset.card_insert_of_notMem hi,pow_succ]
 refine(div_le_div_iff₀ (pow_pos (by norm_num:(0:ℚ)<2) I.card)
  (mul_pos (pow_pos (by norm_num:(0:ℚ)<2) I.card) (by norm_num))).mpr ?_
 convert mul_le_mul_of_nonneg_right hscaled
  (pow_nonneg (by norm_num:(0:ℚ)≤2) I.card) using 1;ring
theorem mtL{B:Family}(h0:∀i,0∈B i)
  (hcoords:∀v:Fin 5, ∃i,Finsupp.single v 1∈B i){t:Grade}
  (ht:∀i,0<t i):Function.Surjective (monomialMap lEJ (mtF B t)):=by
 classical
 apply monomialMap_surjective
 intro v
 obtain⟨i,hi⟩:=hcoords v
 let j₀:Fin (t i):=⟨0,ht i⟩
 let u (k:Fin 5) (j:Fin (t k)):Exponent:=
  if h:k=i then if h ▸ j=j₀ then Finsupp.single v 1 else 0 else 0
 refine⟨u, ?_, ?_⟩
 · intro k j
   by_cases hk:k=i
   · subst k
     by_cases hj:j=j₀
     · simpa[u,hj] using hi
     · simpa[u,hj] using h0 i
   · simpa[u,hk] using h0 k
 · rw[Finset.sum_eq_single i]
   · rw[Finset.sum_eq_single j₀]
     · simp[u]
     · intro j _ hj
       simp[u,hj]
     · simp
   · intro k _ hk
     simp[u,hk]
   · simp
theorem mtY(B:Family) [∀i,Finite (B i)](h0:∀i,0∈B i)
  (P:Ideal lYV)(I:Finset (Fin 5))(hdim:lYT P I.card):
  0≤ mtW B P I:=by
 have htop:(⊤ : Ideal (mtE B)).IsHomogeneous (d4m (anp B)):=by
  intro _ _ _
  trivial
 obtain⟨p,q,hp,hq,hpos⟩:=mj5 mjB.proof
  (Generator B) (anp B) (mtP B P) ⊤ (mtS B P) htop le_top
 have hq0:q=0:=by
  obtain⟨N,hN⟩:=hq
  apply lYY.lZK (N:=N)
  intro t ht
  rw[hN t ht]
  have hmap:(d4m (anp B) t).map
    (Ideal.Quotient.mkₐ lEJ (⊤ : Ideal (mtE B))).toLinearMap= ⊥ := by
   rw[Submodule.eq_bot_iff]
   rintro _ ⟨a,_,rfl⟩
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (by trivial)
  simp[l0a,hmap]
 have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=mtJ B h0 P t n
 have hd:=mtR B P hdim hp hdiag
 rw[hq0,sub_zero] at hpos
 rw[mtX B P I hp hdiag]
 exact div_nonneg (hpos _ (hd.trans_eq (l1z I).symm)) (by positivity)
open lYZ (dim_mono)
end
end mtD
end Merged_Low48BentCycle
end ZMerged_Low48BentCycle
end
