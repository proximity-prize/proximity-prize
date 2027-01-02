import ProximityPrize.SubmissionLower.BlossomResidue19
import ProximityPrize.SubmissionLower.ClusterJets19
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.ProfileSource19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
def bpf(φ:Poly E →+* F):=φ.comp (lower E).toRingHom
theorem liftBase(φ:Poly E →+* F)(a:Base E):
  acw φ (lower E a)=Polynomial.C (bpf φ a):=by
 induction a using MvPolynomial.induction_on with
 | C r=>simp[bpf,lower,apN]
 | add a b ha hb=>rw[map_add,map_add,ha,hb,map_add,map_add]
 | mul_X a i ha=>
  rw[map_mul,map_mul,ha,map_mul,map_mul]
  congr 1
  fin_cases i<;>simp[bpf,lower,apO,line,Fin.castSucc]
theorem plane(φ:Poly E →+* F)(P:Poly E):
  ∃f:Polynomial (Base E),
   f.eval₂ (lower E).toRingHom (MvPolynomial.X 3)=P∧f.map (bpf φ)=acw φ P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>
  refine⟨Polynomial.C (C r),?_,?_⟩
  · simp[lower]
  simp[bpf,lower,apN]
 | add a b ha hb=>
  obtain⟨f,hf,hf'⟩:=ha
  obtain⟨g,hg,hg'⟩:=hb
  exact⟨f+g,by rw[Polynomial.eval₂_add,hf,hg],
   by rw[Polynomial.map_add,hf',hg',map_add]⟩
 | mul_X a i ha=>
  obtain⟨f,hf,hf'⟩:=ha
  have ht:∃z:Polynomial (Base E),
    z.eval₂ (lower E).toRingHom (MvPolynomial.X 3)=MvPolynomial.X i ∧
    z.map (bpf φ)=acw φ (MvPolynomial.X i):=by
   fin_cases i
   · exact⟨Polynomial.C (MvPolynomial.X 0),by simp[lower,Fin.castSucc],
      by simp[apO,line,bpf,lower,Fin.castSucc]⟩
   · exact⟨Polynomial.C (MvPolynomial.X 1),by simp[lower,Fin.castSucc],
      by simp[apO,line,bpf,lower,Fin.castSucc]⟩
   · exact⟨Polynomial.C (MvPolynomial.X 2),by simp[lower,Fin.castSucc],
      by simp[apO,line,bpf,lower,Fin.castSucc]⟩
   · exact⟨Polynomial.X,by simp,by simp[apO,line]⟩
  obtain⟨g,hg,hg'⟩:=ht
  exact⟨f*g,by rw[Polynomial.eval₂_mul,hf,hg],
   by rw[Polynomial.map_mul,hf',hg',map_mul]⟩
theorem aGe(φ:Poly E →+* F)(P:Poly E):
  ∃a,acw φ a=Polynomial.C (acw φ P).leadingCoeff∧φ a=(acw φ P).leadingCoeff:=by
 obtain⟨f,_,h⟩:=plane φ P
 let a:=f.coeff (acw φ P).natDegree
 have he:bpf φ a=(acw φ P).leadingCoeff:=by
  unfold a
  rw[←Polynomial.coeff_map,h,Polynomial.leadingCoeff]
 exact⟨lower E a,by rw[liftBase,he],he⟩
theorem cylinder(hg:base (RingHom.ker φ)=Ideal.span {q})(hp:acw φ P=0):
  lower E q∣P:=by
 obtain⟨f,hf,hm⟩:=plane φ P
 have hc (i:ℕ):f.coeff i∈base (RingHom.ker φ):=by
  change bpf φ (f.coeff i)=0
  rw[←Polynomial.coeff_map,hm,hp,Polynomial.coeff_zero]
 rw[←hf,Polynomial.eval₂_eq_sum_range]
 apply Finset.dvd_sum
 intro i _
 have hi:=hc i
 rw[hg,Ideal.mem_span_singleton] at hi
 exact dvd_mul_of_dvd_left (map_dvd (lower E) hi) _
theorem erase(hp:acw φ P≠0)(hh:acw φ H≠0)
  (hl:(acw φ H).natDegree≤(acw φ P).natDegree):
  ∃a b,φ a≠0∧((acw φ (a*P-b*H))=0 ∨
    (acw φ (a*P-b*H)).natDegree<(acw φ P).natDegree):=by
 obtain⟨a,ha,ha'⟩:=aGe φ H
 obtain⟨b,hb,_⟩:=aGe φ P
 let t:=(acw φ P).natDegree-(acw φ H).natDegree
 have ha₀:=Polynomial.leadingCoeff_ne_zero.mpr hh
 have hb₀:=Polynomial.leadingCoeff_ne_zero.mpr hp
 refine⟨a,b*MvPolynomial.X 3^t,ha' ▸ ?_,?_⟩
 · exact ha₀
 let u:=Polynomial.C (acw φ H).leadingCoeff*acw φ P
 let v:=Polynomial.C (acw φ P).leadingCoeff*acw φ H*Polynomial.X^t
 have hu:u≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr ha₀) hp
 have h₀:=mul_ne_zero (Polynomial.C_ne_zero.mpr hb₀) hh
 have hv:v≠0:=mul_ne_zero h₀ (pow_ne_zero _ Polynomial.X_ne_zero)
 have he:acw φ (a*P-b*MvPolynomial.X 3^t*H)=u-v:=by
  rw[map_sub,map_mul,map_mul,map_mul,map_pow,ha,hb,apO,line,if_pos rfl]
  unfold u v
  ring
 have hd:u.natDegree=(acw φ P).natDegree:=
  Polynomial.natDegree_C_mul ha₀
 have hd':u.degree=v.degree:=by
  rw[Polynomial.degree_eq_natDegree hu,Polynomial.degree_eq_natDegree hv,hd]
  unfold v
  rw[Polynomial.natDegree_mul_X_pow _ h₀,Polynomial.natDegree_C_mul hb₀,
   Nat.add_sub_of_le hl]
 have hlt:=Polynomial.degree_sub_lt hd' hu (by
  unfold u v
  rw[Polynomial.leadingCoeff_mul_X_pow,Polynomial.leadingCoeff_mul,
   Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_C,mul_comm])
 rw[he]
 by_cases hz:u-v=0
 · exact Or.inl hz
 rw[Polynomial.degree_eq_natDegree hz,Polynomial.degree_eq_natDegree hu,hd] at hlt
 exact Or.inr (by exact_mod_cast hlt)
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
def Frame(φ:Poly E →+* F)(Q H P:Poly E):Prop:=
 ∃a b:F, ∀i,φ (pderiv i P)=a*φ (pderiv i Q)+b*φ (pderiv i H)
theorem Frame.cancel{a b:Poly E}(ha:φ a≠0)(hp:φ P=0)(hh:φ H=0)
  (hs:Frame φ Q H (a*P-b*H)):Frame φ Q H P:=by
 obtain⟨x,y,h⟩:=hs
 refine⟨x/φ a,(y+φ b)/φ a,fun i=> ?_⟩
 have he:=h i
 rw[map_sub,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,
  smul_eq_mul,map_sub,map_add,map_add,map_mul,map_mul,map_mul,map_mul,hp,hh,zero_mul,
  zero_mul,add_zero,add_zero] at he
 field_simp
 linear_combination he
theorem Frame.simple(hg:base (RingHom.ker φ)=Ideal.span {q})(hp:acw φ P=0):
  Frame φ (lower E q) H P:=by
 have hq:φ (lower E q)=0:=show q∈base (RingHom.ker φ) from
  hg.symm ▸ Ideal.mem_span_singleton_self _
 obtain⟨a,rfl⟩:=cylinder hg hp
 exact⟨φ a,0,fun i=>by
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hq,
   zero_mul,zero_add,zero_mul,add_zero]⟩
theorem bo1(hg:base (RingHom.ker φ)=Ideal.span {q})
  (hH:φ H=0)(hH':acw φ H≠0)
  (least:∀W,φ W=0→acw φ W≠0 →
   (acw φ H).natDegree≤(acw φ W).natDegree)
  (hp:φ P=0):Frame φ (lower E q) H P:=by
 suffices ∀n, ∀W,(acw φ W).natDegree≤n→φ W=0→Frame φ (lower E q) H W from
  this _ P le_rfl hp
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  intro W hw he
  by_cases hz:acw φ W=0
  · exact Frame.simple hg hz
  obtain⟨a,b,ha,h⟩:=erase hz hH' (least W he hz)
  apply Frame.cancel (b:=b) ha he hH
  rcases h with h|h
  · exact Frame.simple hg h
  exact ih _ (lt_of_lt_of_le h hw) _ le_rfl (by rw[map_sub,map_mul,map_mul,he,hH];ring)
theorem bo2(q:Base E):pderiv 3 (lower E q)=0:=
 pderiv_eq_zero_of_notMem_vars (fun h=>
  mem_vars_iff_degreeOf_ne_zero.mp h (apj _))
theorem bo3[Infinite E](hd:dim (RingHom.ker φ)=2)
  (hh:φ H=0)(hn:φ (pderiv 3 H)≠0):
  ∃Q, ∀G,φ G=0→φ (pderiv 3 G)=0 →
   ∃a:F, ∀i,φ (pderiv i G)=a*φ (pderiv i Q):=by
 have hp:(RingHom.ker φ).IsPrime:=RingHom.ker_isPrime _
 have he:=aoV (H:=H) hp hd hh hn
 have hb:(base (RingHom.ker φ)).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,hg⟩:=apw hb he
 have hx:∃n, ∃W,φ W=0∧acw φ W≠0∧(acw φ W).natDegree=n:=
  ⟨_,H,hh,proper φ hn,rfl⟩
 obtain⟨W,hw,hz,ht⟩:=Nat.find_spec hx
 have hmin (G) (h:φ G=0) (h':acw φ G≠0):
   (acw φ W).natDegree≤(acw φ G).natDegree:=
  ht.trans_le (Nat.find_min' hx ⟨G,h,h',rfl⟩)
 have aTs:φ (pderiv 3 W)≠0:=by
  obtain⟨a,b,h⟩:=bo1 hg hw hz hmin hh
  intro he
  apply hn
  rw[h,bo2,map_zero,he,mul_zero,mul_zero,add_zero]
 refine⟨lower E q,fun G h h'=> ?_⟩
 obtain⟨a,b,ha⟩:=bo1 hg hw hz hmin h
 rw[ha,bo2,map_zero,mul_zero,zero_add] at h'
 obtain rfl:=(mul_eq_zero.mp h').resolve_right aTs
 exact⟨a,fun i=>by rw[ha,zero_mul,add_zero]⟩
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
theorem aS6(d:Derivation ℤ E E)(G:Poly E)
  (i j:J)(h:i.val+1=j.val):
  pderiv j (dr d 1 (after 3) G)=dr d 1 (after 3) (pderiv j G)+pderiv i G:=by
 induction G using MvPolynomial.induction_on with
 | C r=>simp[acD]
 | add a b ha hb=>rw[map_add,map_add,map_add,map_add,map_add,ha,hb];ring
 | mul_X a k ha=>
  have hk:pderiv j (dr d 1 (after 3) (MvPolynomial.X k)) =
    dr d 1 (after 3) (pderiv j (MvPolynomial.X k)) +
     pderiv i (MvPolynomial.X k) (R:=E):=by
   rw[acE]
   fin_cases i<;>fin_cases j<;>first | contradiction | (fin_cases k <;>
    simp[after,pderiv_X,Pi.single_apply])
  simp only[Derivation.leibniz,smul_eq_mul,map_add,ha,hk]
  ring
theorem ascend(ho:Orbit φ M d δ)
  (hv:∀i:J,i<3→M.v i=M.D*after 3 i)
  (he:φ G=0)(h₃:pderiv 3 G=0):
  φ (dr d 1 (after 3) G)=0:=by
 have hm:M.differential d G=M.D*dr d 1 (after 3) G:=by
  rw[aeH.differential,aeJ,aeJ,one_mul,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl (fun i _=> ?_)
  by_cases h:i<3
  · rw[hv i h,mul_assoc]
  have hi:i=3:=by omega
  rw[hi,h₃,mul_zero,mul_zero,mul_zero]
 have hh:=ho.coeff G
 rw[hm,map_mul,he,map_zero] at hh
 exact mul_left_cancel₀ ho.denom hh
theorem acv[Infinite E](hd:dim (RingHom.ker φ)=2)
  (hh:φ H=0)(hn:φ (pderiv 3 H)≠0)
  (ho:Orbit φ M d δ)(hv:∀i:J,i<3→M.v i=M.D*after 3 i)
  (G:Poly E)(he:φ G=0)(h₂:pderiv 2 G=0)(h₃:pderiv 3 G=0):
  ∀i:J,i.val<2→φ (pderiv i G)=0:=by
 obtain⟨Q,hQ⟩:=bo3 hd hh hn
 obtain⟨a,ha⟩:=hQ G he (by rw[h₃,map_zero])
 obtain⟨b,hb⟩:=hQ _ (ascend ho hv he h₃)
  (by rw[aS6 _ _ 2 3 (by decide),h₃,h₂,map_zero,zero_add,map_zero])
 have hcross (i j:J) (hj:φ (pderiv j G)=0) (h:i.val+1=j.val):
   φ (pderiv i G)=0:=by
  have hz:φ (dr d 1 (after 3) (pderiv j G))=0:=
   ascend ho hv hj (by rw[pderiv_comm,h₃,map_zero])
  have hx:=hb j
  rw[aS6 _ _ i j h,map_add,hz,zero_add] at hx
  rw[ha] at hj
  by_cases e:a=0
  · rw[ha,e,zero_mul]
  rw[hx,(mul_eq_zero.mp hj).resolve_left e,mul_zero]
 have h₁:=hcross 1 2 (by rw[h₂,map_zero]) (by decide)
 intro i hi
 fin_cases i
 · exact hcross 0 1 h₁ (by decide)
 · exact h₁
 · contradiction
 · contradiction
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
theorem bph(ho:Orbit φ M d δ)(h:φ G=0)
  (hq:∀i,pderiv i G=0):
  φ (shift d G)=0:=by
 have he:=ho.coeff G
 rw[aeH.differential,aeJ] at he
 simp only[hq,mul_zero,sum_const_zero,add_zero,map_mul,h,map_zero] at he
 exact(mul_eq_zero.mp he).resolve_left ho.denom
theorem bpg(d:Derivation ℤ E E)(hq:∀i,pderiv i G=0):
  ∀i,pderiv i (shift d G)=0:=by
 intro i
 ext a
 rw[coeff_pderiv,shift_coeff]
 have h:=coeff_pderiv (i:=i) G a
 rw[hq,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at h
 rw[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 rcases mul_eq_zero.mp h.symm with h|h
 · rw[h,map_zero,zero_mul]
 rw[h,mul_zero]
theorem reduced(hd:afS k d)(h:ayJ k L G):
  ayJ k (L-1) (shift d G):=by
 intro j
 obtain⟨f,hf,he⟩:=h j
 exact⟨Polynomial.derivative f,(Polynomial.natDegree_derivative_le f).trans
  (Nat.sub_le_sub_right hf 1),by rw[shift_coeff,←he,hd]⟩
theorem last(ho:Orbit φ M d δ)(hd:afS k d)(h:ayJ k L P)
  (hn:P≠0)(hc:bov P n w)(he:φ P=0)(hq:∀i,pderiv i P=0):
  ∃G,G≠0∧φ G=0∧bov G n w∧ayJ k L G ∧
   (∀i,pderiv i G=0)∧shift d G=0:=by
 induction L generalizing P with
 | zero=>
  refine⟨P,hn,he,hc,h,hq,?_⟩
  ext i
  obtain⟨f,hf,ha⟩:=h i
  rw[shift_coeff,←ha,hd,Polynomial.eq_C_of_natDegree_eq_zero
   (Nat.eq_zero_of_le_zero hf),Polynomial.derivative_C,map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 | succ L ih=>
  by_cases hz:shift d P=0
  · exact⟨P,hn,he,hc,h,hq,hz⟩
  obtain⟨G,hn,he,hc,hb,hq,hz⟩:=ih (reduced hd h) hz
   ⟨aoB d hc.1,aoB d hc.2⟩ (bph ho he hq) (bpg d hq)
  refine⟨G,hn,he,hc,?_,hq,hz⟩
  intro i
  obtain⟨f,hf,ha⟩:=hb i
  exact⟨f,Nat.le_succ_of_le hf,ha⟩
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{P Q:Poly E}{m n r s w a b:ℕ}{i:J}
theorem Normal.cons{l:List J}(h:Normal l)(hi:2≤ i.val):
  Normal (i::l):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|hj
 · exact hi
 exact h j hj
theorem boy(l:List J)(P Q:Poly E):
  bow l (P+Q)=bow l P+bow l Q:=by
 induction l generalizing P Q with
 | nil=>rfl
 | cons i l ih=>
  change bow l (pderiv i (P+Q))=bow l (pderiv i P)+bow l (pderiv i Q)
  rw[map_add,ih]
theorem boY.step(h:boY φ P m)(hi:2≤ i.val):
  boY φ (pderiv i P) (m-1):=by
 intro a ha hl
 exact h _ (ha.cons hi) (by rw[List.length_cons];omega)
theorem boY.iter(h:boY φ P m)(hi:2≤ i.val)(k:ℕ):
  boY φ ((pderiv i)^[k] P) (m-k):=by
 induction k with
 | zero=>exact h
 | succ k ih=>
  rw[Function.iterate_succ_apply',show m-k.succ=m-k-1 by omega]
  exact ih.step hi
theorem boY.mul(h:boY φ P m)(g:boY φ Q n):
  boY φ (P*Q) (m+n):=by
 intro l hl hn
 induction l generalizing P Q m n with
 | nil=>
  change φ (P*Q)=0
  rw[map_mul]
  simp only[List.length_nil] at hn
  by_cases hm:0< m
  · rw[h.zero hm,zero_mul]
  rw[g.zero (by omega),mul_zero]
 | cons i l ih=>
  have hi:=hl i (List.mem_cons_self ..)
  rw[List.length_cons] at hn
  change φ (bow l (pderiv i (P*Q)))=0
  rw[pderiv_mul,boy,map_add,ih (h.step hi) g hl.tail (by omega),
   ih h (g.step hi) hl.tail (by omega),add_zero]
theorem boY.pow(h:boY φ P m)(k:ℕ):boY φ (P^k) (k*m):=by
 induction k with
 | zero=>
  intro a _ ha
  omega
 | succ k ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul h
theorem boY.combine(h:boY φ P m)(g:boY φ Q n)(a b:ℕ):
  boY φ (P^a*Q^b) (a*m+b*n):=(h.pow a).mul (g.pow b)
theorem bov.times(h:bov P n w)(g:bov Q r s):
  bov (P*Q) (n+r) (w+s):=⟨h.1.mul g.1,h.2.mul g.2⟩
theorem bov.power(h:bov P n w)(a:ℕ):
  bov (P^a) (a*n) (a*w):=⟨h.1.pow a,h.2.pow a⟩
theorem bov.pd(h:bov P n w)(i:J):
  bov (pderiv i P) (n-1) (w-i.val):=⟨h.1.pd i,h.2.pd i⟩
theorem bov.khM(h:bov P n w)(i:J)(k:ℕ):
  bov ((pderiv i)^[k] P) (n-k) (w-k*i.val):=by
 induction k with
 | zero=>simpa only[Function.iterate_zero_apply,Nat.zero_mul,Nat.sub_zero] using h
 | succ k ih=>
  rw[Function.iterate_succ_apply',Nat.succ_mul,show n-k.succ=n-k-1 by omega,
    show w-(k*i.val+i.val)=w-k*i.val-i.val by omega]
  exact ih.pd i
end aaa.bn8
end
end
section
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{P:Poly E}{n w m p:ℕ}
/-- The k-fold ordinary derivative multiplies by a block of k
consecutive integers, even when the ambient degree is much larger than p. -/
theorem khG(i:J)(a:J →₀ ℕ)(k:ℕ)(P:Poly E):
  ((pderiv i)^[k] P).coeff a =
   P.coeff (a+Finsupp.single i k)*(((a i+1).ascFactorial k:ℕ):E):=by
 induction k generalizing P with
 | zero=>simp
 | succ k ih=>
  rw[Function.iterate_succ_apply,ih,coeff_pderiv,Finsupp.add_apply,
   Finsupp.single_eq_same,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,
   Nat.cast_add,Nat.cast_add,Nat.cast_one,Finsupp.single_add,
   ←add_assoc a]
  ring
theorem khL[CharP E p](hp:0<p)(i:J)(P:Poly E):
  (pderiv i)^[p] P=0:=by
 ext a
 rw[khG,MvPolynomial.coeff_zero]
 have hx:p∣(a i+1).ascFactorial p:=
  (Nat.dvd_factorial hp le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)
 rw[(CharP.cast_eq_zero_iff E p _).mpr hx,mul_zero]
 rfl
theorem khK{i:J}(h:pderiv i P=0)(j:J)(k:ℕ):
  pderiv i ((pderiv j)^[k] P)=0:=by
 induction k with
 | zero=>exact h
 | succ k ih=>rw[Function.iterate_succ_apply',pderiv_comm,ih,map_zero]
/-- Select the last nonzero derivative in one direction. This preserves
any other coordinate partials that already vanished identically. -/
theorem aOX[CharP E p](hp:0<p)(i:J)(hne:P≠0)(hc:bov P n w):
  ∃k<p,let G:=(pderiv i)^[k] P
       G≠0∧bov G n w∧pderiv i G=0∧ ∀j,pderiv j P=0→pderiv j G=0:=by
 let S:=(range p).filter (fun k=>(pderiv i)^[k] P≠0)
 have hS:S.Nonempty:=⟨0,mem_filter.mpr ⟨mem_range.mpr hp,hne⟩⟩
 let k:=S.max' hS
 obtain⟨hk,hlive⟩:=mem_filter.mp (S.max'_mem hS)
 have hk':k<p:=mem_range.mp hk
 refine⟨k,hk',hlive,(hc.khM i k).mono (Nat.sub_le ..) (Nat.sub_le ..),?_,
  fun j hj=>khK hj i k⟩
 change pderiv i ((pderiv i)^[k] P)=0
 rw[←Function.iterate_succ_apply' (pderiv i) k P]
 by_cases he:k+1=p
 · rw[Nat.succ_eq_add_one,he];exact khL hp i P
 by_contra hf
 have hh:k+1∈S:=mem_filter.mpr ⟨mem_range.mpr (by omega),hf⟩
 have:k+1≤k:=S.le_max' _ hh
 omega
/-- Isolate nonzero residues in the two normal directions without leaving
the original degree bounds. No separability or tangent hypothesis is used. -/
theorem boY.khH[CharP E p](hp:0<p)(h:boY φ P m)
  (hm:2*(p-1)< m)(hne:P≠0)(hc:bov P n w):
  ∃G,G≠0∧bov G n w∧φ G=0∧pderiv 2 G=0∧pderiv 3 G=0:=by
 obtain⟨k,hk,hk',h₁,h₂,_⟩:=aOX hp 2 hne hc
 obtain⟨t,ht,ht',h₃,h₄,h₅⟩:=aOX hp 3 hk' h₁
 have he:=(h.iter (i:=2) (by decide) k).iter (i:=3) (by decide) t
 exact⟨_,ht',h₃,he.zero (by omega),h₅ 2 h₂,h₄⟩
/-- The same isolation procedure preserves any invariant closed under
the two chosen coordinate partials. -/
theorem khJ[CharP E p](hp:0<p)(i j:J)
  (hne:P≠0)(hc:bov P n w)(I:Poly E→ Prop)(he:I P)
  (step:∀G,I G→ ∀a:J,a=i∨a=j→I (pderiv a G)):
  ∃G,G≠0∧bov G n w∧I G∧pderiv i G=0∧pderiv j G=0:=by
 have iter (G) (h:I G) (a:J) (hh:a=i∨a=j) (k:ℕ):
   I ((pderiv a)^[k] G):=by
  induction k with
  | zero=>exact h
  | succ k ih=>rw[Function.iterate_succ_apply'];exact step _ ih a hh
 obtain⟨k,_,hk,h₁,h₂,_⟩:=aOX hp i hne hc
 obtain⟨t,_,ht,h₃,h₄,h₅⟩:=aOX hp j hk h₁
 exact⟨_,ht,h₃,iter _ (iter _ he i (Or.inl rfl) k) j (Or.inr rfl) t,h₅ i h₂,h₄⟩
end aaa.bn8
end
end
section
noncomputable section
namespace aaa
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{P Q:Poly E}{n w m p L M:ℕ}
  {k:Type} [Field k][Algebra (Polynomial k) E]
theorem ayJ.mul(h:ayJ k L P)(g:ayJ k M Q):
  ayJ k (L+M) (P*Q):=by
 choose f hf hf' using h
 choose f₁ hg hg' using g
 intro a
 rw[MvPolynomial.coeff_mul]
 refine⟨∑x∈antidiagonal a,f x.1*f₁ x.2,?_,?_⟩
 · apply Polynomial.natDegree_sum_le_of_forall_le
   intro x _
   exact(Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (hf _) (hg _))
 rw[map_sum]
 exact sum_congr rfl fun x _=>by rw[map_mul,hf',hg']
theorem ayJ.one:ayJ k L (1:Poly E):=by
 intro a
 rw[MvPolynomial.coeff_one]
 split
 · exact⟨1,by simp,by simp⟩
 exact⟨0,by simp,by simp⟩
theorem ayJ.pow(h:ayJ k L P)(a:ℕ):ayJ k (a*L) (P^a):=by
 induction a with
 | zero=>rw[pow_zero];exact ayJ.one
 | succ a ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul h
variable[IsFractionRing (Polynomial k) E]
theorem ayJ.khN(h:ayJ k L P)(i:J)(a:ℕ):
  ayJ k L ((pderiv i)^[a] P):=by
 induction a with
 | zero=>exact h
 | succ a ih=>rw[Function.iterate_succ_apply'];exact ih.pd i
theorem ayJ.normal(h:ayJ k L P)(a:List J):
  ayJ k L (bn8.bow a P):=by
 induction a generalizing P with
 | nil=>exact h
 | cons i a ih=>exact ih (h.pd i)
namespace bn8
theorem boY.bo0[CharP E p](hp:0<p)(h:boY φ P m)
  (hm:2*(p-1)< m)(hne:P≠0)(hc:bov P n w)(hb:ayJ k L P):
  ∃G,G≠0∧bov G n w∧ayJ k L G∧φ G=0 ∧
   pderiv 2 G=0∧pderiv 3 G=0:=by
 obtain⟨a,ha,ha',h₁,h₂,_⟩:=aOX hp 2 hne hc
 obtain⟨t,ht,ht',h₃,h₄,h₅⟩:=aOX hp 3 ha' h₁
 have he:=(h.iter (i:=2) (by decide) a).iter (i:=3) (by decide) t
 exact⟨_,ht',h₃,(hb.khN 2 a).khN 3 t,he.zero (by omega),h₅ 2 h₂,h₄⟩
theorem boZ[CharP E p](hp:0<p)(hne:P≠0)(hc:bov P n w)
  (hb:ayJ k L P)(he:φ P=0)(h₂:pderiv 2 P=0)(h₃:pderiv 3 P=0)
  (step:∀G,φ G=0→pderiv 2 G=0→pderiv 3 G=0 →
   ∀i:J,i.val<2→φ (pderiv i G)=0):
  ∃G,G≠0∧bov G n w∧ayJ k L G∧φ G=0∧ ∀i,pderiv i G=0:=by
 let I (G:Poly E):=ayJ k L G∧φ G=0∧pderiv 2 G=0∧pderiv 3 G=0
 have hi:I P:=⟨hb,he,h₂,h₃⟩
 have hs (G) (h:I G) (a:J) (ha:a=0∨a=1):I (pderiv a G):=by
  have hl:a.val<2:=by rcases ha with rfl|rfl<;>decide
  obtain⟨hb',he',h₂',h₃'⟩:=h
  exact⟨hb'.pd a,step G he' h₂' h₃' a hl,
   by rw[pderiv_comm,h₂',map_zero],by rw[pderiv_comm,h₃',map_zero]⟩
 obtain⟨G,hG,hc',⟨hb',he',h₂',h₃'⟩,h₀',h₁'⟩:=khJ hp 0 1 hne hc I hi hs
 refine⟨G,hG,hc',hb',he',?_⟩
 intro i
 fin_cases i
 · exact h₀'
 · exact h₁'
 · exact h₂'
 · exact h₃'
end bn8
end aaa
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k p][CharP E p][Fact (Nat.Prime p)][PerfectField k][Infinite E]
  {r s t V:ℕ}
structure boa(φ:Poly E →+* F) (M:aeH E J) (d:Derivation ℤ E E)
  (δ:Derivation ℤ F F):Prop where
 size:dim (RingHom.ker φ)=2
 sep:∃H,φ H=0∧φ (pderiv 3 H)≠0
 orbit:Orbit φ M d δ
 acz:∀i:J,i<3→M.v i=M.D*after 3 i
def bn9(k:Type)[Field k][Algebra (Polynomial k) E]
  (φ:Poly E →+* F)(n w L:ℕ):Prop:=
 ∃P,P≠0∧φ P=0∧bov P n w∧ayJ k L P
def atH(k:Type)[Field k][Algebra (Polynomial k) E]
  (φ:Poly E →+* F)(n w L m:ℕ):Prop:=
 ∃P,P≠0∧boY φ P m∧bov P n w∧ayJ k L P
theorem bn9.bod(h:bn9 k φ n w L)(hn:n≤r)(hw:w≤ s)(hl:L≤V):
  bn9 k φ r s V:=by
 obtain⟨P,hp,he,hc,hb⟩:=h
 refine⟨P,hp,he,⟨hc.1.mono hn,hc.2.mono hw⟩,fun i=> ?_⟩
 obtain⟨f,hf,he⟩:=hb i
 exact⟨f,hf.trans hl,he⟩
theorem atH.power(h:atH k φ n w L m)(a:ℕ):
  atH k φ (a*n) (a*w) (a*L) (a*m):=by
 obtain⟨P,hp,he,hc,hb⟩:=h
 exact⟨P^a,pow_ne_zero _ hp,he.pow a,hc.power a,hb.pow a⟩
theorem atH.product(h:atH k φ n w L m)(g:atH k φ r s V t):
  atH k φ (n+r) (w+s) (L+V) (m+t):=by
 obtain⟨P,hp,he,hc,hb⟩:=h
 obtain⟨Q,hq,hf,hc',hb'⟩:=g
 exact⟨P*Q,mul_ne_zero hp hq,he.mul hf,hc.times hc',hb.mul hb'⟩
theorem boa.extract(hp:0<p)(h:boa φ M d δ)(hd:afS k d)
  (u:atH k φ n w L m)(hm:2*(p-1)< m):bn9 k φ (n/p) (w/p) (L/p):=by
 obtain⟨P,hp',ha,hb,hc⟩:=u
 obtain⟨H,hh,hn⟩:=h.sep
 obtain⟨G,hg,hc,hb,he,h₂,h₃⟩:=ha.bo0 hp hm hp' hb hc
 obtain⟨U,hu,hc,hb,he,hq⟩:=boZ hp hg hc hb he h₂ h₃
  (acv h.size hh hn h.orbit h.acz)
 obtain⟨Q,hq',he,hc,hb,hq,hs⟩:=last h.orbit hd hb hu hc he hq
 obtain⟨U₀,hz,hc,hb⟩:=roots hp hd hc hb hq hs
 refine⟨U₀,fun e=>hq' (hz.symm.trans (by rw[e,zero_pow hp.ne'])),?_,hc,hb⟩
 by_contra hne
 exact pow_ne_zero p hne (by rw[←map_pow,hz,he])
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
variable{x y a b c r s t u v A B D:ℕ}
theorem bn7(hr:0<r)
  (h:(2000*b-x*s)*(2000*c-y*r)<(x*r-2000*a)*(y*s-2000*w)):
  ∃u v,0<u*r+v*s ∧
   2000*(u*a+v*b)≤x*(u*r+v*s)∧2000*(u*c+v*w)≤y*(u*r+v*s):=by
 let u:=y*s-2000*w
 let v:=2000*c-y*r
 have hu:0<u:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
 have hx:2000*a≤x*r:=by
  have h':=Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  omega
 have hy:2000*w≤y*s:=by omega
 refine⟨u,v,add_pos_of_pos_of_nonneg (Nat.mul_pos hu hr) (by omega),?_,?_⟩
 · have he:u*(x*r-2000*a)=u*(x*r)-u*(2000*a):=Nat.mul_sub ..
   have hh:(2000*b)*v≤(x*s)*v+(x*r-2000*a)*u:=by
    have h₀:(2000*b-x*s)*v<(x*r-2000*a)*u:=h
    rw[Nat.sub_mul] at h₀
    omega
   rw[Nat.sub_mul] at hh
   have hx':=Nat.mul_le_mul_right u hx
   have hl:2000*a*u+2000*b*v≤x*r*u+x*s*v:=by omega
   convert hl using 1<;>ring
 · have hv:2000*c≤v+y*r:=by omega
   have hh:=Nat.mul_le_mul_right u hv
   have hl:(2000*c)*u≤(y*r)*u+ (y*s)*v-(2000*w)*v:=by
    rw[Nat.add_sub_assoc (Nat.mul_le_mul_right v hy)]
    rw[←Nat.sub_mul,←show u=y*s-2000*w from rfl,mul_comm u v]
    rw[add_mul,add_comm (v*u)] at hh
    exact hh
   have hy':=Nat.mul_le_mul_right v hy
   have he:2000*c*u+2000*w*v≤y*r*u+y*s*v:=by omega
   convert he using 1<;>ring
def factor(p u D:ℕ):=2*p*u/D+1
theorem aa5 (p u : ℕ) (hd : 0 < D) :
    2*p*u < factor p u D * D ∧ factor p u D * D ≤ 2*p*u + D := by
  unfold factor
  rw [add_mul,one_mul]
  exact ⟨by have := Nat.mod_lt (2*p*u) hd
            have := Nat.mod_add_div (2*p*u) D
            rw [mul_comm D] at this
            omega,Nat.add_le_add_right (Nat.div_mul_le_self _ _) _⟩
theorem squeeze(hd:0<u*r+v*s):
  2*p<factor p u (u*r+v*s)*r+factor p v (u*r+v*s)*s ∧
  factor p u (u*r+v*s)*r+factor p v (u*r+v*s)*s≤2*p+(r+s):=by
 let D:=u*r+v*s
 have hu:=aa5 p u hd
 have hv:=aa5 p v hd
 have hh:2*p*u*r+2*p*v*s <
   factor p u D*D*r+factor p v D*D*s:=by
  rcases (Nat.eq_zero_or_pos r) with hr|hr
  · have hs:0<s:=by by_contra! h;rw[hr,mul_zero,Nat.eq_zero_of_le_zero h,mul_zero] at hd;omega
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hu.1.le)
     (Nat.mul_lt_mul_of_pos_right hv.1 hs)
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu.1 hr)
   (Nat.mul_le_mul_right _ hv.1.le)
 have hl:=Nat.add_le_add (Nat.mul_le_mul_right r hu.2) (Nat.mul_le_mul_right s hv.2)
 constructor
 · apply lt_of_mul_lt_mul_right _ (Nat.zero_le D)
   convert hh using 1<;>unfold D<;>ring
 apply Nat.le_of_mul_le_mul_right _ hd
 convert hl using 1<;>ring
theorem ratio(hd:0<u*r+v*s)(hn:1000*(a+b)<3*p)
  (hx:2000*(u*a+v*b)≤(1000*x+997)*(u*r+v*s)):
  (factor p u (u*r+v*s)*a+factor p v (u*r+v*s)*b)/p≤x:=by
 let D:=u*r+v*s
 have hu:=aa5 p u hd
 have hv:=aa5 p v hd
 have hh:=Nat.add_le_add (Nat.mul_le_mul_right a hu.2) (Nat.mul_le_mul_right b hv.2)
 have ht:=Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left p hx)
  (Nat.mul_lt_mul_of_pos_right hn hd)
 have hp:0<p:=by omega
 apply Nat.le_of_lt_succ
 rw[Nat.div_lt_iff_lt_mul hp]
 apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1000*D))
 calc
  _=1000*(factor p u D*D*a+factor p v D*D*b):=by unfold D;ring
  _≤1000*((2*p*u+D)*a+(2*p*v+D)*b):=Nat.mul_le_mul_left _ hh
  _=p*(2000*(u*a+v*b))+1000*(a+b)*D:=by ring
  _<_:=ht
  _=_:=by unfold D;rw[Nat.succ_eq_add_one];ring
theorem height(hp:0<p)(ha:a≤r*256731840)
  (hb:b≤ s*256731840)(hm:u*r+v*s≤4*p):
  (u*a+v*b)/p≤1100000000:=by
 apply Nat.le_of_lt_succ
 rw[Nat.div_lt_iff_lt_mul hp]
 have hh:=Nat.add_le_add (Nat.mul_le_mul_left u ha) (Nat.mul_le_mul_left v hb)
 rw[←mul_assoc,←mul_assoc,←add_mul] at hh
 omega
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k p][CharP E p][Fact (Nat.Prime p)][PerfectField k][Infinite E]
  {r s t V:ℕ}
theorem amB{i:J}(hc:bov G n w)(he:pderiv i G≠0):
  1≤n∧i.val≤w:=by
 have hi:i∈G.vars:=by by_contra h;exact he (pderiv_eq_zero_of_notMem_vars h)
 obtain⟨a,ha,hi⟩:=an0 hi
 obtain⟨u,rfl⟩:=aoo hi
 have h₁:=hc.1 _ ha
 have h₂:=hc.2 _ ha
 rw[map_add,Finsupp.weight_single,one_smul] at h₁ h₂
 exact⟨(Nat.le_add_left _ _).trans h₁,(Nat.le_add_left _ _).trans h₂⟩
theorem deep{a:List J}(hc:bov G n w)(ha:aaa.bn8.Normal a)(he:bow a G≠0):
  a.length≤n∧2*a.length≤w:=by
 induction a generalizing G n w with
 | nil=>simp
 | cons i a ih=>
  change bow a (pderiv i G)≠0 at he
  have hz:pderiv i G≠0:=by
   intro h
   apply he
   rw[h]
   have h':=boy a (0:Poly E) 0
   rw[zero_add] at h'
   exact add_left_cancel (h'.symm.trans (add_zero _).symm)
  have hw:=amB hc hz
  have ht:=ih (hc.pd i) ha.tail he
  have hi:=ha i (List.mem_cons_self ..)
  rw[List.length_cons]
  omega
theorem positive(h:bn9 k φ n w L):0<n:=by
 obtain⟨G,hg,he,hc,_⟩:=h
 have ht:=acP hc.1
 by_contra! hn
 have hz:=totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree=0 by omega)
 rw[hz] at he
 apply hg
 rw[hz]
 have hi:=(map_eq_zero_iff (φ.comp C) (RingHom.injective _)).mp he
 rw[hi,map_zero]
theorem boa.aay(h:boa φ M d δ)(hd:afS k d)
  (u:atH k φ n w L m)(hn:n<p):m≤n∧2*m≤w:=by
 by_contra hbad
 have hh:atH k φ n w L (2*(p-1)+1):=by
  obtain⟨P,hp,ha,hb,hc⟩:=u
  refine⟨P,hp,?_,hb,hc⟩
  intro a h₁ _
  by_cases h₂:a.length< m
  · exact ha a h₁ h₂
  by_cases hz:bow a P=0
  · rw[hz,map_zero]
  have ht:=deep hb h₁ hz
  omega
 have hz:=positive (h.extract (p:=p) (by omega) hd hh (by omega))
 rw[Nat.div_eq_of_lt hn] at hz
 exact Nat.lt_irrefl _ hz
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k 2130706433][CharP E 2130706433][PerfectField k][Infinite E]
  {r s t V x y:ℕ}
local notation "primeK" => (2130706433:ℕ)
theorem boa.one(h:boa φ M d δ)(hd:afS k d)
  (a:atH k φ n w L m)(hm:0< m)(hn:n<primeK)
  (hl:L≤ m*256731840):
  let b:=4261412864/m+1
  if m≤2 then bn9 k φ n w 1100000000
  else bn9 k φ (b*n/primeK) (b*w/primeK) 1100000000:=by
 letI:Fact (Nat.Prime primeK):=CharP.char_is_prime_of_pos E primeK
 intro b
 split
 · obtain⟨P,hp,ha,hc,hb⟩:=a
   have he:bn9 k φ n w L:=⟨P,hp,ha.zero hm,hc,hb⟩
   exact he.bod le_rfl le_rfl (by omega)
 have hb:2*(primeK-1)<b*m:=by
  have hdiv:=Nat.mod_add_div 4261412864 m
  have hlt:=Nat.mod_lt 4261412864 hm
  unfold b
  rw[mul_comm _ m,mul_add,mul_one]
  omega
 refine(h.extract (p:=primeK) (by decide) hd (a.power b) hb).bod le_rfl le_rfl ?_
 have hmn:=(h.aay hd a hn).1
 have hc:b*m≤4*primeK:=by
  have hl:=Nat.div_mul_le_self 4261412864 m
  unfold b
  rw[add_mul,one_mul]
  omega
 simpa using (height (p:=primeK) (u:=b) (v:=0) (s:=0) (b:=0) (by decide) hl
  (by decide) (by simpa using hc))
theorem boa.two(h:boa φ M d δ)(hd:afS k d)
  (a:atH k φ n w L m)(b:atH k φ r s V t)
  (hm:0< m)(hn:n≤1000000)(hw:w≤1000000)
  (hr:r≤1000000)(hs:s≤1000000)
  (hl:L≤ m*256731840)(hv:V≤t*256731840)
  (hcut:(2000*r-(1000*x+997)*t)*(2000*w-(1000*y+997)*m) <
   ((1000*x+997)*m-2000*n)*((1000*y+997)*t-2000*s)):
  bn9 k φ x y 1100000000:=by
 letI:Fact (Nat.Prime primeK):=CharP.char_is_prime_of_pos E primeK
 have hmn:=(h.aay (p:=primeK) hd a (by omega)).1
 have htr:=(h.aay (p:=primeK) hd b (by omega)).1
 obtain⟨u,v,ht,hx,hy⟩:=bn7 hm hcut
 have hq:=squeeze (p:=primeK) ht
 have he:=(a.power (factor primeK u (u*m+v*t))).product
  (b.power (factor primeK v (u*m+v*t)))
 exact(h.extract (p:=primeK) (by decide) hd he (by omega)).bod
  (ratio ht (by omega) hx) (ratio ht (by omega) hy)
  (height (by decide) hl hv (by omega))
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k 2130706433][CharP E 2130706433][PerfectField k][Infinite E]
  {r s t V x y:ℕ}
local notation "primeK" => (2130706433:ℕ)
open adI.Mix.Profile
local notation "Lot" => adI.Mix.Profile.Law
def boe(k:Type)[Field k][Algebra (Polynomial k) E](φ:Poly E →+* F)
  (a:Lot):=atH k φ a.n a.w (a.t*256731840) a.t
def bob(k:Type)[Field k][Algebra (Polynomial k) E](φ:Poly E →+* F):=
 ∃c∈bog,bn9 k φ c.1 c.2 1100000000
theorem cover(h:bn9 k φ n w 1100000000)(ha:boh n w=true):bob k φ:=by
 obtain⟨c,hc,hl,hr⟩:=boi ha
 exact⟨c,hc,h.bod hl hr le_rfl⟩
theorem boa.aAS(h:boa φ M d δ)(hd:afS k d)
  (a:Lot)(ha:boe k φ a)(ht:0<a.t)
  (hn:a.n≤1000000)(hpay:a.aKV=true):bob k φ:=by
 letI:Fact (Nat.Prime primeK):=CharP.char_is_prime_of_pos E primeK
 have hw:=h.aay (p:=primeK) hd ha (by omega)
 have hx:=h.one hd ha ht (by omega) le_rfl
 rw[adI.Mix.Profile.Law.aKV,if_neg ht.ne',if_neg (by omega)] at hpay
 dsimp only at hx
 by_cases hg:a.t≤2
 · rw[if_pos hg] at hx hpay
   exact cover hx hpay
 rw[if_neg hg] at hx hpay
 exact cover hx hpay
theorem boa.boc(h:boa φ M d δ)(hd:afS k d)
  (a b:Lot)(ha:boe k φ a)(hb:boe k φ b)
  (ht:0<a.t)(hn:a.n≤1000000)(hw:a.w≤1000000)
  (hv:b.n≤1000000)(hz:b.w≤1000000)
  (hx:cut a b (1000*x+997) (1000*y+997)=true)(hy:boh x y=true):bob k φ:=
 cover (h.two hd ha hb ht hn hw hv hz le_rfl le_rfl (of_decide_eq_true hx)) hy
theorem boa.noY(h:boa φ M d δ)(hd:afS k d)
  (hn:¬bob k φ):NoY (boe k φ):=by
 constructor
 · intro a ha ht hp _
   exact Bool.eq_false_iff.mpr (fun h₀=>hn (h.aAS hd a ha ht hp h₀))
 intro a b ha hb ht hu hp hr hx hy
 apply Bool.eq_false_iff.mpr
 intro he
 apply hn
 rw[aax,if_neg ht.ne',if_neg hu.ne'] at he
 simp only[Bool.or_eq_true] at he
 rcases he with ((h₀|h₀)|h₀)|h₀
 · exact h.boc hd a b ha hb ht hp hr hx hy h₀ bof.1
 · exact h.boc hd b a hb ha hu hx hy hp hr h₀ bof.1
 · exact h.boc hd a b ha hb ht hp hr hx hy h₀ bof.2
 exact h.boc hd b a hb ha hu hx hy hp hr h₀ bof.2
end aaa.bn6
end
end
section
/- The short-equation bound follows the graph specialization in Harry0597's
   QuinticTangent18, adapted from espitau, Proximity Prize #1015,
   a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
   Here the trace and its single prolongation take place on the same orbit. -/
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{n w L:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
/-- All terms are compared on the same residue field. The equations for
    normality and parallelism are stated directly, also for small imports. -/
structure bo4(k:Type) [Field k] [Algebra (Polynomial k) E]
  (φ:Poly E →+* F)(M:aeH E J)(d:Derivation ℤ E E)(δ:Derivation ℤ F F)
  (n w L:ℕ)(Q:Poly E):Prop where
 law:Law Q 3 n (w+1)
 root:φ Q=0
 sep:φ (pderiv 3 Q)≠0
 bounded:ayJ k L Q
 short:aeU k Q
 first:(agF d Q).Small (fun _=>1) (2*(n-1))
 second:(agF d Q).Small Fin.val (2*w-3)
 orbit:Orbit φ (agF d Q) d δ
 normal:(agF d Q).differential d (agF d Q).D =
  (agF d Q).D*(agF d Q).R
 parallel:∀R,(agF d Q).D*M.differential d R -
  M.D*(agF d Q).differential d R∈RingHom.ker φ
 tangent:Tangent ((agF d Q).differential d) (RingHom.ker φ)
theorem bo8(d:Derivation ℤ E E)(Q:Poly E):
  (agF d Q).differential d (agF d Q).D =
   (agF d Q).D*(agF d Q).R:=by
 let B:=pderiv 3 Q
 let D:=Implicit.delta d (after 3) Q 3 B
 have he:(agF d Q).differential d B=B*D:=by
  simp only[B,D,agF,Implicit.agt,Implicit.delta,
   aeH.differential,aeJ,mul_sum,mul_add,mul_assoc]
 change (agF d Q).differential d (B*B)=(B*B)*(D+D)
 rw[Derivation.leibniz,smul_eq_mul,he]
 ring
theorem boa.boJ(h:boa φ M d δ)(he:φ Q=0)
  (hs:φ (pderiv 3 Q)≠0):Orbit φ (agF d Q) d δ:=by
 refine aws h.orbit.base ?_ he hs (avK d Q) ?_ (bo8 d Q)
 · intro i hi
   have hz:=h.orbit.coeff (MvPolynomial.X i)
   rw[aeH.differential,acE,h.acz i hi,map_mul] at hz
   have hnext:=mul_left_cancel₀ h.orbit.denom hz
   rw[awI d Q i hi,map_mul,←hnext]
   simp only[after,dite_eq_left hi]
 change φ (pderiv 3 Q*pderiv 3 Q)≠0
 rw[map_mul]
 exact mul_ne_zero hs hs
theorem bo6(h:ayJ k L Q)(hl:L≤1100000000)
  (hn:Q.totalDegree≤303):aeU k Q:=by
 let v:=algebraMap (Polynomial k) E
 obtain⟨G,rfl,hG⟩:=h.ayS
 have hg:G.support=(MvPolynomial.map v G).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈G.support):Finsupp.degree i≤303:=
  (le_totalDegree (hg ▸ hi)).trans hn
 refine⟨G,1212,1150000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw:=hG i
   omega
 intro i hi
 have hi':abo Fin.val (303*3) (MvPolynomial.map v G):=
  (agO (k:=3) (fun j:J=>by omega) _).mono
   (Nat.mul_le_mul_right _ hn)
 have hx:=hi' i (hg ▸ hi)
 have hdeg:=hm i hi
 omega
variable[CharP E 2130706433][Infinite E]
/-- A law involving just the first two coordinates cannot have a visible
    first derivative there. Consequently a trace needs at most one lift. -/
theorem boa.boK(h:boa φ M d δ)(hP:P≠0)(he:φ P=0)
  (hc:bn8.bov P n w)(hn:n≤303)(hw:3≤w):
  ∃Q,Law Q 3 n (w+1)∧Derived d P Q∧φ Q=0∧φ (pderiv 3 Q)≠0:=by
 have hp:=(RingHom.ker_isPrime φ).ne_top
 have hvar:=apa hp (show P∈RingHom.ker φ from he) hP
 let i:=P.vars.max' hvar
 have hi:i∈P.vars:=max'_mem _ _
 have hL:Law P i n w:=⟨acP hc.1,hc.2,fun _ h=>le_max' _ _ h⟩
 obtain⟨G,j,t,hg,hji,ht,hd,heG,hsG⟩:=hL.trace hi (Derived.base (d:=d))
  (p:=2130706433) (by omega) hp (show P∈RingHom.ker φ from he)
 change φ G=0 at heG
 change φ (pderiv j G)≠0 at hsG
 have hj:2≤j.val:=by
  by_contra hh
  obtain⟨R,hR,hR'⟩:=h.sep
  exact hsG (acv h.size hR hR' h.orbit h.acz G heG
   (hg.upper.silent (by omega)) (hg.upper.silent (by omega)) j (by omega))
 have htw:t≤w:=by omega
 by_cases h3:j=3
 · subst j
   exact⟨G,⟨hg.agv,hg.index.mono (by omega),hg.upper⟩,hd,heG,hsG⟩
 have h2:j=2:=by omega
 subst j
 let Q:=dr d 1 (after 3) G
 have hQ:Law Q 3 n (t+1):=hg.next (by decide)
 refine⟨Q,⟨hQ.agv,hQ.index.mono (by omega),hQ.upper⟩,hd.up 3,?_,?_⟩
 · exact ascend h.orbit h.acz heG (hg.upper.silent (by decide))
 unfold Q
 rwa[avD d hg.upper (by decide:(2:J).val+1=(3:J).val)]
open adI.Mix.Profile
end aaa.bn6
end
end
section
/- An orbit determines a pole driver even when its defining polynomial has
   no bound in the coefficient variable. The independent short equations
   can be retained. Uses the pole geometry from Harry0597's QuinticLocal18
   and QuinticSurface18, after espitau #1015, P16Arc015 and
   P17SurfaceSquareGroup, a12a547da9757db47b87bd1545a094bec36fa519. -/
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry boo bn8
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E F:Type} [Field E] [Field F] {φ:Poly E →+* F}
  {M N:aeH E J} {d:Derivation ℤ E E} {δ:Derivation ℤ F F}
  {R:boo.boj E} {s v a b c n w l:ℕ} {P Q G H:Poly E}
  {x:J→E} {B:Box J}
/-- Both estimates on a pole motion follow from the two estimates on its
    coefficients. This holds for every driver, including an implicit one. -/
private theorem boH {u:J→ℕ} (d:Derivation ℤ E E)
  (hG:abo u a (boo.sep R)) (hH:abo u (u 3+b) (boo.num d R))
  (hab:a≤b) (hh:a+b≤c) (hc:u 0≤c)
  (hu:∀i,abo u (u i+(b-a)) (after 3 i:Poly E)):
  (boo.bos d R).Small u c:=by
 have hv (i):abo u (u i+b) (boo.field d R i):=by
  unfold boo.field
  apply((hG.mul (hu i)).mono (by omega:a+(u i+(b-a))≤u i+b)).sub
  split
  · subst i
    exact hH
  exact abo.zero
 have he:=adX d _ _ (hG.mono hab) hv hG
 exact⟨(hG.mul hG).mono (by omega),(he.add he).mono hh,
  fun i=>(hG.mul (hv i)).mono (by omega),hc⟩
theorem boB (d:Derivation ℤ E E) (R:boo.boj E):
  (boo.bos d R).differential d (boo.bos d R).D =
   (boo.bos d R).D*(boo.bos d R).R:=by
 change boo.deriv d R (boo.sep R*boo.sep R) =
  (boo.sep R*boo.sep R)*(boo.vel d R (boo.sep R)+boo.vel d R (boo.sep R))
 rw[boo.aDU,Derivation.leibniz]
 simp only[smul_eq_mul]
 ring
/-- A driver, its caps and the original orbit, before removing any samples. -/
structure bok (φ:Poly E →+* F) (d:Derivation ℤ E E) (δ:Derivation ℤ F F)
  (s v:ℕ) (R:boo.boj E):Prop where
 data:boo.Data R (s/2) ((v+1)/2)
 orbit:Orbit φ (boo.bos d R) d δ
theorem bok.first (h:bok φ d δ s v R):
  (boo.bos d R).Small (fun _=>1) s:=by
 have:=h.data.ha
 exact boH (a:=s/2) (b:=s/2) d h.data.bou.1
  ((h.data.boI d).1.mono (by omega)) le_rfl (by omega) (by omega)
  (fun i=>(adL 3 i).mono (by omega))
theorem bok.second (h:bok φ d δ s v R):
  (boo.bos d R).Small Fin.val v:=by
 have:=h.data.hw
 exact boH (a:=(v+1)/2-1) (b:=(v+1)/2) d h.data.bou.2
  ((h.data.boI d).2.mono (by change (v+1)/2+3≤3+(v+1)/2;omega))
  (by omega) (by omega) (by change 0≤v;omega)
  (fun i=>(adK 3 i).mono (by omega))
theorem bok.ajR (h:bok φ d δ s v R):φ (boo.sep R)≠0:=by
 intro h₀
 apply h.orbit.denom
 change φ (boo.sep R*boo.sep R)=0
 rw[map_mul,h₀,zero_mul]
theorem bok.parallel (h:bok φ d δ s v R) (hm:Orbit φ M d δ):
  ∀p,(boo.bos d R).D*M.differential d p -
   M.D*(boo.bos d R).differential d p∈RingHom.ker φ:=by
 intro p
 apply RingHom.mem_ker.mpr
 rw[map_sub,map_mul,map_mul,h.orbit.coeff,hm.coeff]
 ring
theorem bok.tangent (h:bok φ d δ s v R):
  Tangent ((boo.bos d R).differential d) (RingHom.ker φ):=by
 intro p hp
 apply RingHom.mem_ker.mpr
 rw[h.orbit.coeff,RingHom.mem_ker.mp hp,map_zero,mul_zero]
theorem bok.regular (h:bok φ d δ s v R) (hm:Orbit φ M d δ)
  (hx:∀p∈RingHom.ker φ,eval x p=0)
  (hr:M.Regular d x) (hn:eval x (boo.sep R)≠0):
  (boo.bos d R).Regular d x:=by
 have hu:eval x (boo.bos d R).D≠0:=by
  change eval x (boo.sep R*boo.sep R)≠0
  rw[map_mul]
  exact mul_ne_zero hn hn
 have hv (i):eval x ((boo.bos d R).v i)=eval x (boo.bos d R).D*d (x i):=by
  have H:=hx _ (h.parallel hm (MvPolynomial.X i))
  rw[aeH.differential,aeH.differential,acE,acE,map_sub,map_mul,map_mul,hr.acz] at H
  exact mul_left_cancel₀ hr.unit (by rw[←sub_eq_zero];linear_combination -H)
 refine⟨hu,mul_left_cancel₀ hu ?_,hv⟩
 have H:=congrArg (eval x) (boB d R)
 rw[aeH.differential,agc d _ _ x hv,map_mul] at H
 exact H.symm
/-- A second independent equation can be kept for the graph argument. Only
    its separating partial and the driver's denominator need to be tested. -/
theorem bok.filter (h:bok φ d δ s v R) (hm:Orbit φ M d δ)
  (he:af0 B l s v) (hr:Law P 3 n w)
  (hp:φ (pderiv 3 P)≠0) (hs:s/2+(n-1)≤2*s)
  (hv:(v+1)/2-1+(w-3)≤2*v):
  ∃L,φ L≠0∧af2 B s v L 2∧ ∀x,(∀p∈RingHom.ker φ,eval x p=0) →
   M.Regular d x→eval x L≠0 →
   eval x (pderiv 3 P)≠0∧(boo.bos d R).Regular d x:=by
 refine⟨boo.sep R*pderiv 3 P,?_,⟨?_,?_⟩,?_⟩
 · rw[map_mul]
   exact mul_ne_zero h.ajR hp
 · rw[he.first]
   exact(h.data.bou.1.mul ((abo.acJ hr.agv).pd 3)).mono hs
 · rw[he.second]
   exact(h.data.bou.2.mul (hr.index.pd 3)).mono hv
 intro x hx hu hx'
 rw[map_mul] at hx'
 exact⟨right_ne_zero_of_mul hx',h.regular hm hx hu (left_ne_zero_of_mul hx')⟩
/-- Use the convention of Pole.field, namely W is minus top over den. -/
def boz (G H:Poly E):boo.boj E:=⟨G,fun _=> -H⟩
theorem boa.boA (h:boa φ M d δ) (hg:φ G≠0)
  (hh:φ G*δ (φ (MvPolynomial.X 3))=φ H):
  Orbit φ (boo.bos d (boz G H)) d δ:=by
 let R:=boz G H
 let N:=boo.bos d R
 have hd:φ N.D≠0:=by
  change φ (G*G)≠0
  rw[map_mul]
  exact mul_ne_zero hg hg
 have hv (i:J) (hi:i<3):φ (N.v i)=φ N.D*δ (φ (MvPolynomial.X i)):=by
  have hn:=h.orbit.coeff (MvPolynomial.X i)
  rw[aeH.differential,acE,h.acz i hi,map_mul] at hn
  have hx:=mul_left_cancel₀ h.orbit.denom hn
  change φ (G*(G*after 3 i-if i=3 then -H else 0)) =
   φ (G*G)*δ (φ (MvPolynomial.X i))
  rw[if_neg hi.ne,sub_zero,map_mul,map_mul,map_mul,hx,mul_assoc]
 have hv₃:φ (N.v 3)=φ N.D*δ (φ (MvPolynomial.X 3)):=by
  change φ (G*(G*after 3 3-if (3:J)=3 then -H else 0)) =
   φ (G*G)*δ (φ (MvPolynomial.X 3))
  simp only[if_true,after,lt_self_iff_false,dite_false,mul_zero,zero_sub,neg_neg,map_mul,
   mul_assoc,hh]
 have ha (p:Poly E):φ (N.differential d p)=φ N.D*δ (φ p):=by
  apply sub_eq_zero.mp
  rw[awk h.orbit.base hv p,hv₃,sub_self,zero_mul]
 refine⟨ha,hd,mul_left_cancel₀ hd ?_⟩
 symm
 change φ N.D*δ (φ N.D)=φ N.D*φ N.R
 rw[←ha]
 exact(congrArg φ (boB d R)).trans (map_mul φ N.D N.R)
theorem boa.direct (h:boa φ M d δ) (hy:Coordinates φ δ)
  (hg:φ G≠0) (hh:φ G*boL φ δ 4=φ H)
  (hG:bov G a b) (hH:bov H (a+1) (b+4))
  (hs:2*a≤ s) (hv:2*b+1≤v) (hs':2≤ s) (hv':7≤v):
  bok φ d δ s v (boz G H):=by
 have hx:boL φ δ 4=δ (φ (MvPolynomial.X 3)):=by
  rw[←hy 3];exact(boL.step φ δ (3:J).val).symm
 rw[hx] at hh
 refine⟨⟨by omega,by omega,⟨hG.1.mono (by omega),hG.2.mono (by omega)⟩,?_⟩,
  h.boA hg hh⟩
 intro d'
 exact⟨hH.1.neg.mono (by omega),hH.2.neg.mono (by omega)⟩
theorem boa.implicit (h:boa φ M d δ) (hl:Law P 3 n w)
  (he:φ P=0) (hp:φ (pderiv 3 P)≠0)
  (hs:2*(n-1)≤ s) (hv:2*(w-3)+1≤v)
  (hs':76≤ s) (hv':v=62∨v=76∨v=84∨84≤v):
  bok φ d δ s v (boo.boF P):=by
 refine⟨boo.boE hl hs hv hs' hv',?_⟩
 rw[boo.boG]
 exact h.boJ he hp
theorem boa.boN (h:boa φ M d δ) (hy:Coordinates φ δ) {A:ℕ→ Poly E}
  (he:Equation φ δ G H A 212 (90+(1-0)) 0):
  bok φ d δ 426 193 (boz G H):=by
 have hh:φ G*boL φ δ 4=φ H:=by
  simpa only[Function.iterate_zero_apply,range_zero,sum_empty,add_zero] using he.ode
 exact h.direct hy he.aGe hh he.g he.source Dp Dp Dp Dp
variable [CharP E 2130706433] [Infinite E]
theorem boa.boD (h:boa φ M d δ) (hp:P≠0) (he:φ P=0)
  (hc:bov P n w) (hn:n≤303) (hw:3≤w)
  (hs:2*(n-1)≤ s) (hv:2*w-3≤v)
  (hs':76≤ s) (hv':v=62∨v=76∨v=84∨84≤v):
  ∃Q,Law Q 3 n (w+1)∧φ Q=0∧φ (pderiv 3 Q)≠0 ∧
   bok φ d δ s v (boo.boF Q):=by
 obtain⟨Q,hq,_,eq,sq⟩:=h.boK hp he hc hn hw
 exact⟨Q,hq,eq,sq,h.implicit hq eq sq hs (by omega) hs' hv'⟩
theorem boa.boM (h:boa φ M d δ)
  (hz:∃P∈RingHom.ker φ,P≠0∧bov P 213 95):
  ∃R,bok φ d δ 426 193 R:=by
 obtain⟨P,hm,hp,hc⟩:=hz
 obtain⟨Q,_,_,_,hQ⟩:=h.boD hp (RingHom.mem_ker.mp hm) hc Dp Dp
  (s:=426) (v:=193) Dp Dp Dp Dp
 exact⟨_,hQ⟩
/-- Both exceptional cases of flex_cases use the same chart. -/
theorem boa.boC (h:boa φ M d δ) (hy:Coordinates φ δ)
  {I:Ideal (Poly E)} (hk:RingHom.ker φ=I) {A:ℕ→ Poly E}
  (hf:(P∈I∧(∀i,A i∈I)∧ ∃K∈I,K≠0∧bov K 213 95) ∨
   ∃t<6,(∀i,t< i→ A i∈I) ∧
    Equation φ δ (A t) (-P) (fun i=> -A i) 212 (90+(1-t)) t):
  (∃R,bok φ d δ 426 193 R) ∨
  ∃t,0<t∧t<6∧Equation φ δ (A t) (-P) (fun i=> -A i) 212 90 t:=by
 rcases hf with ⟨_,_,hz⟩ | ⟨t,ht,_,he⟩
 · left
   rw[←hk] at hz
   exact h.boM hz
 by_cases h₀:t=0
 · subst t
   exact Or.inl ⟨_,h.boN hy he⟩
 rw[show 90+(1-t)=90 by omega] at he
 exact Or.inr ⟨t,by omega,ht,he⟩
end aaa.bn6
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open aaa.bn8
variable{K₀:Type} [Field K₀]{φ:Poly E →+* K₀}{P:Polynomial (Poly E)}
 {u:K₀}{p:ℕ}
/-- The pole is minus the fourth derivative. The sign can be put into
each coefficient without changing its level. -/
theorem dPl(hx:x∈level B l Q m)(i:ℕ):
  (-1:Ext E ⧸ Q)^i*x∈level B l Q m:=by
 induction i with
 | zero=>rwa[pow_zero,one_mul]
 | succ i ih=>
  rw[show(-1:Ext E ⧸ Q)^(i+1)*x= -((-1:Ext E ⧸ Q)^i*x) by ring]
  exact Submodule.neg_mem _ ih
theorem dPk(ψ:(Ext E ⧸ Q) →+* K₀)
  (hu:∀f,ψ (up Q f)=φ f)(hz:ψ (pole Q)= -u)(i:ℕ)(f:Poly E):
  ψ (pole Q^i*((-1:Ext E ⧸ Q)^i*up Q f))=φ f*u^i:=by
 rw[map_mul,map_mul,map_pow,map_pow,map_neg,map_one,hz,hu,←mul_assoc,←mul_pow,
  neg_mul_neg,mul_one,mul_comm]
/-- Euler elimination at the specialized degree q, followed by a change
of sign and transport along the graph embedding. -/
theorem dPj[CharP E p][Q.IsPrime](hP:Bidegree P n w)(hs:af0 B l s v)
  (hn:500*n≤r*s*δ)(hw:500*w≤r*v*δ)
  (hr:0<r)(hp:r≤p)(hR:P.map φ≠0)
  (hroot:(Polynomial.X-Polynomial.C u)^r∣P.map φ)
  (ψ:(Ext E ⧸ Q) →+* K₀)(hi:Function.Injective ψ)
  (hu:∀f,ψ (up Q f)=φ f)(hz:ψ (pole Q)= -u):
  Nonempty (dOp B l Q (P.map φ).natDegree r δ):=by
 obtain⟨hrq,hqn,hqw,hlead,ad3,g,hg,hh⟩:=hP.gap hr hp hR hroot
 let q:=(P.map φ).natDegree
 let a:=P.coeff q
 have step (f:Poly E) (h:bov f n w):up Q f∈level B l Q (r*δ):=
  dOC hs h.1 h.2 (by rwa[Nat.mul_right_comm]) (by rwa[Nat.mul_right_comm])
 have hne:up Q a≠0:=by
  intro he
  apply hlead
  rw[←hu]
  exact(congrArg ψ he).trans (map_zero _)
 refine⟨⟨hr,hrq,(-1)^q*up Q a,
  dPl (step _ (ad3.mono (Nat.sub_le _ _) (Nat.sub_le _ _))) _,
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne,
  fun i=>(-1)^i*up Q (g i),?_,?_⟩⟩
 · intro i hi
   apply dPl
   exact step _ ((hh i hi).mono (by omega) (by omega))
 apply hi
 rw[dPk ψ hu hz,map_sum]
 exact hg.trans (sum_congr rfl (fun i _=>(dPk ψ hu hz i (g i)).symm))
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open aaa.bn8
variable{K₀:Type} [Field K₀]{φ:Poly E →+* K₀}{P:Polynomial (Poly E)}
 {u:K₀}{p:ℕ}{ι:Type}{T:Finset ι}{j₀:ι→J→E}{agx:ℚ}
/-- The numerator is for minus the fourth derivative. -/
theorem dPA{x₀:J→E}(h:(bos d R).Regular d x₀):
  eval x₀ (-num d R)=eval x₀ (sep R)*d (x₀ 3):=by
 have hn:=h.unit
 change eval x₀ (sep R*sep R)≠0 at hn
 rw[map_mul] at hn
 have hv:=h.acz 3
 change eval x₀ (sep R*field d R 3)=eval x₀ (sep R*sep R)*d (x₀ 3) at hv
 simp only[field,after,lt_self_iff_false,dite_false,ite_true,mul_zero,zero_sub,map_mul] at hv
 apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
 rw[←mul_assoc]
 exact hv
/-- The same graph equation holds on the sample points and in its
fraction field.  No extra derivation of the latter is needed. -/
theorem dPt[CharP E p](o:Origin d T j₀ P n w r)
  (hh:afQ B (base Q) T j₀ s v l agx m)(hs:af0 B l s v)
  (hdata:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(bos d R).Regular d (j₀ z))
  (ha:n+P.natDegree*(s/2)≤ m*s)(hb:w+P.natDegree*((v+1)/2-1)≤ m*v)
  (hk:RingHom.ker φ=base Q)(hu:φ (sep R)≠0)
  (hx:φ (-num d R)=φ (sep R)*u)(hp:p≠0)(hr:r≤p):
  (Polynomial.X-Polynomial.C u)^r∣P.map φ:=by
 letI:CharP K₀ p:=dOQ hp φ
 have h₁:bov (sep R) (s/2) ((v+1)/2-1):=hdata.bou
 have h₂:bov (-num d R) (s/2+1) ((v+1)/2-1+4):=
  bov.neg (bov.mono (hdata.boI d) le_rfl (by omega))
 apply dPB hr
 intro i hi
 let a:=([]:List (Fin 5)) ++ List.replicate i 4
 have hlen:a.length<r:=by simp[a,hi]
 rw[Polynomial.iterate_derivative_map,Polynomial.eval_map]
 have he:=o.akt a hlen
 unfold a at he
 rw[dPx.dPz] at he
 exact(o.degree.dOR i).transfer hh hs h₁ h₂
  ((Nat.add_le_add (Nat.sub_le n i) (Nat.mul_le_mul_right _ (dPy P i))).trans ha)
  ((Nat.add_le_add (Nat.sub_le w (4*i)) (Nat.mul_le_mul_right _ (dPy P i))).trans hb)
  hk hu hx (fun z=>d (j₀ z 3)) (fun z hz=>dPA (hreg z hz)) he
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open aaa.bn8
variable{K₀:Type} [Field K₀]{φ:Poly E →+* K₀}{P:Polynomial (Poly E)}
 {u:K₀}{p:ℕ}{ι:Type}{T:Finset ι}{j₀:ι→J→E}{agx:ℚ}
/-- A live coefficient and the actual sample vanishing data suffice
for a jump. The reduced degree q can be smaller than the formal degree. -/
theorem dPs[Q.IsPrime][CharP E p](o:Origin d T j₀ P n w r)
  (hh:afQ B (base Q) T j₀ s v l agx m)(hs:af0 B l s v)
  (hdata:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(bos d R).Regular d (j₀ z))
  (hroom:Room B l Q (sep R) (num d R) (last R))
  (ha:n+P.natDegree*(s/2)≤ m*s)(hb:w+P.natDegree*((v+1)/2-1)≤ m*v)
  (hn:500*n≤r*s*δ)(hw:500*w≤r*v*δ)
  (hp:p≠0)(hr:0<r)(hrp:r≤p)
  (hlive:∃i,P.coeff i∉base Q):
  ∃q,Nonempty (dOp B l Q q r δ):=by
 let ψ:=algebraMap (Ext E ⧸ Q) (FractionRing (Ext E ⧸ Q))
 let φ:=ψ.comp ((Ideal.Quotient.mk Q).comp (inc E).toRingHom)
 let y:= -(ψ (pole Q))
 have hi:Function.Injective ψ:=IsFractionRing.injective _ _
 have hφ (f:Poly E):ψ (up Q f)=φ f:=rfl
 have hk:RingHom.ker φ=base Q:=by
  ext f
  rw[RingHom.mem_ker,←hφ,←map_zero ψ,hi.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem
 have hu:φ (sep R)≠0:=by
  rw[←hφ,←map_zero ψ,ne_eq,hi.eq_iff]
  exact hroom.nonzero
 have hy:φ (-num d R)=φ (sep R)*y:=by
  unfold y
  rw[map_neg,←hφ,←hφ,←hroom.graph,map_mul,mul_neg,mul_comm]
 obtain⟨i,hi'⟩:=hlive
 have hR:P.map φ≠0:=by
  intro ht
  apply hi'
  rw[←hk,RingHom.mem_ker,←Polynomial.coeff_map,ht,Polynomial.coeff_zero]
 have hroot:=dPt o hh hs hdata hreg ha hb hk hu hy hp hrp
 exact⟨_,dPj o.degree hs hn hw hr hrp hR hroot ψ hi hφ (neg_neg _).symm⟩
end aaa.boo.boP
end
end
section
noncomputable section
namespace aaa.bo9
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open abk.agR
variable{ι:Type} [Fintype ι]{t:ι→ℕ}{m n w:ℕ}
  {P Q:Polynomial (MvPolynomial ι F)}
def pack(P:Polynomial (MvPolynomial ι F)):MvPolynomial (Option ι) F:=
 (optionEquivLeft F ι).symm P
def assign(w:ℕ)(t:ι→ℕ)(i:Option ι):=i.elim w t
def scale(w:ℕ)(t:ι→ℕ)(P:Polynomial (MvPolynomial ι F)):ℕ:=
 weightedTotalDegree (assign w t) (pack P)
theorem aAS(P:Polynomial (MvPolynomial ι F))(i:ℕ)(a:ι →₀ ℕ):
  (pack P).coeff (a.optionElim i)=(P.coeff i).coeff a:=by
 rw[←optionEquivLeft_coeff_coeff,pack,AlgEquiv.apply_symm_apply]
theorem nLt(t:ι→ℕ)(w i:ℕ)(a:ι →₀ ℕ):
  Finsupp.weight (assign w t) (a.optionElim i)=i*w+Finsupp.weight t a:=by
 rw[Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.weight_eq_sum]
 simp only[assign,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
  Option.elim_none,Option.elim_some,smul_eq_mul]
theorem nKU:
  scale w t P≤n↔ ∀i,P.coeff i≠0→i*w+weightedTotalDegree t (P.coeff i)≤n:=by
 unfold scale
 rw[agS]
 constructor
 · intro h i hi
   obtain⟨a,ha,he⟩:=(P.coeff i).support.exists_mem_eq_sup (support_nonempty.mpr hi)
    (Finsupp.weight t)
   have hg:=h (a.optionElim i) (mem_support_iff.mpr (by rw[aAS];exact mem_support_iff.mp ha))
   rwa[nLt,←he] at hg
 intro h a ha
 rw[mem_support_iff,←Finsupp.optionElim_some a,aAS] at ha
 have he:=h (a none) (fun hz=>ha (by rw[hz,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]))
 rw[←Finsupp.optionElim_some a,nLt]
 exact(Nat.add_le_add_left (le_weightedTotalDegree t (mem_support_iff.mpr ha)) _).trans he
theorem nKV(w:ℕ)(t:ι→ℕ)(hp:P≠0)(hq:Q≠0):
  scale w t (P*Q)=scale w t P+scale w t Q:=by
 unfold scale pack
 rw[map_mul,aia _ ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hp)
  ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hq)]
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.bo9
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open adI abk.agR
variable{k:Type} [Field k]{R S:Polynomial (ahI k)}{r s t:ℕ}
private abbrev fibre(k:Type)[Field k]:=FractionRing (Polynomial k)
private def nKS(k:Type)[Field k]:ahI k →+* Poly (fibre k):=
 MvPolynomial.map (algebraMap (Polynomial k) _)
def agv(R:Polynomial (ahI k)):ℕ:=
 scale 1 1 (R.map (nKS k))
def index(R:Polynomial (ahI k)):ℕ:=
 scale 4 Fin.val (R.map (nKS k))
def vertical(R:Polynomial (ahI k)):ℕ:=
 scale 0 (Raw.weight 0) (R.map Raw.wide)
theorem dWZ:agv R≤n↔ ∀i,R.coeff i≠0 →
  i+(R.coeff i).totalDegree≤n:=by
 have hi:Function.Injective (nKS k):=Raw.aEo
 unfold agv
 rw[nKU]
 simp only[Polynomial.coeff_map,map_ne_zero_iff _ hi,mul_one,weightedTotalDegree_one]
 simp only[nKS,Raw.ajn]
theorem nKT:index R≤w↔ ∀i,R.coeff i≠0 →
  i*4+Raw.index (R.coeff i)≤w:=by
 have hi:Function.Injective (nKS k):=Raw.aEo
 unfold index
 rw[nKU]
 simp only[Polynomial.coeff_map,map_ne_zero_iff _ hi]
 exact forall_congr' fun i=>imp_congr_right fun _=>by
  change i*4+aae.idx (nKS k (R.coeff i))≤w↔_
  rw[nKS,Raw.ajo]
theorem bpb:vertical R≤ m↔ ∀i,R.coeff i≠0 →
  Raw.altitude 0 (R.coeff i)≤ m:=by
 unfold vertical
 rw[nKU]
 have hi:Function.Injective (Raw.wide (k:=k)):=
  (injective_iff_map_eq_zero _).mpr fun _ h=>by by_contra hn;exact Raw.aFs hn h
 simp only[Polynomial.coeff_map,map_ne_zero_iff _ hi,mul_zero,zero_add]
 rfl
private theorem nKR(h:R≠0):R.map (nKS k)≠0:=by
 intro he
 exact h (Polynomial.map_injective (nKS k) Raw.aEo (he.trans (Polynomial.map_zero _).symm))
theorem dW0(h:R≠0)(g:S≠0):
  agv (R*S)=agv R+agv S:=by
 unfold agv
 rw[Polynomial.map_mul,nKV _ _ (nKR h) (nKR g)]
theorem aGc(h:R≠0)(g:S≠0):index (R*S)=index R+index S:=by
 unfold index
 rw[Polynomial.map_mul,nKV _ _ (nKR h) (nKR g)]
theorem nKX(h:R≠0)(g:S≠0):vertical (R*S)=vertical R+vertical S:=by
 have hi:Function.Injective (Raw.wide (k:=k)):=
  (injective_iff_map_eq_zero _).mpr fun _ h=>by by_contra hn;exact Raw.aFs hn h
 have hn (P:Polynomial (ahI k)) (hp:P≠0):P.map Raw.wide≠0:=by
  intro he
  exact hp (Polynomial.map_injective _ hi (he.trans (Polynomial.map_zero _).symm))
 unfold vertical
 rw[Polynomial.map_mul,nKV _ _ (hn R h) (hn S g)]
theorem size(R:Polynomial (ahI k)):index R≤3*agv R+R.natDegree:=by
 apply nKT.mpr
 intro i hi
 have hw:=Raw.aGb (R.coeff i)
 have hn:=dWZ.mp (le_rfl:agv R≤agv R) i hi
 have ht:=Polynomial.le_natDegree_of_ne_zero hi
 omega
theorem d4m(R:Polynomial (ahI k))(i:ℕ)(hi:R.coeff i≠0):
  i≤agv R∧4*i≤ index R ∧
  R.coeff i∈box k (agv R-i) (index R-4*i) (index R-4*i):=by
 have hn:=dWZ.mp (le_rfl:agv R≤agv R) i hi
 have hw:=nKT.mp (le_rfl:index R≤ index R) i hi
 rw[aF7]
 omega
theorem nKW(hn:R≠0)(h:S∣R):
  agv S≤agv R∧index S≤ index R∧vertical S≤vertical R:=by
 obtain⟨G,rfl⟩:=h
 obtain⟨a,b⟩:=mul_ne_zero_iff.mp hn
 rw[dW0 a b,aGc a b,nKX a b]
 omega
end aaa.bo9
end
end
section
/- Convert the output of Orchard.Offer.get, keeping the bound in the
   coefficient variable separate from both bounds on the four variables. -/
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.agR adI bn8 bo9
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{k:Type} [Field k][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}{ι:Type}
  {T:Finset ι}{j:ι→J→E}{n w r L:ℕ}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem origin(bpa:∃R:Polynomial (ahI k),
  R≠0∧bo9.agv R≤n∧bo9.index R≤w∧bo9.vertical R≤L ∧
  Origin d T j (R.map toE) n w r)
  (hL:L≤1100000000):
  ∃P,Origin d T j P n w r∧ ∀i,ayJ k 1100000000 (P.coeff i):=by
 obtain⟨R,_,_,_,hv,h⟩:=bpa
 refine⟨R.map toE,h,?_⟩
 intro i
 rw[Polynomial.coeff_map]
 by_cases hi:R.coeff i=0
 · rw[hi,map_zero];exact ayJ.zero
 exact aze (Raw.aFw.mp ((bo9.bpb.mp hv i hi).trans hL))
end aaa.bn6
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open aaa.bn8 abk.Protocol
variable{P:Polynomial (Poly E)}{ι:Type}{T:Finset K}{j₀:K→J→E}
 {G:Ideal (Poly E)}{fee:ℚ}
/-- If the relation specializes nontrivially, the multiplicity calculation
applies on every regular heavy restriction of the sample. -/
theorem aai.akE[CharP E 2130706433](o:Origin d T j₀ P n w r)(hs:af0 B l s v)
  (hb:n≤184)(hc:w≤94)(hr:0<r)(hr':r≤3)
  (hn:500*n≤r*s*δ)(hw:500*w≤r*v*δ)
  (hlive:∃i,P.coeff i∉G):
  aai B G T j₀ l s v δ d fee:=by
 intro T' hT hh R hdata hreg Q hQ hbase hroom
 have hp:P.natDegree≤23:=o.degree.limit.2.trans (by omega)
 have ha:n+P.natDegree*(s/2)≤18000*s:=by
  have:=hs.agv
  have:=Nat.mul_le_mul_right (s/2) hp
  omega
 have hv:w+P.natDegree*((v+1)/2-1)≤18000*v:=by
  have:=hs.index
  have:=Nat.mul_le_mul_right ((v+1)/2-1) hp
  omega
 rw[←hbase] at hh hlive
 obtain⟨q,h⟩:=dPs (o.restrict hT) hh hs hdata hreg hroom ha hv hn hw
  (by decide:2130706433≠0) hr (by omega) hlive
 exact⟨q,r,h⟩
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open aaa.bn8 abk.Protocol
variable{T T₀:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E][CharP E 2130706433]
def Packet(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E)(T:Finset K)(j₀:K→J→E)(n w r:ℕ):Prop:=
 ∃P,Origin d T j₀ P n w r∧ ∀i,ayJ k 1100000000 (P.coeff i)
/-- The short equations are needed only when the relation disappears
coefficient by coefficient at the generic point. -/
theorem Options.build(h:Packet k₀ d T₀ j₀ n w r)(hT:T⊆T₀)
  (hb:n≤184)(hc:w≤94)(hr:0<r)(hr':r≤3)
  (recover:∀F:Poly E,F≠0→F∈G→ bov F n w →
   ayJ k₀ 1100000000 F→ boR k₀ G n (w+1)):
  Options k₀ G T j₀ d n w r:=by
 obtain⟨P,hP,hbox⟩:=h
 by_cases hlive:∃i,P.coeff i∉G
 · exact Or.inl fun _ _ _ _ _ _ hs hn hw=>
    aai.akE (hP.restrict hT) hs hb hc hr hr' hn hw hlive
 push Not at hlive
 let i:=P.natDegree
 have hn:P.coeff i≠0:=by
  unfold i
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP.akE
 exact Or.inr (recover _ hn (hlive i)
  ((hP.degree _ hn).2.2.mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (hbox i))
theorem c2Q.build(h₁:Packet k₀ d T₀ j₀ 97 50 1)
  (h₂:Packet k₀ d T₀ j₀ 141 74 2)(h₃:Packet k₀ d T₀ j₀ 184 94 3)
  (hT:T⊆T₀)
  (recover:∀{n w:ℕ}{P:Poly E},P≠0→ P∈G→ bov P n w →
   ayJ k₀ 1100000000 P→n≤303→3≤w→ boR k₀ G n (w+1)):
  c2Q k₀ G T j₀ d:=by
 constructor
 · exact Options.build h₁ hT Dp Dp Dp Dp
    (fun _ hp hm hc hx=>recover hp hm hc hx Dp Dp)
 · exact Options.build h₂ hT Dp Dp Dp Dp
    (fun _ hp hm hc hx=>recover hp hm hc hx Dp Dp)
 exact Options.build h₃ hT Dp Dp Dp Dp
  (fun _ hp hm hc hx=>recover hp hm hc hx Dp Dp)
end aaa.boo.boP
end
end
section
/- A coefficient that vanishes on the base surface yields a short
   equation with a separating last partial on the same surface. -/
noncomputable section
namespace aaa.bn6
open MvPolynomial abk.Geometry bn8
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP E 2130706433][Infinite E]
  {d:Derivation ℤ E E}{δ:Derivation ℤ F F}{M:aeH E J}
  {I:Ideal (Poly E)}{P:Poly E}{n w:ℕ}
theorem boa.recover(h:boa φ M d δ)(hd:afS k d)
  (hk:RingHom.ker φ=I)(hp:P≠0)(hm:P∈I)
  (hc:bov P n w)(hx:ayJ k 1100000000 P)(hn:n≤303)(hw:3≤w):
  ∃R,Law R 3 n (w+1)∧R∈I∧pderiv 3 R∉I∧aeU k R:=by
 subst I
 obtain⟨R,hr,hder,he,hs⟩:=h.boK hp (RingHom.mem_ker.mp hm) hc hn hw
 exact⟨R,hr,RingHom.mem_ker.mpr he,fun ht=>hs (RingHom.mem_ker.mp ht),
  bo6 (hder.azd hd hx) le_rfl (hr.agv.trans hn)⟩
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol abk.agR bn8 adI
open aaa.boo.boP
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:aeH E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:bon}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
/-- The polynomial P is fixed once for the full sample, before selecting a
prime surface inside the hypersurface or choosing either ambient chart. -/
structure Triple(k:Type) [Field k] [Algebra (Polynomial k) E]
  (d:Derivation ℤ E E)(T:Finset K)(j:K→J→E)
  (P:Polynomial (Poly E)):Prop where
 origin:Origin d T j P 184 94 3
 boxed:∀i,ayJ k 1100000000 (P.coeff i)
theorem Triple.dQw(bpa:∃R:Polynomial (ahI k),R≠0 ∧
  bo9.agv R≤184∧bo9.index R≤94 ∧
  bo9.vertical R≤137*178286-2*46108∧Origin d T j (R.map toE) 184 94 3):
  ∃P,Triple k d T j P:=by
 obtain⟨P,hP,hb⟩:=bn6.origin bpa (by decide)
 exact⟨P,hP,hb⟩
theorem Triple.restrict(h:Triple k d T₀ j P)(ht:T⊆T₀):Triple k d T j P:=
 ⟨h.origin.restrict ht,h.boxed⟩
theorem Triple.specialize(h:Triple k d T j P)
  (ha:φ (P.coeff P.natDegree)≠0):
  P.map φ≠0∧(P.map φ).natDegree=P.natDegree∧P.natDegree≤23:=by
 have hm:(P.map φ).coeff P.natDegree≠0:=by rw[Polynomial.coeff_map];exact ha
 refine⟨fun he=>hm (by rw[he,Polynomial.coeff_zero]),?_,h.origin.degree.limit.2⟩
 exact le_antisymm (Polynomial.natDegree_map_le) (Polynomial.le_natDegree_of_ne_zero hm)
theorem Triple.dPv(h:Triple k d T j P)(site:boa φ M d δ)
  (hd:afS k d)(hk:RingHom.ker φ=G)
  (ha:φ (P.coeff P.natDegree)=0)
  (hn:184-P.natDegree≤n)(hw:94-4*P.natDegree≤w)
  (hb:n≤303)(hc:3≤w):
  boR k G n (w+1):=by
 have he:P.coeff P.natDegree≠0:=by
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h.origin.akE
 have hm:P.coeff P.natDegree∈G:=by rw[←hk];exact RingHom.mem_ker.mpr ha
 exact site.recover hd hk he hm ((h.origin.degree _ he).2.2.mono hn hw)
  (h.boxed _) hb hc
/-- The transfer uses the original sample vanishing only on the heavy
restriction. The W-degree here is still the formal degree, at most 23. -/
theorem Triple.root{T':Finset K}(h:Triple k d T j P)
  (ht:T'⊆T)(agl:afQ B G T' j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:184+23*S≤ m*s)(hV:94+23*V≤ m*v)
  (hreg:∀z∈T',M.Regular d (j z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=G):
  (Polynomial.X-Polynomial.C (boL φ δ 4))^3∣P.map φ:=by
 have hq:P.natDegree≤23:=h.origin.degree.limit.2
 exact(h.origin.restrict ht).roots agl hs h₁ h₂
  ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _).trans hS)
  ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _).trans hV)
  hreg path hy hk (by decide:2130706433≠0) (by decide) []
end aaa.bn6
end
end
section
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol abk.agR bn8 adI
open aaa.boo.boP
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:aeH E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:bon}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
/-- The two lower-order inputs are global. Their coefficients are
examined in each residue field only when a fallback is used. -/
theorem Triple.dPN(h:Triple k d T j P)(site:boa φ M d δ)
  (hd:afS k d)(hk:RingHom.ker φ=G)(hT:T⊆T₀)
  (h₁:∃R:Polynomial (ahI k),
   R≠0∧bo9.agv R≤97∧bo9.index R≤50 ∧
   bo9.vertical R≤72*178286∧Origin d T₀ j (R.map toE) 97 50 1)
  (h₂:∃R:Polynomial (ahI k),
   R≠0∧bo9.agv R≤141∧bo9.index R≤74 ∧
   bo9.vertical R≤105*178286-46108∧Origin d T₀ j (R.map toE) 141 74 2):
  c2Q k G T j d:=by
 obtain⟨U,hU,hu⟩:=bn6.origin h₁ Dp
 obtain⟨V,hV,hv⟩:=bn6.origin h₂ Dp
 exact c2Q.build ⟨U,hU.restrict hT,hu⟩ ⟨V,hV.restrict hT,hv⟩
  ⟨P,h.origin,h.boxed⟩ (Subset.refl T)
  (fun hp hm hc hx hn hw=>site.recover hd hk hp hm hc hx hn hw)
namespace Triple
theorem first(rules:dOD k G T j d p)(batch:c2Q k G T j d)
  (hs:af0 B l 282 151)(pay:boQ B G T j l 282 151 2993578986 172 d p):
  Bound B G T j l 2993578986:=by
 rcases batch.one with h|h
 · exact pay (h _ _ _ _ _ _ hs Dp Dp)
 obtain⟨D,hD,ha,hb⟩:=dPd (s:=192) (v:=97) Dp Dp
  Dp Dp
 have hr:=rules.law hD (by unfold boO;decide+kernel:boO 3840504244 269)
  h (by unfold boo.boP.ajh;decide)
 exact Bound.scale (hr (aai.dOB hD.boX Dp Dp))
  rules.dimension hs hD.boX ha hb (by decide+kernel)
theorem second(rules:dOD k G T j d p)(batch:c2Q k G T j d)
  (hs:af0 B l s v)(hn:500*141≤2*s*a)(hw:500*74≤2*v*a)
  (hf:2993578986*282^2≤f*s^2∧2993578986*151^2≤f*v^2)
  (pay:boQ B G T j l s v f a d p):
  Bound B G T j l f:=by
 rcases batch.two with h|h
 · exact pay (h _ _ _ _ _ _ hs hn hw)
 obtain⟨D,hD,ha,hb⟩:=dPd (s:=282) (v:=151) Dp Dp
  Dp Dp
 have hr:=rules.law hD (by unfold boO;decide+kernel:boO 2993578986 172)
  h (by unfold boo.boP.ajh;decide)
 exact Bound.scale (first rules batch hD.boX hr) rules.dimension hs hD.boX ha hb hf
theorem narrow(rules:dOD k G T j d p)(batch:c2Q k G T j d)
  (hs:af0 B l 366 185)(pay:boQ B G T j l 366 185 2364933434 100 d p):
  Bound B G T j l 2364933434:=
 second rules batch hs Dp Dp (by decide+kernel) pay
end Triple
end aaa.bn6
end
end
end
section
section
/- A curve bound for a pole driver on the starting surface. This combines
   the two cases of QuinticSurface18.Fourth.Bounds.curves, adapted from
   espitau #1015, a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015
   and P17SurfaceSquareGroup, with regularity inherited along an orbit. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol ProximityPrize.Benchmark
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {M:aeH E J}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {R:boo.boj E}{s v a b c n w l:ℕ}{P:Poly E}{B:Box J}
  {I:Ideal (Poly E)}{T:Finset K}{f:Family}{ι:K →+* E}{u:E}
  {j:K→J→E}{basis:f.bom}{r:bon}
theorem bok.allow(h:bok φ d δ s v R)(hc:af0 B l s v):
  anJ (B.aeX E) (boo.sep R) (1/(l:ℚ)):=by
 have ha:af2 B s v (boo.sep R) 1:=by
  refine⟨?_,?_⟩
  · rw[hc.first,one_mul]
    exact h.data.bou.1.mono (by omega)
  rw[hc.second,one_mul]
  exact h.data.bou.2.mono (by omega)
 simpa only[Nat.cast_one] using ha.allowed hc.pos hc.horizontal hc.vertical
theorem bok.stream(h:bok φ d δ s v R)(hj:afR f ι u d j T 3 n)
  (hc:af0 B l s v)(hr:∀z∈T,(boo.bos d R).Regular d (j z)):
  anN f ι u j T B l n (boo.bos d R).D ((boo.bos d R).flow d):=
 (boo.bos d R).afe hr hj.init hj.constant hj.unit hj.char hj.ae6 hj.inside hj.inj
  hc.pos (by rw[hc.first];exact h.first) (by rw[hc.second];exact h.second)
  hc.horizontal hc.vertical
/-- On components where the denominator vanishes it is a scalar law. On the
    complement we remove the exceptional samples for one unit of tariff. -/
theorem bok.avr[CharP E 2130706433](h:bok φ d δ s v R)
  (hm:Orbit φ M d δ)(hk:RingHom.ker φ=I)
  (hz:∀z∈T,j z∈zeroLocus E I)(hreg:∀z∈T,M.Regular d (j z))
  (hj:afR f ι u d j T 3 n)(hc:af0 B l s v)(hs:s≤600)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  aeR (B.aeX E) I T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 have hv:=h.data.hw
 by_cases hG:boo.sep R∈P
 · have hg:boo.sep R≠0:=by
    intro e
    exact h.ajR (e ▸ map_zero φ)
   have hh:=apa hp.ne_top hG hg
   let i:=(boo.sep R).vars.max' hh
   have hi:i∈(boo.sep R).vars:=max'_mem _ _
   have hL:Law (boo.sep R) i (s/2) ((v+1)/2-1):=
    ⟨acP h.data.bou.1,h.data.bou.2,fun _ ha=>le_max' _ _ ha⟩
   exact(hj.sub (Subset.refl _) (by omega:i≤3)).boq hL hi
    (by omega:s/2<2130706433) hc (by omega) (by omega) hr hn hl
    P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
 rw[←agp,add_div]
 let S:=agn P T j
 have hi:S⊆T:=ago
 have hx:∀z∈S,j z∈zeroLocus E P:=fun _ a=>(agr.mp a).2
 apply ao8 (hj.inj.mono hi) hp hd hG (h.allow hc)
 let W:=S.filter fun z=>eval (j z) (boo.sep R)≠0
 have hw:W⊆S:=filter_subset _ _
 have sub:=hj.sub (hw.trans hi) (le_refl 3)
 have mv (z) (a:z∈W):(boo.bos d R).Regular d (j z):=by
  refine h.regular hm ?_ (hreg z (hi (hw a))) (mem_filter.mp a).2
  intro Q hQ
  rw[←aeval_eq_eval]
  exact hz z (hi (hw a)) Q (hk ▸ hQ)
 refine(h.stream sub hc mv).bor hr hn hl ?_ hp hd (fun z a=>hx z (hw a))
 simpa only[aeH.flow,eval_X,boo.bos] using sub.values
theorem bok.bop(h:bok φ d δ s v R)(hm:Orbit φ M d δ)
  (hk:RingHom.ker φ=I)(hz:∀z∈T,j z∈zeroLocus E I)
  (hreg:∀z∈T,M.Regular d (j z))(he:af0 B l s v)
  (hu:Law P 3 a w)(hp:pderiv 3 P∉I)
  (ha:a≤303)(hw:w≤132)(hs:202≤ s)(hv:86≤v):
  ∃L∉I,af2 B s v L 2∧ ∀z∈T,eval (j z) L≠0 →
   eval (j z) (pderiv 3 P)≠0∧(boo.bos d R).Regular d (j z):=by
 subst I
 obtain⟨L,hL,hL',hgood⟩:=h.filter hm he hu
  (fun he=>hp (RingHom.mem_ker.mpr he)) (by omega) (by omega)
 refine⟨L,fun he=>hL (RingHom.mem_ker.mp he),hL',fun z h'=> ?_⟩
 refine hgood (j z) ?_ (hreg z h')
 intro Q hQ
 rw[←aeval_eq_eval]
 exact hz z h' Q hQ
end aaa.bn6
end
end
section
/- From an active law of weight 145 one can obtain a separating law
   without paying an extra unit. This uses Harry0597's 71.18 trace and
   short-equation estimates based on espitau #1015, P16Arc015 and
   P17SurfaceSquareGroup, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {P:Poly E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{I:Ideal (Poly E)}{n w L:ℕ}
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
theorem bpl(h:ayJ k L P)(hl:L≤1100000000)
  (hn:P.totalDegree≤335):aeU k P:=by
 let v:=algebraMap (Polynomial k) E
 obtain⟨G,rfl,hG⟩:=h.ayS
 have hg:G.support=(MvPolynomial.map v G).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈G.support):Finsupp.degree i≤335:=
  (le_totalDegree (hg ▸ hi)).trans hn
 refine⟨G,1340,1190000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw:=hG i
   omega
 intro i hi
 have hi':abo Fin.val (335*3) (MvPolynomial.map v G):=
  (agO (k:=3) (fun j:J=>by omega) _).mono
   (Nat.mul_le_mul_right _ hn)
 have hx:=hi' i (hg ▸ hi)
 have hdeg:=hm i hi
 omega
variable[CharP E 2130706433][Infinite E]
theorem boa.bpk(h:boa φ M d δ)(hd:afS k d)
  (hk:RingHom.ker φ=I)(hp:pderiv 3 P≠0)(hm:P∈I)
  (hc:Law P 3 n w)(hx:ayJ k L P)
  (hn:n≤335)(hw:w≤145)(hl:L≤1100000000):
  boo.boP.boR k I 335 145:=by
 subst I
 have hmem:3∈P.vars:=by
  by_contra h₀
  exact hp (pderiv_eq_zero_of_notMem_vars h₀)
 obtain⟨G,i,t,hg,hi,ht,hder,he,hs⟩:=hc.trace hmem (Derived.base (d:=d))
  (p:=2130706433) (by omega) (RingHom.ker_isPrime φ).ne_top hm
 change φ G=0 at he
 change φ (pderiv i G)≠0 at hs
 have hj:2≤ i.val:=by
  by_contra hh
  obtain⟨R,hR,hR'⟩:=h.sep
  exact hs (acv h.size hR hR' h.orbit h.acz G he
   (hg.upper.silent (by omega)) (hg.upper.silent (by omega)) i (by omega))
 change t-i.val≤w-3 at ht
 by_cases h3:i=3
 · subst i
   exact⟨G,⟨hg.agv.trans hn,hg.index.mono (by omega),hg.upper⟩,he,hs,
    bpl (hder.azd hd hx) hl (hg.agv.trans hn)⟩
 have h2:i=2:=by omega
 subst i
 let Q:=dr d 1 (after 3) G
 have hQ:Law Q 3 n (t+1):=hg.next (by decide)
 refine⟨Q,⟨hQ.agv.trans hn,hQ.index.mono (by omega),hQ.upper⟩,?_,?_,
  bpl ((hder.up 3).azd hd hx) hl (hQ.agv.trans hn)⟩
 · exact ascend h.orbit h.acz he (hg.upper.silent (by decide))
 change φ (pderiv 3 (dr d 1 (after 3) G))≠0
 rwa[avD d hg.upper (by decide:(2:J).val+1=(3:J).val)]
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:aeH E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
/-- Ordinary-degree-only bounds suffice for the finite tangency test.
The speeds of M need not fit a single derivative step in the eventual
budget s,v. The leading-degree argument in the final cut is independent
of this auxiliary finite test. -/
theorem uLl(agl:afQ B I T j s v l u m)
  (hs:af0 B l s v)(h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (he:∀z∈T,eval (j z) H=0)
  (ha:H.totalDegree+n*S≤ m*s)(hb:3*H.totalDegree+n*V≤ m*v):
  af1 (M.differential d) I n H:=by
 have small {w:J→ℕ} {c k:ℕ} (hm:M.Small w c) (hw:abo w k H) (i:ℕ):
   abo w (k+i*c) ((M.differential d)^[i] H):=by
  induction i with
  | zero=>simpa
  | succ i ih=>
   rw[Function.iterate_succ_apply',Nat.succ_mul,←Nat.add_assoc]
   exact adX _ _ _ hm.denom hm.acz ih
 have hh:abo B.S H.totalDegree H:=by
  rw[hs.first]
  exact abo.acJ le_rfl
 have ht:abo B.T (3*H.totalDegree) H:=by
  rw[hs.second,Nat.mul_comm]
  exact agO (by intro i;omega) _
 intro i hi
 apply agl.contains (t:=1) (k:=m) _ (by decide) (by simp)
 · intro z hz
   exact(Tangent.agM (hreg z hz).acz 1).agJ
    (afF.mpr (by rw[aeval_eq_eval];exact he z hz)) n i hi
 exact⟨(small h₁ hh i).mono ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans ha),
  (small h₂ ht i).mono ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans hb)⟩
/-- Flexible version of Heavy.graph_implies_tangent. A regular equation
of degree ≤ b and a second equation of degree ≤ c suffice. We use n
derivative steps, with the split at affine degree c. -/
theorem uLm[CharP E p][Infinite E]
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)(hreg:∀z∈T,M.Regular d (j z))
  (hH:H∈I)(hsep:pderiv 3 H∉I)(hdeg:H.totalDegree≤b)
  (hbc:b≤c)(hn:b<n)(hp:n<p)
  (ha:c+n*S≤ m*s)(hb:3*c+n*V≤ m*v)
  (haux:∀Q∈I,Prime Q→Q∣H→pderiv 3 Q∉I →
   ∃W,W∉Ideal.span {Q}∧W.totalDegree≤c∧ ∀z∈T,eval (j z) W=0):
  Tangent (M.differential d) I:=by
 have agt {W:Poly E} (hw:W.totalDegree≤c) (he:∀z∈T,eval (j z) W=0):
   af1 (M.differential d) I n W:=
  uLl agl hs h₁ h₂ hreg he (by omega) (by omega)
 have hH':=agt (hdeg.trans hbc) (fun z hz=>by rw[←aeval_eq_eval];exact agl.agI z hz H hH)
 obtain⟨Q,hQ,hq,hd,hs',hst⟩:=avH agl.prime hH hsep hH'
 have hh:H≠0:=by rintro rfl;exact hsep (by simp)
 have hdq:=(totalDegree_le_of_dvd_of_isDomain hd hh).trans hdeg
 by_cases hlow:affineDegree I≤c
 · apply Tangent.low agl.prime agl.dim_eq hq hQ hs' hst hp (hdq.trans_lt hn)
   intro W hW hW'
   exact agt (Nat.cast_le.mp (hW'.trans hlow))
    (fun z hz=>by rw[←aeval_eq_eval];exact agl.agI z hz W hW)
 obtain⟨W,hnq,hW,hz⟩:=haux Q hQ hq hd hs'
 apply Tangent.test agl.prime agl.dim_eq hq hnq hst (agt hW hz) hp
 have hc:(W.totalDegree:ℚ)≤affineDegree I:=
  (Nat.cast_le.mpr hW).trans (le_of_not_ge hlow)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by positivity))
  (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (hdq.trans_lt hn)) (affineDegree_pos agl.prime.ne_top))
theorem dP2[CharP E p][Infinite E]
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)(hreg:∀z∈T,M.Regular d (j z))
  (hH:H∈I)(hsep:pderiv 3 H∉I)(hdeg:H.totalDegree≤b)
  (hbc:b≤c)(hn:b<n)(hp:n<p)
  (ha:c+n*S≤ m*s)(hb:3*c+n*V≤ m*v)
  (hU:U∈I)(hprime:Prime U)(hU':U.totalDegree≤c)
  (hW:W∉Ideal.span {U})(hW':W.totalDegree≤c)(hew:∀z∈T,eval (j z) W=0):
  Tangent (M.differential d) I:=by
 apply uLm agl hs h₁ h₂ hreg hH hsep hdeg hbc hn hp ha hb
 intro Q _ hq _ _
 by_cases hd:Q∣U
 · have hd':U∣Q:=(hq.irreducible.associated_of_dvd hprime.irreducible hd).symm.dvd
   exact⟨W,fun h=>hW (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp h))),hW',hew⟩
 exact⟨U,fun h=>hd (Ideal.mem_span_singleton.mp h),hU',
  fun z hz=>by rw[←aeval_eq_eval];exact agl.agI z hz U hU⟩
/-- Example suited to a scalar motion up to (604,259), without requiring
the final derivative charges to be that large. -/
theorem uLn[CharP E 2130706433][Infinite E]
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (hm:20000≤ m)(hs₀:188≤ s)(hv₀:62≤v)
  (h₁:M.Small B.S 604)(h₂:M.Small B.T 259)(hreg:∀z∈T,M.Regular d (j z))
  (hH:H∈I)(hsep:pderiv 3 H∉I)(hdeg:H.totalDegree≤3999)
  (hU:U∈I)(hprime:Prime U)(hU':U.totalDegree≤65000)
  (hW:W∉Ideal.span {U})(hW':W.totalDegree≤65000)
  (hew:∀z∈T,eval (j z) W=0):
  Tangent (M.differential d) I:=by
 exact dP2 (p:=2130706433) (n:=4000) agl hs h₁ h₂ hreg hH hsep hdeg
  (by decide) (by decide) (by decide) ((by decide:65000+4000*604≤20000*188).trans
    (Nat.mul_le_mul hm hs₀)) ((by decide:3*65000+4000*259≤20000*62).trans
    (Nat.mul_le_mul hm hv₀)) hU hprime hU' hW hW' hew
end aaa.bn8
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {f:Family} {b:f.bom} {κ₀:K →+* k} {ι:K →+* E}
  {d:Derivation ℤ E E} {T:Finset K} {j₀:K→ Coord→E} {G:Ideal (Poly E)}
  {B₀:Box Coord} {r:bon} {δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E} {A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
open bn6 boo.boP
variable {H:Poly E} {m N:ℕ} {c:ℚ}
/-- The tangency test for the original separating equation only needs
a finite run. The derivative speeds need not fit the subsequent graph. -/
theorem afQ.dP1
  (h:afQ B₀ G T j₀ s v₀ l c m) (he:af0 B₀ l s v₀)
  (hs:188≤ s) (hv:76≤v₀) (hm:5000≤ m)
  (hR:R∈G) (hsep:pderiv 3 R∉G) (hr:Law R 3 b₀ w₁)
  (hb:b₀≤335) (hw:w₁≤145) (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:U∈G) (hp:Prime U) (hd:U.totalDegree≤540)
  (hV:V∉Ideal.span {U}) (hn:V.totalDegree≤540) (hVg:V∈G):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F),
   G=RingHom.ker φ∧boa φ (agF d R) d δ:=by
 have h₁:(agF d R).Small B₀.S 668:=by
  rw[he.first];exact hr.first Dp (by omega)
 have h₂:(agF d R).Small B₀.T 285:=by
  rw[he.second];exact hr.second (by omega)
 have ht:=bn8.dP2 (p:=2130706433) (n:=400) h he h₁ h₂ hreg hR hsep
  (hr.agv.trans hb) (by decide:335≤540) Dp Dp
  ((by decide:540+400*668≤5000*188).trans (Nat.mul_le_mul hm hs))
  ((by decide:3*540+400*285≤5000*76).trans (Nat.mul_le_mul hm hv))
  hU hp hd hV hn (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz V hVg)
 obtain⟨F,inst,φ,rfl,hφ⟩:=agh G h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hφ ht hD (by rw[aaa.agH,map_mul])
 refine⟨F,inst,φ,δ,rfl,h.dim_eq,⟨R,hR,hsep⟩,hδ,?_⟩
 intro i hi
 simp only[agF,Implicit.agt,Implicit.W,if_neg (ne_of_lt hi),sub_zero,mul_assoc]
/-- A surface exceeding the stated price still exceeds the inner price
after removing the exceptional zeroes. All equations remain available in
the same prime ideal. -/
theorem afR.dPM {cost cost':ℚ}
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀) (hs:188≤ s) (hv:76≤v₀)
  (hp:G.IsPrime) (hdim:dim G=2) (hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hH:H∈G) (hHp:Prime H) (hLaw:Law H 3 b₀ w₀) (hi:3∈H.vars)
  (hb:b₀≤335) (hw:w₀≤145) (hBox:ayJ k N H) (hN:N≤1100000000)
  (hV:V∉Ideal.span {H}) (hVd:V.totalDegree≤540) (hVw:abo Fin.val 235 V)
  (hVk:aeU k V) (hVz:∀z∈T,eval (j₀ z) V=0)
  (hd:afS k d) (hcur:aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 c)
  (hc:0≤c) (hm:5000≤ m)
  (hprice:c*((m:ℚ)/l)+c*(2/l)≤cost) (ad3:cost'+c*(2/l)≤cost)
  (hex:¬ Cap (load G T j₀ (fun _=>1)) 2 (cost*coeff (B₀.aeX E) G 2)):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F) (R:Poly E) (a:ℕ),
   G=RingHom.ker φ∧boa φ (agF d R) d δ ∧
   Law R 3 b₀ a∧a-3≤w₀-3∧R∈G∧pderiv 3 R∉G∧aeU k R ∧
   (∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
    abo Fin.val 235 V∧aeU k V) ∧
   ∃S⊆T,afQ B₀ G S j₀ s v₀ l c m ∧
    (∀z∈S,(agF d R).Regular d (j₀ z)) ∧
    (∀z∈S,eval (j₀ z) (pderiv 3 R)≠0) ∧
    ¬ Cap (load G S j₀ (fun _=>1)) 2 (cost'*coeff (B₀.aeX E) G 2):=by
 have hcoef:=amq hdim.le (B:=B₀.aeX E)
 have hh:afQ B₀ G T j₀ s v₀ l c m:=by
  refine⟨hp,hdim,hz,he.pos,he.horizontal,he.vertical,hc,hcur,fun hx=>hex ?_⟩
  exact af5 hx (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
   ((le_add_of_nonneg_right (show 0≤c*(2/l) by positivity)).trans hprice) hcoef)
 have hVg:V∈G:=hh.contains (he.avy V) (t:=1) Dp
  (by omega) (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 obtain⟨R,a,hr,ha,hder,hR,hsep⟩:=
  hh.full he hjet.aeW (by omega) hLaw hi (by omega:b₀<2130706433) hH
 have htar:af2 B₀ s v₀ (pderiv 3 R) 2:=by
  constructor
  · rw[he.first];exact((abo.acJ hr.agv).pd 3).mono (by omega)
  rw[he.second];exact(hr.index.pd 3).mono (by omega)
 let S:=T.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hs':S⊆T:=filter_subset _ _
 have hns (z) (hz':z∈S):eval (j₀ z) (pderiv 3 R)≠0:=(mem_filter.mp hz').2
 have cut (q:ℚ) (hq:q+c*(2/l)≤cost):
   ¬ Cap (load G S j₀ (fun _=>1)) 2 (q*coeff (B₀.aeX E) G 2):=by
  intro hq'
  apply hex
  have hx:=hcur.discard (d:=2) hc Dp le_rfl hp hdim hsep
   (htar.allowed he.pos he.horizontal he.vertical) hq'
  exact af5 hx (fun _=>le_rfl)
   (mul_le_mul_of_nonneg_right (by simpa using hq) hcoef)
 have hh':afQ B₀ G S j₀ s v₀ l c m:=
  ⟨hp,hdim,fun z hz'=>hz z (hs' hz'),he.pos,he.horizontal,he.vertical,hc,
   hcur.sub hs',cut _ hprice⟩
 have reg (z) (hz':z∈S):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z (hs' hz')).agj
   (by rw[←aeval_eq_eval];exact hz z (hs' hz') _ hR) (hns z hz')
 have ht:=hLaw.agv.trans hb
 obtain⟨F,inst,φ,δ,hφ,hsite⟩:=hh'.dP1 he hs hv hm hR hsep hr hb (by omega) reg
  hH hHp (ht.trans Dp) hV hVd hVg
 exact⟨F,inst,φ,δ,R,a,hφ,hsite,hr,ha,hR,hsep,
  bpl (hder.azd hd hBox) hN (hr.agv.trans hb),
  fun _ hu=>dPL hu hHp hH (ht.trans Dp)
   (hLaw.index.mono (by omega)) (bpl hBox hN ht) hV hVg hVd hVw hVk,
  S,hs',hh',reg,hns,cut _ ad3⟩
end aaa
end
end
section
noncomputable section
namespace aaa.rIx.Jet
open Finset aaa.bn8
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
  {N n q r L p:ℕ}{x a W G C:K}{A B U V D H R P:Γ}
  {δ:Derivation ℤ K K}{v:Valuation K Γ}{J:Jet K Γ N}{valY20 f:ℕ→K}
/-- A zero-order equation GW=C has a direct induction once the
polynomial relation gives the initial bound. -/
theorem Cost.vvl(h:J.Cost valY20 U V D x A)(hn:n≤N)(u:J.Chart valY20 U V D n):
  J.Variation x A D n:=by
 have e:J.shrink 1 zero_lt_one=J:=by simp[shrink]
 have hh:=h 1 zero_lt_one le_rfl n hn
 rw[e] at hh
 exact hh u
theorem vvm(e:J.Frame U V D B)(c:J.Chain valY20 W)
  (base:∀j<4,J.v (valY20 j)≤U*V^j)(hG:0<J.v G)
  (hg:J.Cost valY20 U V D G H)(hc:J.Cost valY20 U V D C (H*(U*V^4)))
  (hD:H*D=J.v G)(he:G*W=C)(hW:J.v W≤B):
  J.Small W B N:=by
 intro k hk
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases h:k=0
  · simpa only[h,size,J.at_zero,pow_zero,mul_one] using hW
  have h₀:∀i<k,J.size W i≤B:=fun i hi=>ih i hi (by omega)
  have scope:=c.aeX e base hk h₀
  have cg:=hg.vvl hk scope
  have cc:=hc.vvl hk scope
  apply le_of_mul_le_mul_left _ hG
  apply khH hk
  · rw[he]
    apply(cc.inc _ le_rfl (by omega)).trans
    rw[mul_right_comm H,hD]
    exact mul_le_mul' le_rfl e.aaS
  intro i hi hi'
  have hgi:=cg.inc i hi hi'
  rw[hD] at hgi
  exact mul_le_mul' hgi (h₀ _ (by omega))
/-- No higher linear equation is needed in the h=0 case. -/
structure vvi(δ:Derivation ℤ K K) (v:Valuation K Γ) (valY20:ℕ→K)
  (U V H A:Γ)(G C a:K)(f:ℕ→K)(N q r:ℕ):Prop where
 u:1≤U
 v₁:1≤V
 initial:∀i<4,v (valY20 i)≤U*V^i
 a6O:∀i<4,δ (valY20 i)=valY20 (i+1)
 roots:0<r
 degree:r≤q
 aGe:G≠0
 ahF:a≠0
 ode:G*(valY20 4)=C
 gap:a*(valY20 4)^q= ∑i∈range (q-r+1),f i*(valY20 4)^i
 g:gd8 δ v valY20 U V N G H
 c:gd8 δ v valY20 U V N C (H*(U*V^4))
 first:gd8 δ v valY20 U V N a A
 adu:∀i≤q-r,gd8 δ v valY20 U V N (f i) (A*(U*V^4)^(q-i))
theorem vvi.raise{k:ℕ}(s:vvi δ v valY20 U V H A G C a f N q r)
  {w:Valuation K Γ}(hw:∀x,w x=v x^k):
  vvi δ w valY20 (U^k) (V^k) (H^k) (A^k) G C a f N q r:=by
 refine⟨one_le_pow₀ s.u,one_le_pow₀ s.v₁,?_,s.a6O,s.roots,s.degree,
  s.aGe,s.ahF,s.ode,s.gap,s.g.raise hw,?_,s.first.raise hw,?_⟩
 · intro i hi
   rw[hw,pow_right_comm V,←mul_pow]
   exact pow_le_pow_left₀ zero_le (s.initial _ hi) k
 · simpa only[mul_pow,pow_right_comm V _ k] using s.c.raise hw
 intro i hi
 have e:=(s.adu i hi).raise hw
 rw[mul_pow,pow_right_comm (U*V^4),mul_pow U,pow_right_comm V] at e
 exact e
theorem vvi.hEN[CharP K p](s:vvi δ v valY20 U V H A G C a f N q r)
  (hchar:N<p)(hp:1≤P)(ha:v a*P^r=A)(hr:0<R)
  (he:R*(H*V*P)=v G):gaW δ v valY20 U V H A G a N L r:=by
 have hν (i) (hi:i<N):=rIT (p:=p) v (show 0< i+1 by omega) (by omega)
 have hn (i) (hi:i<N):((i+1:ℕ):K)≠0:=by
  intro z
  have hh:=hν i hi
  rw[z,map_zero] at hh
  exact zero_ne_one hh
 have hU:=zero_lt_one.trans_le s.u
 have hV:=zero_lt_one.trans_le s.v₁
 have hP:=zero_lt_one.trans_le hp
 have hg:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.aGe).symm
 have hz:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.ahF).symm
 have hb:=s.g.first s.initial
 have eq:H*(R*(V*P))=v G:=by
  rw[←he];ac_rfl
 have hD:R*(V*P)≤1:=by
  apply le_of_mul_le_mul_left _ (hg.trans_le hb)
  rw[eq,mul_one];exact hb
 have hR:R≤R*(V*P):=by
  simpa using mul_le_mul' (le_refl R) (one_le_mul_of_one_le_of_one_le s.v₁ hp)
 have hframe:(taylor δ v R hr hn).Frame U V (R*(V*P)) (U*V^4*P):=by
  refine⟨s.u,s.v₁,hD,?_,?_,?_⟩
  · exact mul_le_mul' (le_refl R) (by simpa using mul_le_mul' (le_refl V) hp)
  · change R*_≤_
    rw[show V^4=V^3*V by rw[pow_succ]];exact le_of_eq (by ac_rfl)
  simpa using mul_le_mul' (le_refl (U*V^4)) hp
 have hgap:(taylor δ v R hr hn).Gap (valY20 4) a f (U*V^4*P) A P
   (fun i=>A*(U*V^4)^(q-i)) q r:=by
  refine⟨mul_pos (mul_pos hU (pow_pos hV 4)) hP,hp,s.gap,hz,ha.ge,?_⟩
  intro i hi
  have hA:=hz.trans_le (s.first.first s.initial)
  exact⟨mul_pos hA (pow_pos (mul_pos hU (pow_pos hV 4)) _),rIN hp ha hi s.degree⟩
 have hzero:v (valY20 4)≤U*V^4*P:=
  hgap.rI0 s.roots s.degree (fun i hi=>(s.adu i hi).first s.initial)
 have hw:=vvm hframe (rIO δ v hr hn hν valY20 s.a6O) s.initial hg
  (s.g.cost hr hn hν hR hD) (s.c.cost hr hn hν hR hD) eq s.ode hzero
 intro i hi
 have ht:=hw i hi
 rw[rIU δ v hr hn hν _ hi] at ht
 rw[map_mul,map_pow]
 apply clear he ha
 exact(pow_le_pow_left₀ zero_le ht L).trans (le_mul_of_one_le_right' (one_le_pow₀ hp))
theorem vvi.rIK[CharP K p](s:vvi δ v valY20 U V H A G C a f N q r)
  (hchar:N<p)(hp:1≤P)(ha:v a*P^r=A):
  gaW δ v valY20 U V H A G a N L r:=by
 have hG:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.aGe).symm
 have hh:=hG.trans_le (s.g.first s.initial)
 have hq':=mul_pos (mul_pos hh (zero_lt_one.trans_le s.v₁)) (zero_lt_one.trans_le hp)
 exact s.hEN hchar hp ha (div_pos hG hq') (div_mul_cancel₀ _ hq'.ne')
theorem vvi.aKV[CharP K p](s:vvi δ v valY20 U V H A G C a f N q r)
  (hchar:N<p):gaW δ v valY20 U V H A G a N L r:=by
 have hw (x):bGJ v r s.roots x=v x^r:=rfl
 have ha:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.ahF).symm
 apply gaW.down s.roots hw
 apply(s.raise hw).rIK hchar (P:=A/v a)
 · rw[le_div_iff₀ ha,one_mul]
   exact s.first.first s.initial
 rw[hw,←mul_pow,mul_div_cancel₀ _ ha.ne']
theorem vvi.f49[CharP K p]{c j b e:ℕ}
  (s:vvi δ v valY20 U V (U^c*V^j) (U^b*V^e) G C a f N q r)
  (hchar:N<p)(L:ℕ):
  ∀i≤N,v (G^i*δ^[i] (valY20 4))^(r*L)*v a^(L+(L+1)*i) ≤
   U^(r*L*(1+c*i)+b*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+e*(L+(L+1)*i)):=by
 intro i hi
 rw[map_mul,map_pow]
 apply aDf
 rw[←map_pow,←map_mul]
 exact s.aKV hchar i hi
end aaa.rIx.Jet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
variable{M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {P G C₀ A:Poly E}{Q F₀:ℕ→ Poly E}{n w c h N:ℕ}
variable{I:Ideal (Poly E)}{T:Finset abk.Protocol.K}{j₀:abk.Protocol.K→J→E}
  {ι₀:abk.Protocol.K →+* E}{l s v m:ℕ}
  {fam:Family}{basis:fam.bom}{rate:bon}{u:E}
open aaa.rIx.Jet
variable{f:ℕ→ Poly E}
theorem Equation.vvk{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
  {ν:Valuation F Γ}{U V:Γ}(ode:Equation φ δ G C₀ F₀ c j 0)
  (path:dPq φ d δ M)(hy:Coordinates φ δ)
  (hr:0<r)(hq:r≤q)(ha:φ A≠0)(ad3:bov A a b)
  (gap:φ A*(boL φ δ 4)^q =
   ∑i∈range (q-r+1),φ (f i)*(boL φ δ 4)^i)
  (adu:∀i≤q-r,bov (f i) (a+(q-i)) (b+4*(q-i)))
  (hc:∀k,ν (φ (MvPolynomial.C k))≤1)(hu:1≤U)(hv:1≤V)
  (hY:∀i:J,ν (φ (MvPolynomial.X i))≤U*V^i.val):
  vvi δ ν (boL φ δ) U V (U^c*V^j) (U^a*V^b)
   (φ G) (φ C₀) (φ A) (φ ∘ f) N q r:=by
 refine⟨hu,hv,?_,fun i _=>boL.step _ _ i,hr,hq,ode.aGe,ha,?_,gap,
  ode.g.kEH path hy hc hu hv,?_,ad3.kEH path hy hc hu hv,?_⟩
 · intro i hi
   have h₀:=hY ⟨i,hi⟩
   rwa[←hy] at h₀
 · simpa using ode.ode
 · rw[mul_mul_mul_comm,←pow_succ,←pow_add]
   exact ode.source.kEH path hy hc hu hv
 intro i hi
 rw[mul_pow,mul_mul_mul_comm,←pow_add,←pow_mul,←pow_add]
 exact(adu i hi).kEH path hy hc hu hv
theorem Equation.vfW[CharP F p]{L:ℕ}(ode:Equation φ δ G C₀ F₀ c j 0)
  (path:dPq φ d δ M)(hy:Coordinates φ δ)
  (hr:0<r)(hq:r≤q)(ha:φ A≠0)(ad3:bov A a b)
  (gap:φ A*(boL φ δ 4)^q =
   ∑i∈range (q-r+1),φ (f i)*(boL φ δ 4)^i)
  (adu:∀i≤q-r,bov (f i) (a+(q-i)) (b+4*(q-i)))
  (hchar:N<p)(hL:0<L):
  aKn φ δ (G^r*A) r (r*c+a) (r*(j+1)+b) (min N (3*L)+4):=by
 intro Γ _ ν U V hc hu hv hY
 have law:=ode.vvk (N:=N) path hy hr hq ha ad3 gap adu hc hu hv hY
 have hg:=law.g.first law.initial
 have hA:=law.first.first law.initial
 rw[map_mul,map_pow]
 constructor
 · simpa only[Balance.unit,Balance.hor,Balance.ver,Nat.zero_add,pow_one,Nat.mul_one,
    map_mul,map_pow] using Balance.fixed hv hg hA r 0
 exact f47.raw (W:=boL φ δ 4) rfl hL hg hA law.initial (law.f49 hchar L)
/-- Same price as Equation.funded, now for G W = C. The direct argument
requires no estimate on the degree q, just r ≤ char E. -/
theorem Equation.vvj[CharP E 2130706433]
  (ode:Equation φ δ G C₀ F₀ c j 0)(hy:Coordinates φ δ)
  (hr:0<r)(hr':r≤2130706433)
  (hdegree:Bidegree R n w)(hR:R.map φ≠0)
  (hroot:(Polynomial.X-Polynomial.C (boL φ δ 4))^r∣R.map φ)
  (hq:(R.map φ).natDegree=q)
  (path:dPq φ d δ M)(hk:RingHom.ker φ=I)
  (hs:af0 B l s v)(hh:r*c+(n-q)≤r*s)(hv:r*(j+1)+(w-4*q)≤r*v)
  (valid:rate.Valid m)(max₀:rate.agK≤75541)
  (hg:∀z∈T,eval (j₀ z) G≠0)(ha:∀z∈T,eval (j₀ z) (R.coeff q)≠0):
  a5k B φ δ I T j₀ (2*rate.x) (rate.x*rate.x-m*m) (2*rate.x-1)
   (rate.x-18880) (540*(rate.x-18880)) (76081/(l:ℚ)) (5754000000/(l:ℚ)^2):=by
 letI:CharP F 2130706433:=dOQ (by decide) φ
 subst q
 obtain⟨het,_,_,hA,ad3,f,gap,adu⟩:=hdegree.gap hr hr' hR hroot
 obtain⟨h₃,h₄⟩:=rJb hs hr hh hv valid max₀
 have ajs:=ode.vfW (N:=2000000000) (L:=3400000) path hy hr het hA ad3
  gap adu (p:=2130706433) (by decide) (by decide)
 refine a5k.f5c ajs hr (f5e valid.aay.2.2.1) ?_ ?_ (by positivity) h₃ h₄
 · rw[←hk,RingHom.mem_ker,map_mul,map_pow]
   exact mul_ne_zero (pow_ne_zero _ ode.aGe) hA
 intro z hz
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ (hg z hz)) (ha z hz)
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
variable{M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {P G C₀ A:Poly E}{Q F₀:ℕ→ Poly E}{n w c h N:ℕ}
variable{I:Ideal (Poly E)}{T:Finset abk.Protocol.K}{j₀:abk.Protocol.K→J→E}
  {ι₀:abk.Protocol.K →+* E}{l s v m:ℕ}
  {fam:Family}{basis:fam.bom}{rate:bon}{u:E}
variable{Λ L N κ μ τ α β ν ρ η γ t e d₀ p₀ n₀:ℕ}{Z₁:Poly E}
/-- A single estimate for the actual leading order, including h=0. -/
theorem Equation.nGr[CharP E p]
  (ode:Equation φ δ G C₀ F₀ c j h)(hy:Coordinates φ δ)
  (path:dPq φ d δ M)(hdegree:Bidegree R n w)
  (hR:R.map φ≠0)(hq:(R.map φ).natDegree=q)
  (hroot:(Polynomial.X-Polynomial.C (boL φ δ 4))^r∣R.map φ)
  (hr:0<r)(hr':r≤p)(hh:h≤N)
  (hchar:N<p)(hL:0<L)(amB:h*L*r+(h-1)*q≤N):
  aKn φ δ (G^r*R.coeff q) r (r*c+(n-q)) (r*(j+1)+(w-4*q)) (min N (3*L)+4):=by
 letI:CharP F p:=dOQ (by omega) φ
 subst q
 by_cases hzero:h=0
 · subst h
   obtain⟨het,_,_,hA,ad3,f,gap,adu⟩:=hdegree.gap hr hr' hR hroot
   exact ode.vfW path hy hr het hA ad3 gap adu hchar hL
 obtain⟨f,hf⟩:=ode.pair hy (by omega) hh hdegree hr hr' hR hroot
 exact hf.f5b path hchar hL amB
theorem nGs(hh:h≤9)(hr:h*r≤585)(hq:q≤1000000):
  h*3400000*r+(h-1)*q≤2000000000:=by
 have hb:(h-1)*q≤8*1000000:=Nat.mul_le_mul (by omega) hq
 rw[Nat.mul_right_comm h 3400000]
 omega
theorem nGq(hs:af0 B l s v)(hm:0<r)
  (ha:a≤r*s)(hb:b≤r*v)
  (ht:p₀+e<κ*t)(ht':p₀+(e+(η-1))<μ*t)
  (hμ:0<μ)(hw:κ*μ≤ν):
  Pay B r a b p₀ e t ((μ:ℚ)/l) ((ν:ℚ)/l^2) ∧
  Pay B r a b p₀ (e+(η-1)) t 1 ((μ:ℚ)/l):=by
 have⟨hl,hr⟩:=rJa hs hm ha hb ht
 have⟨hl',hr'⟩:=rJa hs hm ha hb ht'
 exact⟨⟨rJc hs.pos hμ hw hl,rJc hs.pos hμ hw hr⟩,
  ⟨rI9 hs.pos hl',rI9 hs.pos hr'⟩⟩
theorem pf3(hl:0<l)(ad3:ν+γ*τ≤Λ):
  (ν:ℚ)/l^2+γ/(l:ℚ)*(τ/l)≤Λ/(l:ℚ)^2:=by
 rw[div_mul_div_comm,←sq,←add_div]
 exact div_le_div_of_nonneg_right (by exact_mod_cast ad3) (by positivity)
/-- Pay to discard all samples where an exceptional divisor vanishes.
Only one copy of each multiplier is charged. -/
theorem discard(hs:af0 B l s v)(agl:afQ B I T j₀ s v l (γ/(l:ℚ)) m)
  (hne:Z₁∉I)(hq:af2 B s v Z₁ τ)(ad3:ν+γ*τ≤Λ)
  (hex:¬ Cap (load I T j₀ (fun _=>1)) 2 ((Λ:ℚ)/l^2*coeff (B.aeX E) I 2)):
  ¬ Cap (load I (T.filter (fun z=>eval (j₀ z) Z₁≠0)) j₀ (fun _=>1)) 2
    ((ν:ℚ)/l^2*coeff (B.aeX E) I 2):=by
 intro hcap
 have h:=agl.avr.discard (d:=2) agl.pos (by decide) le_rfl agl.prime agl.dim_eq
  hne (hq.allowed hs.pos hs.horizontal hs.vertical) hcap
 exact hex (af5 h (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (pf3 hs.pos ad3) (amq agl.dim_eq.le)))
theorem vfT(hs:af0 B l s v)(hl:af2 B s v Z₁ ρ)
  (hg:bov G c j)(ha:bov A a b)(hh:c+a≤τ*s)(hv:j+b≤τ*v):
  af2 B s v (Z₁*(G*A)) (ρ+τ):=by
 constructor
 · have h:=hl.first
   rw[hs.first] at h ⊢
   rw[Nat.add_mul]
   exact h.mul ((hg.1.mul ha.1).mono hh)
 have h:=hl.second
 rw[hs.second] at h ⊢
 rw[Nat.add_mul]
 exact h.mul ((hg.2.mul ha.2).mono hv)
theorem vfU(hr:0<r)(hh:r*c+a≤r*s)(hv:r*(j+1)+b≤r*v):
  c+a≤r*s∧j+b≤r*v:=by
 have:c≤r*c:=Nat.le_mul_of_pos_left _ hr
 have:j+1≤r*(j+1):=Nat.le_mul_of_pos_left _ hr
 omega
/-- For the natural surface coefficient Λ, split off the exceptional
polynomial Z₁, the leading coefficient G, and the actual top coefficient.
The mixed price ν then applies on the remaining samples. Neither G nor
the top coefficient is assumed to be a unit at all original samples. -/
theorem Equation.trim[CharP E 2130706433]
  (ode:Equation φ δ G C₀ F₀ c j h)(hy:Coordinates φ δ)
  (path:dPq φ d δ M)(hk:RingHom.ker φ=I)
  (hdegree:Bidegree R n w)(hR:R.map φ≠0)(hq:(R.map φ).natDegree=q)
  (hroot:(Polynomial.X-Polynomial.C (boL φ δ 4))^r∣R.map φ)
  (hr:0<r)(hr':r≤2130706433)(hh:h≤9)(hhr:h*r≤585)
  (hq':q≤1000000)(hmax:n₀+(η-1)≤10200004)
  (hs:af0 B l s v)(agl:afQ B I T j₀ s v l (γ/(l:ℚ)) m)
  (hor:r*c+(n-q)≤r*s)(ver:r*(j+1)+(w-4*q)≤r*v)
  (ht:p₀+e<κ*t)(ht':p₀+(e+(η-1))<μ*t)
  (hμ:0<μ)(hw:κ*μ≤ν)
  (hl:Z₁∉I)(hl':af2 B s v Z₁ ρ)
  (ha:c+(n-q)≤τ*s)(hb:j+(w-4*q)≤τ*v)
  (ad3:ν+γ*(ρ+τ)≤Λ)
  (hex:¬ Cap (load I T j₀ (fun _=>1)) 2 ((Λ:ℚ)/l^2*coeff (B.aeX E) I 2)):
  ∃S⊆T,
   (∀z∈S,eval (j₀ z) Z₁≠0∧eval (j₀ z) G≠0∧eval (j₀ z) (R.coeff q)≠0) ∧
   a5k B φ δ I S j₀ p₀ e n₀ t η ((μ:ℚ)/l) ((ν:ℚ)/l^2) ∧
   ¬ Cap (load I S j₀ (fun _=>1)) 2 ((ν:ℚ)/l^2*coeff (B.aeX E) I 2):=by
 have ajs:=ode.nGr hy path hdegree hR hq hroot hr hr'
  (N:=2000000000) (L:=3400000) (by omega) (by decide) (by decide) (nGs hh hhr hq')
 have htop:φ (R.coeff q)≠0:=by rw[←hq];exact npq hR
 have hpay:=nGq hs hr hor ver ht ht' hμ hw
 have htariff:=vfT hs hl' ode.g (hdegree.dOO htop).2.2 ha hb
 have hg:G*R.coeff q∉I:=by
  rw[←hk,RingHom.mem_ker,map_mul]
  exact mul_ne_zero ode.aGe htop
 have hx:=discard hs agl (agl.prime.mul_notMem hl hg) htariff ad3 hex
 let S:=T.filter (fun z=>eval (j₀ z) (Z₁*(G*R.coeff q))≠0)
 have hS (z) (hz:z∈S):
   eval (j₀ z) Z₁≠0∧eval (j₀ z) G≠0∧eval (j₀ z) (R.coeff q)≠0:=by
  have he:=(mem_filter.mp hz).2
  simpa only[map_mul,mul_ne_zero_iff] using he
 refine⟨S,filter_subset _ _,hS,
  a5k.f5c ajs hr (by omega) ?_ ?_ (by positivity) hpay.1 hpay.2,hx⟩
 · rw[←hk,RingHom.mem_ker,map_mul,map_pow]
   exact mul_ne_zero (pow_ne_zero _ ode.aGe) htop
 intro z hz
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ (hS z hz).2.1) (hS z hz).2.2
theorem rUD{c r:ℕ}(hc:c≤118040)(hr:r≤62):
  75541*76081+c*(161+r)≤5774000000:=by
 exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul hc
  (Nat.add_le_add_left hr 161)) _) (by decide)
theorem vfV{c r:ℕ}(hc:c≤118040)(hr:r≤49):
  75541*76081+c*(0+r)≤5754000000:=by
 exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul hc
  (Nat.add_le_add_left hr 0)) _) (by decide)
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
local notation "primeK" => (2130706433:ℕ)
variable{a b h i j u s v l e a' b':ℕ}{f:ℕ→ Poly E}
open abk.Protocol
variable{I:Ideal (Poly E)}{T₀:Finset K}{j₀:K→J→E}{B:Box J}
  {fam:Family}{basis:fam.bom}{rate:bon}{ι₀:K →+* E}{z₀:E}
/-- A multiplier which is a unit on all the samples remaining in this chart. -/
def atH(φ:Poly E →+* F)(δ:Derivation ℤ F F)(T₀:Finset K)
  (j₀:K→J→E)(s v:ℕ):Prop:=
 ∃(A:Poly E) (m a b:ℕ),φ A≠0∧(∀z∈T₀,eval (j₀ z) A≠0) ∧
  0< m∧a≤ m*s∧b≤ m*v∧aKn φ δ A m a b 10200004
theorem atH.sub{T₁:Finset K}(pay:atH φ δ T₀ j₀ s v)(sub:T₁⊆T₀):
  atH φ δ T₁ j₀ s v:=by
 obtain⟨A,m,a,b,h₀,h₁,adu⟩:=pay
 exact⟨A,m,a,b,h₀,fun z hz=>h₁ _ (sub hz),adu⟩
theorem unit[CharP E primeK](hs:af0 B l 272 117)(T₀:Finset K)(j₀:K→J→E)
  (hy:Coordinates φ δ)(path:dPq φ d δ M)
  (ode:Equation φ δ G H f 212 90 h)(ht:h<6)
  {P₀:Polynomial (Poly E)}(hd:Bidegree P₀ 184 94)
  (hl:4≤P₀.natDegree)(hu:P₀.natDegree≤23)(ha:φ (P₀.coeff P₀.natDegree)≠0)
  (hp:P₀.map φ≠0)(hj:(P₀.map φ).natDegree=P₀.natDegree)
  (hr:(Polynomial.X-Polynomial.C (boL φ δ 4))^3∣P₀.map φ):
  ∃D,φ D≠0∧af2 B 272 117 D 2 ∧
   atH φ δ (T₀.filter (fun z=>eval (j₀ z) D≠0)) j₀ 272 117:=by
 have hf:=ode.nGr (L:=3400000) (N:=2000000000) hy path hd hp hj hr
  (by decide) (by decide) (by omega) (by decide) (by decide)
  (nGs (by omega) (by omega) (by omega))
 have hx:=(hd.dOO ha).2.2
 refine⟨G*P₀.coeff P₀.natDegree,?_,⟨?_,?_⟩,_,_,_,_,?_,?_,by decide,by omega,by omega,hf⟩
 · rw[map_mul];exact mul_ne_zero ode.aGe ha
 · rw[hs.first];exact(ode.g.1.mul hx.1).mono (by omega)
 · rw[hs.second];exact(ode.g.2.mul hx.2).mono (by omega)
 · rw[map_mul,map_pow];exact mul_ne_zero (pow_ne_zero _ ode.aGe) ha
 intro z hz
 have hd:=(mem_filter.mp hz).2
 rw[map_mul,mul_ne_zero_iff] at hd
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ hd.1) hd.2
def cost:ℕ:=75541*75941
theorem atH.force(pay:atH φ δ T₀ j₀ s v)
  (path:dPq φ d δ M)(hk:RingHom.ker φ=I)
  (hs:af0 B l s v)(valid:rate.Valid basis.d)(hm:rate.agK≤75541)
  (hn:2*rate.x≤n)(hp:I.IsPrime)(hd:dim I=2)
  (hreg:∀z∈T₀,M.Regular d (j₀ z))
  (hj:afR fam ι₀ z₀ d j₀ T₀ 3 n)
  (hne:M.bpv d basis ι₀ z₀ n rate.x∉I)
  (hex:¬ Cap (load I T₀ j₀ (fun _=>1)) 2 ((cost:ℚ)/(l:ℚ)^2*coeff (B.aeX E) I 2)):
  ∃D,I≤D∧Trace B D (agn D T₀ j₀) j₀ l s v 75600 ∧
   af1 (M.differential d) D (400*(rate.x-18880)) (M.bpv d basis ι₀ z₀ n rate.x):=by
 obtain⟨A,m,a,b,ha₀,hh,hp',ha,hb,hc⟩:=pay
 obtain⟨hd',hx,hx',_⟩:=valid.aay
 have ht:=charge valid hm
 have ht':2*rate.x+(rate.x*rate.x-basis.d*basis.d+(400*(rate.x-18880)-1)) <
   75941*(rate.x-18880):=by omega
 have hpay:=nGq (ν:=cost) (η:=400*(rate.x-18880)) hs hp' ha hb ht ht' (by decide) le_rfl
 have hn':2*rate.x-1+(400*(rate.x-18880)-1)≤10200004:=by omega
 have hne':A∉I:=by rw[←hk,RingHom.mem_ker];exact ha₀
 have aKV:=a5k.f5c hc hp' hn' hne' hh (by positivity) hpay.1 hpay.2
 exact path.cut hs hk hp hd basis (by omega) (by omega) hn hne hreg hj
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by decide)) (by positivity)) (by positivity) aKV hex
end aaa.bo9
end
end
section
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem nKO [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:avf B D T j s v) (hz:affineDegree P≤40000)
  (hs:76≤ s) (hv:62≤v) (hf:25200≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.agd
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.boX.pos),one_mul]
   exact_mod_cast hl
  exact agq h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[dP5 h.prime (h.agI _ hx) (h.agI _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=dQl h.prime h.dim_eq (h.agI _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    dQn h.prime (h.agI _ hx) (h.agI _ hy) hm hwg hg hg₀ hdg
   have hd:=h.avw hc hf' (k:=5500) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact dQi h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.bom} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:bon} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
theorem Trace.nG1 [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 25200)
  {i:Coord} (hjet:afR f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.agK≤75541)
  (hs:165≤ s) (hv:165≤v₀) (hs':s≤816) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤180900) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤335)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.bpv d b ι u n r.x∉G)
  (hstill:af1 (M.differential d) D (400*(r.x-18880)) (M.bpv d b ι u n r.x)):
  M.bpv d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.bpv d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 change b.d≤18880 at hb
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.bpv _ _ _ _ h' hn,h₂.bpv _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 change r.wt b.d<r.agK*(r.x-18880) at hc'
 generalize hδ:(18880:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:400*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75541*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.nKO hc hz (by omega) (by omega) (by decide) (by omega) hjet.values
 let budget:ℕ:=160000
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.nKQ hc hp hd hle ht hgd (le_of_not_ge hz) (by simpa[budget] using hmid)
    (by omega) (by omega) (by decide)
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤400*t*budget:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  unfold budget
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((400*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((400*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end aaa
end
section GraphGuardProof
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:bon} {basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+* F} {c:ℚ} {m:ℕ}
structure nKM (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.bom) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:bon) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((354120:ℚ)/l) 16000
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 285
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).bpv d basis ι u n r.x∈P
theorem nKM.agB (h:nKM P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (dP4 φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[aaa.agH,map_mul])
 have hl':=h.agl.scale
 have h₁:(2:ℚ)≤(354120:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.aay.2.2.2.1
  exact_mod_cast (show 2*l≤354120 by omega)
 have h₂:(1:ℚ)/2≤(16000:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have h₃:(l:ℚ)≤22000:=by exact_mod_cast ht
  linarith
 have hm:=h.agl.agu (show(1:ℚ)≤_ from le_trans (by norm_num:(1:ℚ)≤2*(1/2))
  (mul_le_mul h₁ h₂ (by norm_num) (by positivity))) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end aaa
end
end GraphGuardProof
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.bom} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:bon} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem nKP (c r l q v:ℕ) (L C₀:ℚ)
  (hc:110000≤c) (hr:16000≤r) (hl:0<l)
  (hs:l=3*q) (hv:0<v) (hp:0<L) (he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(110000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(16000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(110000:ℚ)*16000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem nKM.closed (h:nKM D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hh₀:=hr.aay.2.2.2.1
 have hc:110000≤354119:=by decide
 have ht:16000≤16000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*(285:ℚ)*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq (by decide) he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hv':(62:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only[hp,hv'])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 refine le_trans (nKP _ _ _ q v₀ L (coeff (B₀.aeX E) (RingHom.ker φ) 2) hc ht hl' hq (by omega) hp ?_) (by norm_num)
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem nKN [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (he:af0 B l s v) (hs:76≤ s) (hmax:s≤600) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:272≤ s) (hb':b≤335) (hw:w≤145) (hwv:117≤v)
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:abo Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,af2 B s v L 200 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((agF d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=dP7 hq hu hF
 have pd:=Projection.aoV hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':abo Fin.val w Q:=hl.index
 have h₁:=dQm hq'
 have h₂:=dQm hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤235 at h₂
 have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 200:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (abo.acJ hl.agv) (abo.acJ hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤78 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤78 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=ab6 hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=acP H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤200*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.apj _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact abo.acJ ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.aoV hj hjd hjr hjr') (ab6 hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end aaa.Shadow
end
end
section
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.nG4(h:Trace B₀ D T j₀ 120 272 117 75600):
  Trace B₀ D T j₀ 120 272 117 37500:=by
 refine⟨h.prime,h.dim_eq,h.boX,h.inj,h.agI,fun hc=>h.agd ?_⟩
 exact af5 hc (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (by norm_num) (amq h.dim_eq.le))
theorem Trace.nG2(h:Trace B₀ D T j₀ 120 272 117 75600):
  Trace B₀ D T j₀ 40 816 351 25200:=by
 have hs:=h.boX
 refine⟨h.prime,h.dim_eq,⟨hs.first,hs.second,by decide,by decide,by decide,
  ?_,?_⟩,h.inj,h.agI,fun hc=>h.agd ?_⟩
 · exact hs.horizontal
 · exact hs.vertical
 exact af5 hc (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (by norm_num) (amq h.dim_eq.le))
theorem Trace.nG3[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ 120 272 117)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤180900)
  (ht:Tangent ((agF d R).differential d) G)
  (h₁:(agF d R).Small B₀.S 816)(h₂:(agF d R).Small B₀.T 351)
  (hsp:(agF d R).Small B₀.T 285)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤335)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:aeU k R)(hUk:aeU k U∨U∣R)(hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((agF d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D)(h:Trace B₀ D (agn D T j₀) j₀ 120 272 117 75600)
  (hstill:af1 ((agF d R).differential d) D (400*(r.x-18880))
   ((agF d R).bpv d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.agd
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.agI y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.nG2.nG1 hj rfl hreg' h₁ h₂ hr (by omega) hmax
  (by decide) (by decide) (by decide) (by decide) hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.nG4.nG0 hj (hle hR) hrd hreg' hsp hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index (by decide) (by decide) he.second
  (by intro i;rw[he.first,mul_one];exact le_trans (by decide:120*117≤120*272) he.horizontal)
  he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=bpy hjp hjd hgen (hle hU') (hle hR) hrd hRk hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
structure Context(b:f.bom) (κ₀:K →+* k) (ι:K →+* E)
  (d:Derivation ℤ E E)(j:K→J→E)(T:Finset K)(n:ℕ)(r:bon):Prop where
 jets:afR f ι (ν Polynomial.X) d j T 3 n
 lift:ι=(afd E).comp κ₀
 nHi:afS k d
 char:∀i:ℕ,i+1<primeK→(i+1:E)≠0
 valid:r.Valid b.d
 length:2*r.x+1000000≤n
 top:n≤primeK
 max:r.agK≤75541
theorem Context.sub(c:Context b κ₀ ι d j T n r){S:Finset K}(he:S⊆T):
  Context b κ₀ ι d j S n r:=
 ⟨c.jets.sub he (le_refl 3),c.lift,c.nHi,c.char,c.valid,c.length,c.top,c.max⟩
def Aux(k:Type)[Field k][Algebra (Polynomial k) E](G:Ideal (Poly E)):Prop:=
 ∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
  abo Fin.val 235 V∧aeU k V
theorem Context.gjz(c:Context b κ₀ ι d j T n r)(he:af0 B 120 272 117)
  (hh:afQ B G T j 272 117 120 (354120/(120:ℚ)) 16000)
  (haux:Aux k G)(hLaw:Law R 3 335 145)(hR:R∈G)(hR':pderiv 3 R∉G)
  (hRk:aeU k R)(ht:Tangent ((agF d R).differential d) G)
  (hreg:∀z∈T,(agF d R).Regular d (j z))
  (hk:RingHom.ker φ=G)(path:dPq φ d δ (agF d R))
  {Z₀:Poly E}(hz:φ Z₀≠0)(hc:af2 B 272 117 Z₀ 2)
  (pay:atH φ δ (T.filter (fun z=>eval (j z) Z₀≠0)) j 272 117):
  Bound B G T j 120 5820000000:=by
 obtain⟨U,hU',hU,hdiv,hpd,hi,hu⟩:=hLaw.boW hh.prime hR hR'
 obtain⟨V,hmem,hV,hVd,hVw,hVk⟩:=haux U hU
 have hs₁:(agF d R).Small B.S 816:=by
  rw[he.first];exact hLaw.first Dp Dp
 have hs₂:(agF d R).Small B.T 351:=by
  rw[he.second];exact hLaw.second Dp
 have hs₃:(agF d R).Small B.T 285:=by
  rw[he.second];exact hLaw.second Dp
 have ha:120*117≤B.a:=le_trans (by decide:120*117≤120*272) he.horizontal
 have hcheck:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:nKM G T b ι (ν Polynomial.X) d j n r B 120 272 117 R:=
   ⟨hh,c.jets,hR,hR',hreg,hs₃,ht,h'⟩
  exact hstable.closed c.lift c.nHi c.char c.valid c.length c.top
   Dp Dp Dp he.second
   (by intro i;rw[he.first,mul_one];exact ha) he.vertical hRk
   (fun I hI hI' hgen _=>axv hU
    (bpy hI hI' hgen hU' hR hR' hRk (Or.inr hdiv)) hV (hgen _ hmem hVk))
 obtain⟨L,hL,ad3,hA,hsep⟩:=Shadow.nKN hh.prime hh.dim_eq hR hR' ht he
  Dp Dp Dp hU hi hu Dp Dp le_rfl le_rfl
  Dp hV hVd hVw hU' hmem
 have hgd:affineDegree G≤180900:=by
  refine(Trace.bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hu.agv hVd).trans (by decide:335*540≤180900)
 have hx:af2 B 272 117 (L*Z₀) 202:=
  ⟨ad3.first.mul hc.first,ad3.second.mul hc.second⟩
 have hn:L*Z₀∉G:=hh.prime.mul_notMem hL (by rw[←hk,RingHom.mem_ker];exact hz)
 by_contra hex
 have hfee:354120/(120:ℚ)=((354120:ℕ):ℚ)/120:=by norm_num
 rw[hfee] at hh
 have hgt := discard he hh hn hx («ν»:=cost) (Λ:=5820000000) Dp hex
 let S:=T.filter (fun z=>eval (j z) (L*Z₀)≠0)
 have hsub:S⊆T:=filter_subset _ _
 have hS (z) (h:z∈S):eval (j z) L≠0∧eval (j z) Z₀≠0:=by
  simpa only[map_mul,mul_ne_zero_iff] using (mem_filter.mp h).2
 have hp:=pay.sub (show S⊆_ from fun z h=>mem_filter.mpr ⟨hsub h,(hS z h).2⟩)
 have hj:=c.jets.sub hsub (le_refl 3)
 have hreg':=fun z h=>hreg z (hsub h)
 have hlen:=c.length
 obtain⟨D,hle,htr,hstill⟩:=hp.force path hk he c.valid c.max (by omega)
  hh.prime hh.dim_eq hreg' hj hcheck hgt
 exact Trace.nG3 hj he c.lift c.nHi c.char c.valid c.length c.top c.max
  hh.prime hh.dim_eq hgd ht hs₁ hs₂ hs₃ hreg' hU hU'
  (aoT (hu.agv.trans_lt (by decide:335<primeK)) hi) hu.agv
  hR hR' hV hmem hRk (Or.inr hdiv) hVk (L:=L) (fun z hz=>(hS z hz).1)
  hA hsep hcheck hle htr hstill
end aaa.bo9
end
end
section
/- Input to the graph argument. The driver and the separate short equation
   are independent. Uses the pole geometry of Harry0597's QuinticLocal18,
   adapted from espitau #1015, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]
structure boS(B:Box J) (I:Ideal (Poly E)) (T:Finset K)
  (j:K→J→E)(l s v:ℕ)(d:Derivation ℤ E E)(r:bon):Prop where
 boX:af0 B l s v
 prime:I.IsPrime
 size:dim I=2
 agI:∀z∈T,j z∈zeroLocus E I
 avr:aeR (B.aeX E) I T j (fun _=>1) 1 ((r.c+1:ℚ)/l)
 ready:∃R:boo.boj E,boo.Data R (s/2) ((v+1)/2) ∧
  (boo.bos d R).Small B.S s∧(boo.bos d R).Small B.T v ∧
  ∀(P:Poly E) (a w:ℕ),Law P 3 a w→pderiv 3 P∉I →
   a≤335→w≤145 →
   ∃L∉I,af2 B s v L 2∧ ∀z∈T,eval (j z) L≠0 →
    eval (j z) (pderiv 3 P)≠0∧(boo.bos d R).Regular d (j z)
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
From ClusterTrim19, with a short 335/145 equation and the larger charts. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:aeH E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem afQ.bps(h:afQ B P T j s v l a 18000)(hs:af0 B l s v)
  (hu:s≤600)(hM:M.Small B.S s)(hN:N.Small B.S 668)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.avy _) (t:=1) (by decide) ?_ ?_
  · have h₀:=acP (hN.denom.mul (hM.acz i))
    have h₁:=acP (hM.denom.mul (hN.acz i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[afF,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).acz,(hn z hz).acz,
   mul_left_comm,sub_self]
 intro A
 unfold aeH.differential
 rw[aeJ,aeJ,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.bpe[CharP E 2130706433]
  {δ₁ g:ℕ}(hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  (hbudget:boo.boP.aCO B₀ G T j₀ l s v₀ δ₁ d)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:350≤ s)(hv:165≤v₀)(hs':s≤600)
  (graph:bpn δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 18000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤335)(hw:w₀≤145)
  {A₀:boo.boj E}(hdata:boo.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(boo.bos d A₀).Small B₀.S s)(h₂:(boo.bos d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(boo.bos d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:abo Fin.val 235 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤335)(ha₁:w₁≤145)
  (hRk:aeU k R)(hUk:aeU k U∨U∣R)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.bpx g)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.anE;omega
 let M:=boo.bos d A₀
 have hM:Normal d M:=boo.bpw d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (boo.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (boo.sep A₀*boo.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(agF d R).Small B₀.S 668:=by
  rw[he.first];exact hLaw.first (by decide) (by omega)
 have hs₂:(agF d R).Small B₀.T 285:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.bpr he (p:=2130706433) (by decide) (by decide)
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.bps he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.agd
  apply agq hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.agI y hy _ h')
 have hsG:(agF d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.agI y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:boo.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.agI y hy _ he')
 have hcheck:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:bpo G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (fun I hI hi hgen _=>axv hU
    (bpy hI hi hgen hU' hR hR' hRk hUk) hV (hgen _ hmem hVk))
 obtain⟨hb₂,hx,_⟩:=hr.aay
 have hnc:M.bpv d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.bpp hh.prime (le_refl _) hmG hsG ht (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (aaa.agH d R)
   (show M.value=(agF d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.bpt hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hsv hs hb' hw (by omega) hV hVd hVw hU' hmem
 have hgd:affineDegree G≤180900:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:335*540≤180900)
 have hpd:=aoT (hdeg.trans_lt (by decide:335<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (bpc (l:=l) hplain hcharge hc hmax hr.anl).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hrel:=hbudget A₀ hdata hm
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
  (fun z hz=>hh.agI z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.bpq hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end aaa
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized in QuinticSurface18 and ClusterPaid19. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Pay the entire sample set on one prime surface. The graph driver,
the scalar reconstruction polynomial and the distinguished prime factor
can be chosen independently. -/
theorem afR.boU
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  (hoff:boo.boP.aai B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:350≤ s)(hv:165≤v₀)(hs':s≤600)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤335)(hw:w₀≤145)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:abo Fin.val 235 V)
  (hVm:V∈G)(hUk:aeU k U∨U∣R)(hVk:aeU k V)
  (hcur:aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l))
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤335)(ha₁:w₁≤145)(hRk:aeU k R)
  (hdata:boo.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(boo.bos d A₀).Small B₀.S s)(h₂:(boo.bos d A₀).Small B₀.T v₀)
  (hL:L∉G)(hcostL:af2 B₀ s v₀ L 2)
  (hreg:∀z∈T,eval (j₀ z) L≠0 →
   eval (j₀ z) (pderiv 3 R)≠0∧(boo.bos d A₀).Regular d (j₀ z)):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.anE;omega
 obtain⟨ad3,_,hend⟩:=Trace.bpc (l:=l) hplain hcharge hc hmax hr.anl
 let C₀:=(r.c+1:ℚ)/l
 let A₁:=C₀*(18000/l)
 let M₀:=coeff (B₀.aeX E) G 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 let S₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆T:=filter_subset _ _
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load G S₀ j₀ (fun _=>1)) 2 (A₁*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hheavy:afQ B₀ G S₀ j₀ s v₀ l C₀ 18000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₁,M₀] using hex⟩
 exact Trace.bpe hplain hcharge (hoff S₀ hS hheavy) (hjet.sub hS (le_refl 3))
  he hι hd' hchar hr hn hn' hmax hl h3 ha hsv hs hv hs'
  (boo.bpd he (by omega) (by omega) hr hmax (by omega))
  hheavy hU hU' hi hu hb' hw hdata h₁ h₂
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hn=>by rw[←aeval_eq_eval];exact hz z (hS hn) V hVm) hR hR'
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hLaw hb₁ ha₁ hRk hUk hVk
end aaa
end
end
section
/- Pricing for a linear relation independent of the short equation.
   Combines the 71.19 curve-transfer and graph arguments. The original
   graph geometry goes back to espitau #1015, P16Arc015 and
   P17SurfaceSquareGroup, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{I:Ideal (Poly E)}
  {B:Box J}{r:bon}{δ₁ g n l s v:ℕ}
local notation "ν" => algebraMap (Polynomial k) E
theorem boS.boV(h:boS B I T j l s v d r)
  (hsep:boR k I 335 145)
  (haux:∀U:Poly E,Prime U→ ∃V∈I,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V)
  (hjet:afR f ι (ν Polynomial.X) d j T 3 n)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)
  (hsv:v≤ s)(hs:350≤ s)(hv:165≤v)(hs':s≤600)
  (cost:boO g δ₁):
  boQ B I T j l s v g δ₁ d r:=by
 intro hoff
 obtain⟨P,hLaw,hP,hpd,hPk⟩:=hsep
 obtain⟨U,hU',hU,hdiv,_,hi,hu⟩:=hLaw.boW h.prime hP hpd
 obtain⟨V,hV',hV,hVd,hVw,hVk⟩:=haux U hU
 obtain⟨R,hdata,h₁,h₂,hreg⟩:=h.ready
 obtain⟨L,hL,ad3,hgood⟩:=hreg P 335 145 hLaw hpd le_rfl le_rfl
 have ha:l*v≤B.a:=(Nat.mul_le_mul_left l hsv).trans h.boX.horizontal
 exact afR.boU cost.1 cost.2 hoff hjet h.boX hι hd hchar hr hn hn'
  hmax hl h3 ha hsv hs hv hs' h.prime h.size h.agI hU hU' hi hu le_rfl le_rfl
  hV hVd hVw hV' (Or.inr hdiv) hVk h.avr hP hpd hLaw le_rfl le_rfl hPk
  hdata h₁ h₂ hL ad3 hgood
theorem boS.cubic(h:boS B I T j l 366 185 d r)
  (hsep:boR k I 335 145)
  (haux:∀U:Poly E,Prime U→ ∃V∈I,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V)
  (hjet:afR f ι (ν Polynomial.X) d j T 3 n)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l):
  boQ B I T j l 366 185 2364933434 100 d r:=
 h.boV hsep haux hjet hι hd hchar hr hn hn' hmax hl h3 Dp Dp
  Dp Dp (by constructor<;>decide)
theorem boS.boT(h:boS B I T j l 424 187 d r)
  (hsep:boR k I 335 145)
  (haux:∀U:Poly E,Prime U→ ∃V∈I,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V)
  (hjet:afR f ι (ν Polynomial.X) d j T 3 n)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l):
  boQ B I T j l 424 187 2225234422 84 d r:=
 h.boV hsep haux hjet hι hd hchar hr hn hn' hmax hl h3 Dp Dp
  Dp Dp (by constructor<;>decide)
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:aeH E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
namespace Transfer
variable{P:Poly E}{A:ℕ→ Poly E}{δ:Derivation ℤ F F}{a b:ℕ}
/-- Simultaneous lifting applies to the generic point and every sample.
Each term clears exactly the kth power of the motion denominator. -/
def term(M:aeH E J)(d:Derivation ℤ E E)(i:ℕ):Poly E:=
 aAq (M.differential d) M.R 0 (MvPolynomial.X 3) i
def aLv(M:aeH E J)(d:Derivation ℤ E E)
  (P:Poly E)(A:ℕ→ Poly E)(k:ℕ):Poly E:=
 M.D^k*P + ∑i∈range k,M.D^(k-(i+1))*term M d (i+1)*A i
theorem term_eq(ht:∀f,φ (M.differential d f)=φ M.D*δ (φ f))
  (hr:δ (φ M.D)=φ M.R)(i:ℕ):
  φ (term M d i)=φ M.D^i*δ^[i] (φ (MvPolynomial.X 3)):=by
 induction i with
 | zero=>simp[term,aAq]
 | succ i ih=>
  unfold term at ih ⊢
  rw[aAq,next,map_sub,map_mul,map_mul,map_natCast,ht,ih,Derivation.leibniz,
   Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,hr,
   Nat.zero_add,Function.iterate_succ_apply']
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.succ_sub_one,pow_succ,Nat.cast_succ]
   ring
theorem m57(ht:∀f,φ (M.differential d f)=φ M.D*δ (φ f))
  (hr:δ (φ M.D)=φ M.R)(P:Poly E)(A:ℕ→ Poly E)(k:ℕ):
  φ (aLv M d P A k) =
   φ M.D^k*(φ P + ∑i∈range k,δ^[i+1] (φ (MvPolynomial.X 3))*φ (A i)):=by
 rw[aLv,map_add,map_mul,map_pow,map_sum,mul_add,mul_sum]
 congr 1
 refine sum_congr rfl ?_
 intro i hi
 have hi':i+1≤k:=mem_range.mp hi
 rw[map_mul,map_mul,map_pow,term_eq ht hr,←mul_assoc,←pow_add,Nat.sub_add_cancel hi',
  mul_assoc]
theorem lMd{w:J→ℕ}(hm:M.Small w S)(d:Derivation ℤ E E)(i:ℕ):
  abo w (w 3+i*S) (term M d i):=by
 induction i with
 | zero=>simpa[term,aAq] using (abo.var (w:=w) (A:=E) (3:J))
 | succ i ih=>
  unfold term at ih ⊢
  rw[aAq,next,Nat.succ_mul,←Nat.add_assoc]
  refine(adX d _ _ hm.denom hm.acz ih).sub (ih.mul ?_)
  simpa using hm.rate.alo ((↑(0+i):E))
theorem m56{w:J→ℕ}(hm:M.Small w S)
  (hP:abo w b P)(hQ:∀i<k,abo w a (A i))(hw:w 3+a≤b)
  (d:Derivation ℤ E E):abo w (k*S+b) (aLv M d P A k):=by
 apply((hm.denom.pow k).mul hP).add
 apply abo.sum
 intro i hi
 have hi':i+1≤k:=mem_range.mp hi
 apply abo.mono (((hm.denom.pow _).mul (lMd hm d _)).mul (hQ i hi'))
 have hs:(k-(i+1))*S+(i+1)*S=k*S:=by
  rw[←Nat.add_mul,Nat.sub_add_cancel hi']
 omega
theorem send(agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (hP:bov P (a+1) (b+4))(hQ:∀i<k,bov (A i) a b)
  (ha:k*S+(a+1)≤ m*s)(hb:k*V+(b+4)≤ m*v)
  (he:∀z∈T,eval (j z) P + ∑i∈range k,d^[i+1] (j z 3)*eval (j z) (A i)=0):
  aLv M d P A k∈I:=by
 refine agl.contains (k:=m) (t:=1) ⟨?_,?_⟩ (by decide) (by simp) ?_
 · rw[hs.first] at h₁ ⊢
   exact(m56 h₁ hP.1 (fun i hi=>(hQ i hi).1) (by omega) d).mono ha
 · rw[hs.second] at h₂ ⊢
   exact(m56 h₂ hP.2 (fun i hi=>(hQ i hi).2) (by change 3+b≤b+4;omega) d).mono hb
 intro z hz
 rw[afF,aeval_eq_eval,m57 (δ:=d)
  (fun f=>agc d M.D M.v (j z) (hreg z hz).acz f) (hreg z hz).rate.symm,
  eval_X,he z hz,mul_zero]
theorem read(path:dPq φ d δ M)(hy:Coordinates φ δ)
  (hk:RingHom.ker φ=I)(hD:M.D∉I)(hp:aLv M d P A k∈I):
  φ P + ∑i∈range k,δ^[i] (boL φ δ 4)*φ (A i)=0:=by
 rw[←hk,RingHom.mem_ker] at hp hD
 rw[m57 path.tangent path.normal] at hp
 have hx (i:ℕ):δ^[i+1] (φ (MvPolynomial.X 3))=δ^[i] (boL φ δ 4):=by
  rw[Function.iterate_succ_apply,←boL.step _ _ 3,show boL φ δ 3=_ from hy 3]
 simp_rw [hx] at hp
 exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hD)
/-- Keep the extra index of P only when it is really needed. For the
(213,95),(212,90) input, j=90 suffices whenever h>0. -/
theorem dOO{h:ℕ}
  (hh:h<k)(hlead:φ (A h)≠0)
  (hstop:∀i,h< i→i<k→φ (A i)=0)
  (he:φ P + ∑i∈range k,δ^[i] (boL φ δ 4)*φ (A i)=0)
  (hP:bov P (a+1) (b+5))(hQ:∀i<k,bov (A i) a b):
  Equation φ δ (A h) (-P) (fun i=> -A i) a (b+(1-h)) h:=by
 have h₀ (i:ℕ) (hi:i<k):=hQ i hi
 refine⟨hlead,?_,(h₀ _ hh).mono le_rfl (by omega),hP.neg.mono le_rfl (by omega),
  fun i hi=>(h₀ i (by omega)).neg.mono le_rfl (by omega)⟩
 rw[←sum_range_add_sum_Ico _ (show h+1≤k from hh),sum_eq_zero (s:=Ico (h+1) k)
  (fun i hi=>by rw[hstop i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,mul_zero]),
  add_zero,sum_range_succ] at he
 simp only[map_neg,neg_mul,sum_neg_distrib]
 rw[mul_comm (φ (A h))]
 simp_rw [mul_comm (φ (A _))]
 linear_combination he
theorem m59(h:∃i<k,φ (A i)≠0):
  ∃t<k,φ (A t)≠0∧ ∀i,t< i→i<k→φ (A i)=0:=by
 let S:=(range k).filter (fun i=>φ (A i)≠0)
 obtain⟨i,hi,hi'⟩:=h
 have hn:S.Nonempty:=⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩
 obtain⟨ht,ht'⟩:=mem_filter.mp (S.max'_mem hn)
 refine⟨S.max' hn,mem_range.mp ht,ht',?_⟩
 intro j hj hj'
 by_contra h'
 exact hj.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_range.mpr hj',h'⟩))
/-- If the equation disappears, every individual coefficient vanishes
on the surface. A nonzero coefficient in the ambient polynomial ring
alone does not rule this out. -/
theorem alternative(agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (hP:bov P (a+1) (b+5))(hQ:∀i<k,bov (A i) a b)
  (ha:k*S+(a+1)≤ m*s)(hb:k*V+(b+5)≤ m*v)
  (he:∀z∈T,eval (j z) P + ∑i∈range k,d^[i+1] (j z 3)*eval (j z) (A i)=0)
  (path:dPq φ d δ M)(hy:Coordinates φ δ)
  (hk:RingHom.ker φ=I)(hD:M.D∉I):
  (P∈I∧ ∀i<k,A i∈I) ∨
  ∃h<k,(∀i,h< i→i<k→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) a (b+(1-h)) h:=by
 have hz:=send (a:=a) (b:=b+1) agl hs h₁ h₂ hreg hP
  (fun i hi=>(hQ i hi).mono le_rfl (by omega)) ha hb he
 have hfield:=read path hy hk hD hz
 by_cases hlive:∃i<k,φ (A i)≠0
 · right
   obtain⟨h,hh,hsp,hstop⟩:=m59 hlive
   exact⟨h,hh,fun i hi hi'=>by rw[←hk,RingHom.mem_ker];exact hstop i hi hi',
    dOO hh hsp hstop hfield hP hQ⟩
 left
 push Not at hlive
 rw[sum_eq_zero (fun i hi=>by rw[hlive i (mem_range.mp hi),mul_zero]),add_zero] at hfield
 rw[←hk]
 exact⟨hfield,hlive⟩
theorem m58(agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (hP:bov P (a+1) (b+5))(hQ:∀i<k,bov (A i) a b)
  (ha:k*S+(a+1)≤ m*s)(hb:k*V+(b+5)≤ m*v)
  (he:∀z∈T,eval (j z) P + ∑i∈range k,d^[i+1] (j z 3)*eval (j z) (A i)=0)
  (path:dPq φ d δ M)(hy:Coordinates φ δ)
  (hk:RingHom.ker φ=I)(hD:M.D∉I)
  (akE:∃z∈T,eval (j z) P≠0∨ ∃i<k,eval (j z) (A i)≠0):
  ∃h<k,(∀i,h< i→i<k→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) a (b+(1-h)) h:=by
 refine(alternative agl hs h₁ h₂ hreg hP hQ ha hb he path hy hk hD).resolve_left ?_
 rintro ⟨hp,hq⟩
 obtain⟨z,hz,hz'⟩:=akE
 have hzero (f:Poly E) (hf:f∈I):eval (j z) f=0:=by
  rw[←aeval_eq_eval];exact agl.agI z hz f hf
 rcases hz' with h|⟨i,hi,h⟩
 · exact h (hzero _ hp)
 exact h (hzero _ (hq i hi))
end Transfer
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:aeH E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
open abk.Protocol aaa.adI.hI3
variable{K₀:Type} [Field K₀][Algebra (Polynomial K₀) E]{P:Poly E}{A:ℕ→ Poly E}
  {δ:Derivation ℤ F F}{T₀ T₁:Finset abk.Protocol.K}
  {j₀:abk.Protocol.K→J→E}
/-- On a heavy surface, the flexible interpolation equation either
vanishes coefficient by coefficient, or gives an actual equation in
the function field. The former branch supplies a nonzero equation
in just the four base variables. -/
theorem hI6
  (data:hIZ K₀ E j₀ T₀ P A)(hd:afS K₀ d)
  (ht:T₁⊆T₀)(agl:afQ B I T₁ j₀ s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:6*S+213≤ m*s)(hV:6*V+95≤ m*v)
  (hreg:∀z∈T₁,M.Regular d (j₀ z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I):
  (P∈I∧(∀i,A i∈I)∧ ∃H∈I,H≠0∧bov H 213 95) ∨
  ∃h<6,(∀i,h< i→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) 212 (90+(1-h)) h:=by
 have hD:M.D∉I:=
  hI5 agl.dim_eq (mul_nonneg agl.pos (by positivity)) agl.agd
   (fun z hz=>(hreg z hz).unit)
 have hP:=bov.acJ data.lhs.1 data.lhs.2
 have hA (i):=bov.acJ (data.rhs i).1 (data.rhs i).2
 have halt:=Transfer.alternative (a:=212) (b:=90) (k:=6) agl hs h₁ h₂ hreg hP
  (fun i _=>hA i) hS hV (fun z hz=>data.akt d hd z (ht hz)) path hy hk hD
 have hstop (i) (hi:6≤ i):A i∈I:=by rw[data.stop i hi];exact I.zero_mem
 rcases halt with ⟨hp,ha⟩|⟨h,hh,hs',he⟩
 · left
   refine⟨hp,fun i=>(lt_or_ge i 6).elim (ha i) (hstop i),?_⟩
   rcases data.akE with h|⟨i,hi,h⟩
   · exact⟨P,hp,h,hP⟩
   exact⟨A i,ha i hi,h,(hA i).mono (by decide) (by decide)⟩
 right
 exact⟨h,hh,fun i hi=>(lt_or_ge i 6).elim (hs' i hi) (hstop i),he⟩
/-- An input sample where any coefficient survives rules out the
coefficient-wise zero branch. -/
theorem hI7
  (data:hIZ K₀ E j₀ T₀ P A)(hd:afS K₀ d)
  (ht:T₁⊆T₀)(agl:afQ B I T₁ j₀ s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hm:20000≤ m)(hS:S≤3000)(hV:V≤3000)
  (hreg:∀z∈T₁,M.Regular d (j₀ z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (akE:∃z∈T₁,eval (j₀ z) P≠0∨ ∃i,eval (j₀ z) (A i)≠0):
  ∃h<6,(∀i,h< i→ A i∈I) ∧
   Equation φ δ (A h) (-P) (fun i=> -A i) 212 (90+(1-h)) h:=by
 have hS':6*S+213≤ m*s:=
  (show 6*S+213≤ m by omega).trans (Nat.le_mul_of_pos_right _ hs.agv)
 have hV':6*V+95≤ m*v:=
  (show 6*V+95≤ m by omega).trans (Nat.le_mul_of_pos_right _ hs.index)
 refine(hI6 data hd ht agl hs h₁ h₂ hS' hV' hreg path hy hk).resolve_left ?_
 rintro ⟨hp,ha,_⟩
 obtain⟨z,hz,hz'⟩:=akE
 have hzero (f:Poly E) (hf:f∈I):eval (j₀ z) f=0:=by
  rw[←aeval_eq_eval];exact agl.agI z hz f hf
 rcases hz' with h|⟨i,h⟩
 · exact h (hzero _ hp)
 exact h (hzero _ (ha i))
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol abk.agR bn8 adI
open aaa.boo.boP
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:aeH E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:bon}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
/-- For q≥4 the missing leading coefficient is a law of cost (180,78).
It gives a chart at (358,153), independently paid by the second packet. -/
theorem missing(h:Triple k d T j P)(site:boa φ M d δ)
  (hd:afS k d)(hk:RingHom.ker φ=G)
  (rules:dOD k G T j d p)(batch:c2Q k G T j d)
  (hs:af0 B l 272 117)(hq:4≤P.natDegree)
  (ha:φ (P.coeff P.natDegree)=0):
  Bound B G T j l 5820000000:=by
 have he:=h.dPv site hd hk ha (n:=180) (w:=78) (by omega) (by omega)
  Dp Dp
 obtain⟨D,hD,h₁,h₂⟩:=dPd (s:=358) (v:=153) Dp Dp
  Dp Dp
 have hr:=rules.law hD (by unfold boO;decide+kernel:boO 2915827010 121)
  he (by unfold boo.boP.ajh;decide)
 exact Bound.scale (second rules batch hD.boX Dp Dp
  (by decide+kernel) hr) rules.dimension hs hD.boX h₁ h₂ (by decide+kernel)
/-- With a live leading coefficient the third packet needs no fallback.
In particular, the vertical charge in this chart omits the cost of
transferring the full second chart. -/
theorem direct(h:Triple k d T j P)
  (hk:RingHom.ker φ=G)(rules:dOD k G T j d p)
  (hs:af0 B l 272 117)(ha:φ (P.coeff P.natDegree)≠0)
  (pay:∀(D:Box J),Admissible D 120 424 187 →
   boQ D G T j 120 424 187 2225234422 84 d p):
  Bound B G T j l 5820000000:=by
 have hx:∃i,P.coeff i∉G:=by
  refine⟨P.natDegree,?_⟩
  rw[←hk]
  exact fun hz=>ha (RingHom.mem_ker.mp hz)
 obtain⟨D,hD,h₁,h₂⟩:=dPd (s:=424) (v:=187) Dp Dp
  Dp Dp
 have hr:=pay D hD
 exact Bound.scale (hr (aai.akE h.origin hD.boX le_rfl le_rfl
  Dp le_rfl Dp Dp hx))
  rules.dimension hs hD.boX h₁ h₂ (by decide+kernel)
theorem dPC:boO 2225234422 84:=by unfold boO;decide+kernel
theorem dPu:boO 2364933434 100:=by unfold boO;decide+kernel
end Triple
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol abk.agR bn8 adI
open aaa.boo.boP
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:aeH E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:bon}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
open Polynomial
/-- Specializing at a nonvanishing cubic leading coefficient, the second
W derivative is a linear equation for the fourth jet. -/
theorem dOP(h:Triple k d T j P)(site:boa φ M d δ)
  (hy:Coordinates φ δ)(hq:P.natDegree≤3)
  (ha:φ (P.coeff P.natDegree)≠0)
  (hroot:(Polynomial.X-Polynomial.C (boL φ δ 4))^3∣P.map φ):
  ∃D:boo.boj E,bok φ d δ 366 185 D:=by
 letI:CharP F 2130706433:=dOQ Dp φ
 obtain⟨hm,hdeg,_⟩:=h.specialize ha
 have he:(P.map φ).natDegree=3:=by
  have hq':=natDegree_le_of_dvd hroot hm
  rw[natDegree_pow,natDegree_X_sub_C,mul_one] at hq'
  omega
 let Q:=derivative^[2] P
 have hd:Bidegree Q 182 86:=h.origin.degree.dOR 2
 have hmain:φ (Q.coeff 1)≠0:=by
  rw[←Polynomial.coeff_map]
  unfold Q
  rw[←iterate_derivative_map,coeff_iterate_derivative,nsmul_eq_mul]
  apply mul_ne_zero
  · exact(CharP.cast_eq_zero_iff F 2130706433 _).not.mpr
     (Nat.not_dvd_of_pos_of_lt Dp Dp)
  rw[show 1+2=(P.map φ).natDegree by omega,coeff_natDegree,leadingCoeff_ne_zero]
  exact hm
 have hu:(Q.map φ).natDegree≤1:=by
  unfold Q
  rw[←iterate_derivative_map]
  exact(natDegree_iterate_derivative _ _).trans (by omega)
 let z:=boL φ δ 4
 have hv:Polynomial.X-Polynomial.C z∣Q.map φ:=by
  unfold Q
  rw[←iterate_derivative_map,Function.iterate_succ_apply',Function.iterate_succ_apply',
   Function.iterate_zero_apply]
  have h₁:=pow_sub_one_dvd_derivative_of_pow_dvd hroot
  have h₂:=pow_sub_one_dvd_derivative_of_pow_dvd h₁
  simpa only[show 3-1-1=1 by decide,pow_one] using h₂
 have hx:(Q.map φ).eval z=0:=dvd_iff_isRoot.mp hv
 rw[eval_eq_sum_range' (show(Q.map φ).natDegree<2 by omega)] at hx
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Polynomial.coeff_map,
  pow_zero,mul_one,pow_one] at hx
 have h₁:bov (Q.coeff 1) 181 82:=(hd.dOO hmain).2.2
 have h₂:bov (-Q.coeff 0) 182 86:=(hd.cost hmain 0 Dp).neg
 have hq':φ (Q.coeff 1)*z=φ (-Q.coeff 0):=by
  rw[map_neg]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)
 exact⟨_,site.direct hy hmain hq' h₁ h₂ Dp Dp Dp Dp⟩
end Triple
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol abk.agR bn8 adI
open aaa.boo.boP
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:aeH E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:bon}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
/-- This is the second global chart, selected whenever q≤3, including
the constant and purely linear cases.  The ordinary equation is needed
only when its leading coefficient vanishes at the generic point. -/
theorem lower(h:Triple k d T j P)(site:boa φ M d δ)
  (hd:afS k d)(hy:Coordinates φ δ)(hk:RingHom.ker φ=G)
  (rules:dOD k G T j d p)(batch:c2Q k G T j d)
  (hs:af0 B l 366 185)(hl:l≤22000)(h3:3∣l)(hq:P.natDegree≤3)
  {T':Finset K}(ht:T'⊆T)(agl:afQ B G T' j 366 185 l u m)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:184+23*S≤ m*366)(hV:94+23*V≤ m*185)
  (hreg:∀z∈T',M.Regular d (j z))(path:dPq φ d δ M)
  (hdriver:∀R:boo.boj E,bok φ d δ 366 185 R →
   boQ B G T j l 366 185 2364933434 100 d p):
  Bound B G T j l 2364933434:=by
 apply narrow rules batch hs
 by_cases ha:φ (P.coeff P.natDegree)=0
 · have he:=h.dPv site hd hk ha (n:=184) (w:=94)
    (Nat.sub_le _ _) (Nat.sub_le _ _) (by decide) (by decide)
   have hb:Admissible B l 366 185:=⟨hs,hl,h3,by decide,by decide,by decide,by decide⟩
   exact rules.law hb dPu he (by unfold boo.boP.ajh;decide)
 obtain⟨D,hD⟩:=h.dOP site hy hq ha
  (h.root ht agl hs h₁ h₂ hS hV hreg path hy hk)
 exact hdriver D hD
end Triple
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol abk.agR bn8 adI
open aaa.boo.boP
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Infinite E][Field F][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:Poly E →+* F}{M:aeH E J}{δ:Derivation ℤ F F}
  {d:Derivation ℤ E E}{T T₀:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{p:bon}{s v l f r a:ℕ}{R:Poly E}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
variable{P:Polynomial (Poly E)}{Z₀ H:Poly E}{A:ℕ→ Poly E}
 {S V m n w t:ℕ}{u:ℚ}
namespace Triple
/-- The order-zero equation or a completely vanishing pencil both
give drivers in the same chart.  A positive order is handed to the
valuation proof using the fixed cubic-multiplicity relation. -/
theorem aaS(h:Triple k d T j P)(site:boa φ M d δ)
  (hd:afS k d)(hy:Coordinates φ δ)(hk:RingHom.ker φ=G)
  (rules:dOD k G T j d p)(batch:c2Q k G T j d)
  (hs:af0 B l 272 117)(hq:4≤P.natDegree)
  {T':Finset K}(ht:T'⊆T)(agl:afQ B G T' j 272 117 l u m)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:184+23*S≤ m*272)(hV:94+23*V≤ m*117)
  (hreg:∀z∈T',M.Regular d (j z))(path:dPq φ d δ M)
  (hflex:(Z₀∈G∧(∀i,A i∈G)∧ ∃H∈G,H≠0∧bov H 213 95) ∨
   ∃t<6,(∀i,t< i→ A i∈G) ∧
    Equation φ δ (A t) (-Z₀) (fun i=> -A i) 212 (90+(1-t)) t)
  (hdriver:∀R:boo.boj E,bok φ d δ 424 187 R →
   ∀D:Box J,Admissible D 120 424 187 →
    boQ D G T j 120 424 187 2225234422 84 d p)
  (hw:∀t,0<t→t<6 →
   Equation φ δ (A t) (-Z₀) (fun i=> -A i) 212 90 t →
   Bidegree P 184 94→4≤P.natDegree→ P.natDegree≤23 →
   φ (P.coeff P.natDegree)≠0→ P.map φ≠0 →
   (P.map φ).natDegree=P.natDegree →
   (Polynomial.X-Polynomial.C (boL φ δ 4))^3∣P.map φ →
   Bound B G T j l 5820000000):
  Bound B G T j l 5820000000:=by
 by_cases ha:φ (P.coeff P.natDegree)=0
 · exact h.missing site hd hk rules batch hs hq ha
 rcases hflex with ⟨_,_,U,hu,hu',hc⟩|⟨t,ht',_,he⟩
 · rw[←hk] at hu
   obtain⟨Q,_,_,_,hq⟩:=site.boD hu' (RingHom.mem_ker.mp hu) hc
    Dp Dp (s:=424) (v:=187) Dp Dp
    Dp Dp
   exact h.direct hk rules hs ha (hdriver _ hq)
 by_cases hz:t=0
 · subst t
   have heq:φ (A 0)*boL φ δ 4=φ (-Z₀):=by
    simpa only[Function.iterate_zero_apply,range_zero,sum_empty,add_zero] using he.ode
   exact h.direct hk rules hs ha (hdriver _ (site.direct hy he.aGe heq
    he.g he.source Dp Dp Dp Dp))
 have ht₀:0<t:=by omega
 rw[show 90+(1-t)=90 by omega] at he
 obtain⟨hm,hd',hl⟩:=h.specialize ha
 exact hw t ht₀ ht' he h.origin.degree hq hl ha hm hd'
  (h.root ht agl hs h₁ h₂ hS hV hreg path hy hk)
end Triple
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry abk.Protocol ProximityPrize.Benchmark
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F][CharP E 2130706433]
  {φ:Poly E →+* F}{M:aeH E J}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {R:boo.boj E}{s v n l:ℕ}{B:Box J}
  {I:Ideal (Poly E)}{T:Finset K}{f:Family}{ι:K →+* E}{u:E}
  {j:K→J→E}{basis:f.bom}{r:bon}
theorem bok.bpm(h:bok φ d δ s v R)(g:boa φ M d δ)
  (hk:RingHom.ker φ=I)(hz:∀z∈T,j z∈zeroLocus E I)
  (hreg:∀z∈T,M.Regular d (j z))
  (hj:afR f ι u d j T 3 n)(hc:af0 B l s v)
  (hs:350≤ s)(hs':s≤600)(hv:165≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  boS B I T j l s v d r:=by
 subst I
 refine⟨hc,RingHom.ker_isPrime φ,g.size,hz,
  h.avr g.orbit rfl hz hreg hj hc hs' hr hn hl,R,h.data,?_,?_,?_⟩
 · rw[hc.first];exact h.first
 · rw[hc.second];exact h.second
 intro P a w hu hp ha hw
 obtain⟨L,hL,hL',hgood⟩:=h.filter g.orbit hc hu
  (fun he=>hp (RingHom.mem_ker.mpr he)) (by omega) (by omega)
 refine⟨L,fun he=>hL (RingHom.mem_ker.mp he),hL',fun z h'=> ?_⟩
 refine hgood (j z) ?_ (hreg z h')
 intro Q hQ
 rw[←aeval_eq_eval]
 exact hz z h' Q hQ
end aaa.bn6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI adI.hI3
variable{T₀:Finset K}{P:Polynomial (Poly E)}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
structure Data(k:Type) [Field k] [Algebra (Polynomial k) E] (d:Derivation ℤ E E)
  (j:K→J→E)(T:Finset K)(P:Polynomial (Poly E)):Prop where
 one:∃R:Polynomial (ahI k),R≠0∧agv R≤97∧index R≤50 ∧
   vertical R≤72*178286∧Origin d T j (R.map (MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E))) 97 50 1
 two:∃R:Polynomial (ahI k),R≠0∧agv R≤141∧index R≤74 ∧
   vertical R≤105*178286-46108∧Origin d T j (R.map (MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E))) 141 74 2
 triple:Triple k d T j P
 linear:∃L A,hIZ k E j T L A
structure dcu(k:Type) [Field k] [Algebra (Polynomial k) E] (d:Derivation ℤ E E)
  (j:K→J→E)(T:Finset K)(G:Ideal (Poly E))(R:Poly E)
  (φ:Poly E →+* F)(δ:Derivation ℤ F F):Prop where
 kernel:RingHom.ker φ=G
 site:boa φ (agF d R) d δ
 law:Law R 3 335 145
 acv:R∈G
 sep:pderiv 3 R∉G
 short:aeU k R
 aux:Aux k G
 reg:∀z∈T,(agF d R).Regular d (j z)
theorem dcu.tan(h:dcu k d j T G R φ δ):
  Tangent ((agF d R).differential d) G:=by
 rw[←h.kernel]
 intro q hq
 apply RingHom.mem_ker.mpr
 rw[h.site.orbit.coeff,RingHom.mem_ker.mp hq,map_zero,mul_zero]
theorem dcu.coord(h:dcu k d j T G R φ δ):Coordinates φ δ:=by
 apply nLs h.site.orbit
 intro i hi
 rw[h.site.acz i hi,map_mul]
theorem dcu.path(h:dcu k d j T G R φ δ):dPq φ d δ (agF d R):=
 of_orbit h.site.orbit rfl
theorem Context.nKZ(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (g:dcu k d j T G R φ δ)(data:Data k d j T₀ P)(sub:T⊆T₀)
  (he:af0 B 120 366 185)(hq:P.natDegree≤3)
  (hh:afQ B G T j 366 185 120 (354120/(120:ℚ)) 6000):
  Bound B G T j 120 2364933434:=by
 have h₁:(agF d R).Small B.S 668:=by
  rw[he.first];exact g.law.first Dp Dp
 have h₂:(agF d R).Small B.T 285:=by
  rw[he.second];exact g.law.second Dp
 have ht:=data.triple.restrict sub
 have rules:=c.jets.dPc c.lift c.nHi c.char c.valid c.length c.top c.max
  hh.prime hh.dim_eq hh.agI g.aux
 have batch:=ht.dPN g.site c.nHi g.kernel sub data.one data.two
 refine ht.lower g.site c.nHi g.coord g.kernel rules batch he Dp Dp hq
  (Subset.refl T) hh h₁ h₂ Dp Dp g.reg g.path ?_
 intro D hd
 have hlo:=c.valid.aay.2.2.2.1
 exact(hd.bpm g.site g.kernel hh.agI g.reg c.jets he Dp Dp
  Dp c.valid hn (by omega)).cubic ⟨R,g.law,g.acv,g.sep,g.short⟩ g.aux
  c.jets c.lift c.nHi c.char c.valid c.length c.top c.max Dp Dp
theorem Context.nKY(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (g:dcu k d j T G R φ δ)(data:Data k d j T₀ P)(sub:T⊆T₀)
  (he:af0 B 120 272 117)(hq:4≤P.natDegree)
  (hh:afQ B G T j 272 117 120 (354120/(120:ℚ)) 16000):
  Bound B G T j 120 5820000000:=by
 have h₁:(agF d R).Small B.S 668:=by
  rw[he.first];exact g.law.first Dp Dp
 have h₂:(agF d R).Small B.T 285:=by
  rw[he.second];exact g.law.second Dp
 have ht:=data.triple.restrict sub
 have rules:=c.jets.dPc c.lift c.nHi c.char c.valid c.length c.top c.max
  hh.prime hh.dim_eq hh.agI g.aux
 have batch:=ht.dPN g.site c.nHi g.kernel sub data.one data.two
 obtain⟨L,A,hdata⟩:=data.linear
 have hx:=hI6 hdata c.nHi sub hh he h₁ h₂ Dp Dp
  g.reg g.path g.coord g.kernel
 refine ht.aaS g.site c.nHi g.coord g.kernel rules batch he hq
  (Subset.refl T) hh h₁ h₂ Dp Dp g.reg g.path hx ?_ ?_
 · intro D hd B' hB
   have hlo:=c.valid.aay.2.2.2.1
   exact(hd.bpm g.site g.kernel hh.agI g.reg c.jets hB.boX Dp Dp
    Dp c.valid hn (by omega)).boT ⟨R,g.law,g.acv,g.sep,g.short⟩ g.aux
    c.jets c.lift c.nHi c.char c.valid c.length c.top c.max Dp Dp
 intro t _ ht' ode hdeg hq hn' ha hp hj hr
 obtain⟨Z₀,hz,hc,pay⟩:=unit he T j g.coord g.path ode ht' hdeg hq hn' ha hp hj hr
 exact c.gjz he hh g.aux g.law g.acv g.sep g.short g.tan g.reg g.kernel g.path hz hc pay
end aaa.bo9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
inductive a5l(q:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ Prop
 | cubic (h:q≤3):a5l q 366 185 2370000000 2364933434 6000
 | higher (h:4≤q):a5l q 272 117 5821000000 5820000000 16000
theorem gWy(q:ℕ):∃s v z g m,a5l q s v z g m∧gjV s v z:=by
 rcases Nat.lt_or_ge q 4 with h|h
 · exact⟨_,_,_,_,_,.cubic (by omega),gkw⟩
 exact⟨_,_,_,_,_,.higher h,gkv⟩
theorem a5l.dSc(h:a5l q s v z g m):
  272≤ s∧117≤v∧5000≤ m ∧
  354120/(120:ℚ)*(m/120)+354120/120*(2/120)≤(z:ℚ)/120^2 ∧
  (g:ℚ)/120^2+354120/120*(2/120)≤(z:ℚ)/120^2:=by
 cases h<;>norm_num
theorem Context.charge(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (pl:a5l P.natDegree s v z g m)(he:af0 B 120 s v)
  (hH:Prime H)(hLaw:Law H 3 335 145)(hi:3∈H.vars)
  (hBox:ayJ k L H)(hL:L≤1100000000)
  (aux:dPO k T₀ j 540 H)
  (hp:G.IsPrime)(hd:dim G=2)(hz:∀x∈T,j x∈zeroLocus E G)
  (hm:H∈G)
  (cur:aeR (B.aeX E) G T j (fun _=>1) 1 (354120/(120:ℚ))):
  Bound B G T j 120 z:=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=aux
 obtain⟨hs,hv,hk,hw,hg⟩:=pl.dSc
 by_contra hex
 obtain⟨F,inst,φ,δ,R,a,hφ,site,hr,ha,hR,hsep,hRk,haux,S,hST,hh,hreg,hns,hx⟩:=
  c.jets.dPM he (by omega) (by omega) hp hd hz hm hH hLaw hi le_rfl le_rfl hBox hL
   hV hVd hVw hVk (fun x h=>hVz _ (sub h)) c.nHi cur (by positivity) hk hw hg hex
 have ready:dcu k d j S G R φ δ:=
  ⟨hφ.symm,site,⟨hr.agv,hr.index.mono (by omega),hr.upper⟩,hR,hsep,hRk,haux,hreg⟩
 apply hx
 cases pl with
 | cubic hq=>exact(c.sub hST).nKZ hn ready data (hST.trans sub) he hq hh
 | higher hq=>exact(c.sub hST).nKY hn ready data (hST.trans sub) he hq hh
theorem Context.avr(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (he:af0 B 120 s v)(hs:272≤ s)(hv:117≤v)
  (hLaw:Law H 3 335 145)(hi:3∈H.vars):
  aeR (B.aeX E) (Ideal.span {H}) T j (fun _=>1) 1 (354120/(120:ℚ)):=by
 have hs':af0 B 40 816 351:=
  ⟨he.first,he.second,by decide,by decide,by decide,
   le_trans (show 40*816≤120*s by omega) he.horizontal,
   le_trans (show 40*351≤120*v by omega) he.vertical⟩
 have⟨_,_,_,hl,hu,_⟩:=c.valid.aay
 refine(c.jets.boq hLaw hi (by decide:335<primeK) hs'
  (by decide) (by decide) c.valid hn (by omega)).mono ?_
 have ha:(r.c:ℚ)+1≤118040:=by exact_mod_cast hu
 linarith only[ha]
theorem Context.aCF(c:Context b κ₀ ι d j T₀ n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (pl:a5l P.natDegree s v z g m)(he:af0 B 120 s v)(std:B.Standard)
  (hH:TypeCap H a u)(ha:a≤335)(hu:u≤145)(hd:pderiv 3 H≠0)
  (hBox:ayJ k L H)(hL:L≤1100000000)(aux:dPO k T₀ j 540 H)
  {w:K→ℕ}(orders:∀x∈T,H∈afE (j x) (w x))
  (weight:0 < ∑x∈T,w x):
  B.aeS H T j w ((z:ℚ)/120^2) (354120/(120:ℚ)):=by
 have hi:3∈H.vars:=by by_contra hh;exact hd (pderiv_eq_zero_of_notMem_vars hh)
 have hLaw:Law H 3 335 145:=
  ⟨hH.degree.le.trans ha,(agZ Fin.val H).mono (hH.index.le.trans hu),by intro i _;omega⟩
 have hc:=(c.sub sub).avr hn he pl.dSc.1 pl.dSc.2.1 hLaw hi
 refine⟨hH.prime,std,orders,weight,?_,hc,by positivity,by positivity⟩
 intro I hI hp hdim
 rw[←agp]
 have hsub:agn I T j⊆T:=ago
 exact(c.sub (hsub.trans sub)).charge hn data (hsub.trans sub) pl he hH.prime hLaw hi
  hBox hL aux hp hdim (fun _ h=>(agr.mp h).2)
  (hI (Ideal.mem_span_singleton_self H)) ((hc.restrict hI).sub hsub)
end aaa.bo9
end
end
end
