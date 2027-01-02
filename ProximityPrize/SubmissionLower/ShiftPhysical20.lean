import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.ShiftAffine20
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
/-! A common affine flag avoiding finitely many missing extremal coefficients. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k:Type*} [Field k]{i j p q t:ℕ}
  {F:MvPolynomial (Fin 5) k}
local notation "Π₅" => MvPolynomial (Fin 5) k
local notation "D" => (Fin 5 →₀ ℕ)
def width(F:Π₅):ℕ:=F.support.sup fun m=>m 0+m 1
def dQP(F:Π₅):ℕ:=width F+2*degreeOf 1 F
theorem m9c(F:Π₅)(m:D)(hm:m∈F.support):
  m 0+m 1≤width F:=le_sup (f:=fun d:D=>d 0+d 1) hm
theorem tRw(a b c:k)(m:D)(h₂:m 2=0)(h₄:m 4=0)(i j t:ℕ):
  (aI5 a b (monomial m c)).coeff (tip i j t) =
   if j≤ m 1∧i≤ m 0+(m 1-j)∧m 3=t then bin a b c (m 0) (m 1) i j else 0:=by
 rw[tRx a b c m h₂ h₄]
 simp only[coeff_sum,coeff_monomial,tip_eq]
 by_cases hj:j≤ m 1
 · rw[sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
   · by_cases hi:i≤ m 0+(m 1-j)
     · rw[sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
       · simp[hi,hj]
       intro r _ hr
       simp[hr]
     simp only[if_neg (by simp[hi]:¬(j≤ m 1∧i≤ m 0+(m 1-j)∧m 3=t))]
     refine sum_eq_zero fun r hr=> ?_
     have hn:r≠i:=fun h=>hi (h ▸ Nat.le_of_lt_succ (mem_range.mp hr))
     simp[hn]
   intro s _ hs
   simp[hs]
 simp only[if_neg (by simp[hj]:¬(j≤ m 1∧i≤ m 0+(m 1-j)∧m 3=t))]
 refine sum_eq_zero fun s hs=> ?_
 have hn:s≠j:=fun h=>hj (h ▸ Nat.le_of_lt_succ (mem_range.mp hs))
 simp[hn]
def face(F:Π₅)(z r:D→ℕ)(p t:ℕ):=
 ∑m∈F.support.filter (fun m=>z m=p∧m 3=t),
  Polynomial.C (F.coeff m)*Polynomial.X^(r m)
theorem dfp(z r:D→ℕ){m:D}(hm:m∈F.support)
  (h:∀n∈F.support,z n=z m→n 3=m 3→ r n=r m→n=m):
  face F z r (z m) (m 3)≠0:=by
 intro he
 have h₀:=congrArg (fun G:Polynomial k=>G.coeff (r m)) he
 simp only[face,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow] at h₀
 rw[sum_eq_single_of_mem m (mem_filter.mpr ⟨hm,rfl,rfl⟩)] at h₀
 · exact mem_support_iff.mp hm (by simpa using h₀)
 intro n hn hne
 obtain⟨hn₀,hn₁,hn₂⟩:=mem_filter.mp hn
 have hr:r n≠r m:=fun hnm=>hne (h n hn₀ hn₁ hn₂ hnm)
 simp[hr,Ne.symm hr]
theorem t7d(a b:k)(t:ℕ)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0):
  (aI5 a b F).coeff (tip (width F) 0 t) =
   (face F (fun m=>m 0+m 1) (fun m=>m 1) (width F) t).eval a:=by
 conv=>lhs;pattern aI5 a b F;rw[F.as_sum]
 simp only[map_sum,coeff_sum,face,Polynomial.eval_finsetSum,sum_filter,
  Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
 refine sum_congr rfl fun m hm=> ?_
 rw[tRw _ _ _ m
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₂.le m hm))
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₄.le m hm))]
 have hw:=m9c F m hm
 by_cases h:m 0+m 1=width F
 · by_cases ht:m 3=t<;>simp[bin,←h,ht]
 simp[h,not_le.mpr (lt_of_le_of_ne hw h)]
theorem t7c(a b:k)(t:ℕ)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0):
  (aI5 a b F).coeff (tip 0 (degreeOf 1 F) t) =
   (face F (fun m=>m 1) (fun m=>m 0) (degreeOf 1 F) t).eval b:=by
 conv=>lhs;pattern aI5 a b F;rw[F.as_sum]
 simp only[map_sum,coeff_sum,face,Polynomial.eval_finsetSum,sum_filter,
  Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
 refine sum_congr rfl fun m hm=> ?_
 rw[tRw _ _ _ m
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₂.le m hm))
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₄.le m hm))]
 have hw:=degreeOf_le_iff.mp (@le_refl ℕ _ (degreeOf 1 F)) _ hm
 by_cases h:m 1=degreeOf 1 F
 · by_cases ht:m 3=t<;>simp[bin,←h,ht]
 simp[h,not_le.mpr (lt_of_le_of_ne hw h)]
theorem possible(hF:F≠0)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0):
  ∃P Q:Polynomial k,P≠0∧Q≠0∧ ∀a b:k,P.eval a≠0→Q.eval b≠0 →
   Bounds (aI5 a b F) (width F) (degreeOf 1 F):=by
 obtain⟨m,hm,hm'⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF) (fun m=>m 0+m 1)
 obtain⟨n,hn,hn'⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF) (fun m=>m 1)
 have e:width F=m 0+m 1:=hm'
 have f:degreeOf 1 F=n 1:=(degreeOf_eq_sup ..).trans hn'
 have free:∀d∈F.support,d 2=0∧d 4=0:=fun d hd=>
  ⟨Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₂.le d hd),
   Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₄.le d hd)⟩
 refine⟨face F (fun d=>d 0+d 1) (fun d=>d 1) (width F) (m 3),
  face F (fun d=>d 1) (fun d=>d 0) (degreeOf 1 F) (n 3),?_,?_,?_⟩
 · rw[e]
   apply dfp _ _ hm
   intro d hd hg h₃ hi
   obtain⟨hd₂,hd₄⟩:=free d hd
   obtain⟨hm₂,hm₄⟩:=free m hm
   ext i
   fin_cases i<;>simp only[Fin.reduceFinMk]<;>omega
 · rw[f]
   apply dfp _ _ hn
   intro d hd hg h₃ hi
   obtain⟨hd₂,hd₄⟩:=free d hd
   obtain⟨hn₂,hn₄⟩:=free n hn
   ext i
   fin_cases i<;>simp only[Fin.reduceFinMk]<;>omega
 intro a b ha hb
 refine⟨?_,⟨tip (width F) 0 (m 3),?_,by simp,by simp⟩,⟨tip 0 (degreeOf 1 F) (n 3),?_,by simp,by simp⟩⟩
 · intro d hd
   obtain⟨r,hr,h₀,h₁,h₂,_,h₄⟩:=t5U a b h₂ h₄ hd
   exact⟨h₀.trans (m9c F r hr),h₁.trans (degreeOf_le_iff.mp le_rfl _ hr),h₂,h₄⟩
 · rwa[MvPolynomial.mem_support_iff,t7d a b _ h₂ h₄]
 rwa[MvPolynomial.mem_support_iff,t7c a b _ h₂ h₄]
theorem t7b[Infinite k]{P Q:Polynomial k}(hp:P≠0)(hq:Q≠0):
  ∃a:k,P.eval a≠0∧Q.eval a≠0:=by
 by_contra! he
 apply mul_ne_zero hp hq
 apply Polynomial.funext
 intro a
 by_cases h:P.eval a=0
 · simp[h]
 simp[he a h]
end ahk.Shift
end
end
section
/-! Rank of translated trapezoids, expressed in the original coordinates. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k C E:Type*} [Field k][Field C][Field E][Algebra k C][Algebra k E]
  {l w i j t r:ℕ}{x y s:E}{u:Fin 5→ C}{v:Fin 5→E}
  {F G:MvPolynomial (Fin 5) k}
theorem t8z(a b:k)(v:Fin 5→E):
  extent k (aCr a b v)=extent k v:=by
 let M:=IntermediateField.adjoin k ({v 0,v 1}:Set E)
 let N:=IntermediateField.adjoin k ({aCr a b v 0,aCr a b v 1}:Set E)
 have e:N=M:=by
  have hx:v 0∈M:=IntermediateField.subset_adjoin k _ (by simp)
  have hy:v 1∈M:=IntermediateField.subset_adjoin k _ (by simp)
  have hX:v 0-algebraMap k E b∈N:=
   IntermediateField.subset_adjoin k _ (by simp[aCr])
  have hY:v 1-algebraMap k E a*v 0∈N:=
   IntermediateField.subset_adjoin k _ (by simp[aCr])
  have hX':v 0∈N:=by simpa using N.add_mem hX (N.algebraMap_mem b)
  have hY':v 1∈N:=by simpa using N.add_mem hY (N.mul_mem (N.algebraMap_mem a) hX')
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z (rfl|hz)
    · exact M.sub_mem hx (M.algebraMap_mem b)
    rw[Set.mem_singleton_iff] at hz
    rw[hz]
    exact M.sub_mem hy (M.mul_mem (M.algebraMap_mem a) hx)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (rfl|hz)
  · exact hX'
  rw[Set.mem_singleton_iff] at hz
  rwa[hz]
 change (minpoly N (v 3)).natDegree=(minpoly M (v 3)).natDegree
 rw[e]
theorem t8A(a b:k)(m n:ℕ)(hi:m+n+i+j≤l)(hj:n+j≤w)(hr:r<t):
  x^m*y^n*(x-algebraMap k E b)^i*(y-algebraMap k E a*x)^j*s^r∈ag9 k x y s l w 0 t:=by
 let V:=ag9 k x y s l w 0 t
 induction j generalizing m n with
 | zero=>
  rw[pow_zero,mul_one]
  induction i generalizing m n with
  | zero=>
   rw[pow_zero,mul_one]
   exact art (by omega) (by omega) hr
  | succ i ih=>
   have h₁:=ih (m+1) n (by omega) (by omega)
   have h₂:=V.smul_mem b (ih m n (by omega) (by omega))
   convert V.sub_mem h₁ h₂ using 1
   rw[Algebra.smul_def]
   ring
 | succ j ih=>
  have h₁:=ih m (n+1) (by omega) (by omega)
  have h₂:=V.smul_mem a (ih (m+1) n (by omega) (by omega))
  convert V.sub_mem h₁ h₂ using 1
  rw[Algebra.smul_def]
  ring
theorem t8B(a b:k)(v:Fin 5→E)(l w t:ℕ):
  ag9 k (aCr a b v 0) (aCr a b v 1) (aCr a b v 3) l w 0 t ≤
   ag9 k (v 0) (v 1) (v 3) l w 0 t:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨⟨⟨⟨i,j⟩,h⟩,r⟩,rfl⟩
 rw[stair_mem] at h
 simpa[aCr] using (t8A (x:=v 0) (y:=v 1) (s:=v 3)
  (i:=i) (j:=j) (l:=l) (w:=w) a b 0 0 (by omega) (by omega) r.isLt)
theorem aJ8[Infinite k]
  (hf₂:degreeOf 2 F=0)(hf₄:degreeOf 4 F=0)
  (hg₂:degreeOf 2 G=0)(hg₄:degreeOf 4 G=0)
  (hB:0<dQP F)(hd:0<dQP G)
  (ht:0<degreeOf 3 F)(hs:Transcendental k (v 3))
  (hC:aeval u F=0)(hE:aeval v F=0)(hc:law F u)
  (hG:plane G v)(hw:w≤l):
  (w+1)*(2*l+2-w)*degreeOf 3 F≤2*(
   finrank k (ag9 k (v 0) (v 1) (v 3) l w 0 (degreeOf 3 F)) +
   ∑i∈range (w+1),ajE l w (dQP F) (degreeOf 3 F) (dQP G*extent k v) i):=by
 have hF₀:F≠0:=by rintro rfl;simp at ht
 have hG₀:G≠0:=by rintro rfl;simp[dQP,width] at hd
 obtain⟨P,Q,hP,hQ,h⟩:=possible hF₀ hf₂ hf₄
 obtain⟨R,S,hR,hS,g⟩:=possible hG₀ hg₂ hg₄
 obtain⟨a,hp,hr⟩:=t7b hP hR
 obtain⟨b,hq,hs'⟩:=t7b hQ hS
 have he:=t5T a b hf₂ hf₄
 have h₀:=t63 (h a b hp hq) hB (he.symm ▸ ht)
  (v:=aCr a b v) hs ((t5R a b F u).trans hC)
  ((t5R a b F v).trans hE) (t5W a b hc) (t5X a b hG)
  (g a b hr hs').aNp hd hw
 rw[he,t8z] at h₀
 exact h₀.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
  (Submodule.finrank_mono (t8B a b v l w _)) _))
end ahk.Shift
end
end
section
/-! Passing to the original coefficient field and to a translated shift parameter. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset Submodule
open scoped Classical Polynomial
variable{k D E B:Type*} [Field k][Field D][Field E][Field B][Algebra k E][Algebra D B]
  {ι:Type*}{x y s:E}{t l w r n:ℕ}
theorem uap{R:Type*} [CommRing R][Algebra D R]
  (σ:D →+* k)(f:R →+* E)
  (hf:∀a,f (algebraMap D R a)=algebraMap k E (σ a))
  {W:Submodule k E}{S:Set R}(h:∀a∈S,f a∈W){a:R}(ha:a∈span D S):
  f a∈W:=by
 induction ha using Submodule.span_induction with
 | mem a ha=>exact h a ha
 | zero=>simp
 | add a b _ _ ha hb=>simpa using W.add_mem ha hb
 | smul a b _ hb=>
  rw[Algebra.smul_def,map_mul,hf,←Algebra.smul_def]
  exact W.smul_mem _ hb
theorem agG(σ:D →+* k)(f:B →+* E)
  (hf:∀a,f (algebraMap D B a)=algebraMap k E (σ a))
  (S:Set B)[Module.Finite D (span D S)]:
  finrank k (span k (f '' S))≤finrank D (span D S):=by
 obtain⟨b,_,hb,_⟩:=exists_fun_fin_finrank_span_eq D S
 have h:span k (f '' S)≤ span k (Set.range (f ∘ b)):=by
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  apply uap σ f hf (S:=Set.range b)
  · rintro _ ⟨i,rfl⟩
    exact subset_span ⟨i,rfl⟩
  rw[hb]
  exact subset_span ha
 have:Module.Finite k (span k (Set.range (f ∘ b))):=
  Module.Finite.span_of_finite _ (Set.finite_range _)
 exact(Submodule.finrank_mono h).trans ((t69 (f ∘ b)).trans (Fintype.card_fin _).le)
def raw(D:Type*)[Field D]{B:Type*} [Field B][Algebra (Polynomial D) B]
  {ι:Type*}(f:ι→B)(n:ℕ):Set B:=
 Set.range (fun p:ι×Fin (n+1)=>algebraMap (Polynomial D) B (Polynomial.X^p.2.val)*f p.1)
theorem t7U[Finite ι][Algebra (Polynomial D) B](f:ι→B)(n:ℕ):
  Module.Finite D (span D (raw D f n)):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
variable[Algebra (Polynomial D) B]
theorem uao(τ:B →+* E)(c:k)
  (ht:τ (algebraMap (Polynomial D) B Polynomial.X)=s+algebraMap k E c)
  (f:ι→B){u:E}(hu:u∈span k (Set.range (τ ∘ f)))(hr:r≤n):
  u*s^r∈span k (τ '' raw D f n):=by
 let V:=span k (τ '' raw D f n)
 let z:=τ (algebraMap (Polynomial D) B Polynomial.X)
 have hh (j:ℕ) (hj:j≤n):u*z^j∈V:=by
  induction hu using Submodule.span_induction with
  | mem a ha=>
   obtain⟨i,rfl⟩:=ha
   apply subset_span
   refine⟨_,⟨(i,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩,?_⟩
   simp[z,mul_comm]
  | zero=>simp
  | add a b _ _ ha hb=>simpa only[add_mul] using V.add_mem ha hb
  | smul a b _ hb=>simpa only[smul_mul_assoc] using V.smul_mem a hb
 have h (j i:ℕ) (hij:j+i≤n):u*z^j*s^i∈V:=by
  induction i generalizing j with
  | zero=>rw[pow_zero,mul_one];exact hh j (by omega)
  | succ i ih=>
   have h₁:=ih (j+1) (by omega)
   have h₂:=V.smul_mem c (ih j (by omega))
   convert V.sub_mem h₁ h₂ using 1
   unfold z
   rw[ht,Algebra.smul_def]
   ring
 simpa using h 0 r (by omega)
theorem t8H[Finite ι](σ:D →+* k)(τ:B →+* E)
  (hτ:∀a,τ (algebraMap D B a)=algebraMap k E (σ a))(c:k)
  (ht:τ (algebraMap (Polynomial D) B Polynomial.X)=s+algebraMap k E c)
  (f:ι→B)(hw:∀i j:ℕ,i+j≤l→j≤w→x^i*y^j∈span k (Set.range (τ ∘ f))):
  finrank k (ag9 k x y s l w 0 t)≤finrank D (span D (raw D f (t-1))):=by
 have h₁:Module.Finite D (span D (raw D f (t-1))):=t7U f _
 have h₂:Module.Finite k (span k (τ '' raw D f (t-1))):=
  Module.Finite.span_of_finite _ ((Set.finite_range _).image _)
 refine le_trans (Submodule.finrank_mono ?_) (agG σ τ hτ _)
 apply span_le.mpr
 rintro _ ⟨⟨⟨⟨i,j⟩,h⟩,r⟩,rfl⟩
 rw[stair_mem] at h
 exact uao τ c ht f (hw i j (by omega) (by omega)) (by dsimp;omega)
end ahk.Shift
end
end
section
/-! The full front can be used after an arbitrary basis change and removal of zero sections. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset Submodule MvPolynomial
open scoped Classical Polynomial
variable{k E B D A R:Type*} [Field k][Field E][Algebra k E][Field B][Field D]
  [Field A][Field R][Algebra D B][Algebra (Polynomial D) B][Algebra A E]
  {ι:Type*}{l w t:ℕ}{v:Fin 5→E}
def xy(i j:ℕ):Fin 4 →₀ ℕ:=Finsupp.single 0 i+Finsupp.single 1 j
theorem uaB(i j:ℕ):
  (monomial (xy i j) (1:A):MvPolynomial (Fin 4) A)=MvPolynomial.X 0^i*MvPolynomial.X 1^j:=by
 rw[xy,monomial_add_single]
 have h:(monomial (Finsupp.single 0 i) (1:A):MvPolynomial (Fin 4) A)=MvPolynomial.X 0^i:=by
  simpa using (monomial_add_single (s:=(0:Fin 4 →₀ ℕ)) (n:=0) (e:=i) (a:=(1:A)))
 rw[h]
theorem front[Algebra A k][IsScalarTower A k E]
  (z:Fin 4→E)(Q:Finset (MvPolynomial (Fin 4) A))
  (P:MvPolynomial (Fin 4) A→R)(g:R→B)
  (hg:g 0=0)(τ:B →+* E)
  (he:∀p,τ (g (P p))=aeval z p)
  (f:ι→B)
  (hr:∀x∈(Q.image P).filter (· ≠ 0), ∃i,f i=g x)
  (i j:ℕ)(hp:monomial (xy i j) (1:A)∈span A (Q:Set (MvPolynomial (Fin 4) A))):
  z 0^i*z 1^j∈span k (Set.range (τ ∘ f)):=by
 have h:aeval z (monomial (xy i j) (1:A))∈span k (Set.range (τ ∘ f)):=by
  refine uap (algebraMap A k) (aeval z).toRingHom ?_ ?_ hp
  · intro a
    rw[←IsScalarTower.algebraMap_apply]
    exact(aeval z).commutes a
  intro p hQ
  change aeval z p∈_
  rw[←he]
  by_cases h₀:P p=0
  · simp[h₀,hg]
  obtain⟨r,h⟩:=hr _ (mem_filter.mpr ⟨mem_image_of_mem P (show p∈Q from hQ),h₀⟩)
  apply subset_span
  exact⟨r,by simp[h]⟩
 simpa[uaB] using h
theorem uaA{C:Type*} [Field C][Algebra k C]
  [Infinite k][Finite ι]{u:Fin 5→ C}
  {F G:MvPolynomial (Fin 5) k}
  (hf₂:degreeOf 2 F=0)(hf₄:degreeOf 4 F=0)
  (hg₂:degreeOf 2 G=0)(hg₄:degreeOf 4 G=0)
  (hB:0<dQP F)(hd:0<dQP G)
  (ht:0<degreeOf 3 F)(hs:Transcendental k (v 3))
  (hC:aeval u F=0)(hE:aeval v F=0)(hc:law F u)
  (hG:plane G v)(hw:w≤l)
  (σ:D →+* k)(τ:B →+* E)
  (hτ:∀a,τ (algebraMap D B a)=algebraMap k E (σ a))(c:k)
  (hc':τ (algebraMap (Polynomial D) B Polynomial.X)=v 3+algebraMap k E c)
  (f:ι→B)(hfront:∀i j:ℕ,i+j≤l→j≤w →
   v 0^i*v 1^j∈span k (Set.range (τ ∘ f))):
  (w+1)*(2*l+2-w)*degreeOf 3 F≤2*(
   finrank D (span D (raw D f (degreeOf 3 F-1))) +
   ∑i∈range (w+1),ajE l w (dQP F) (degreeOf 3 F) (dQP G*extent k v) i):=by
 exact(aJ8 hf₂ hf₄ hg₂ hg₄ hB hd ht hs hC hE hc hG hw).trans
  (Nat.mul_le_mul_left _ (Nat.add_le_add_right (t8H σ τ hτ c hc' f hfront) _))
end ahk.Shift
end
end
section
/-! An exact upper bound for the Hilbert function of the projected plane curve. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset Submodule MvPolynomial
open scoped Classical Pointwise
variable{k E R:Type*} [Field k][Field E][Algebra k E][CommRing R][Algebra k R]
  {x y:R}{l w i j p q a b:ℕ}{G:MvPolynomial (Fin 5) k}{v:Fin 5→E}
local notation "Π₅" => MvPolynomial (Fin 5) k
def a6V(k:Type*)[Field k]{R:Type*} [CommRing R][Algebra k R]
  (x y:R)(l w:ℕ):Submodule k R:=
 span k (Set.range (fun z: ↥(aS6 l w 0)=>x^z.val.1*y^z.val.2))
instance board_finite (x y:R) (l w:ℕ):Module.Finite k (a6V k x y l w):=
 Module.Finite.span_of_finite k (Set.finite_range _)
theorem t7g(h:i+j≤l)(hj:j≤w):x^i*y^j∈a6V k x y l w:=
 subset_span ⟨⟨(i,j),stair_mem.mpr ⟨by omega,by omega⟩⟩,rfl⟩
theorem t7i:(1:R)∈a6V k x y l w:=by
 simpa using t7g (k:=k) (x:=x) (y:=y) (l:=l) (w:=w) (i:=0) (j:=0)
  (Nat.zero_le _) (Nat.zero_le _)
theorem t8M(h:l≤p)(h':w≤q):a6V k x y l w≤a6V k x y p q:=by
 apply span_le.mpr
 rintro _ ⟨⟨⟨i,j⟩,hm⟩,rfl⟩
 rw[stair_mem] at hm
 exact t7g (by dsimp;omega) (by dsimp;omega)
theorem t7h:
  a6V k x y l w*a6V k x y p q≤a6V k x y (l+p) (w+q):=by
 unfold a6V
 rw[span_mul_span]
 apply span_le.mpr
 rintro _ ⟨_,⟨⟨⟨i,j⟩,hm⟩,rfl⟩,_,⟨⟨⟨r,s⟩,hn⟩,rfl⟩,rfl⟩
 rw[stair_mem] at hm hn
 change x^i*y^j*(x^r*y^s)∈a6V k x y (l+p) (w+q)
 rw[mul_mul_mul_comm,←pow_add,←pow_add]
 exact t7g (by omega) (by omega)
theorem t8N(n:ℕ):
  (a6V k x y p q)^n≤a6V k x y (p*n) (q*n):=by
 induction n with
 | zero=>rw[pow_zero,Submodule.one_le];exact t7i
 | succ n ih=>
  rw[pow_succ,Nat.mul_succ,Nat.mul_succ]
  exact(mul_le.mpr fun _ ha _ hb=>mul_mem_mul (ih ha) hb).trans t7h
theorem t8P:finrank k (a6V k x y l w)≤(aS6 l w 0).card:=
 (t69 _).trans (Fintype.card_coe _).le
theorem t8L(h₂:degreeOf 2 G=0)(h₃:degreeOf 3 G=0)
  (h₄:degreeOf 4 G=0):
  G∈a6V k (MvPolynomial.X 0:Π₅) (MvPolynomial.X 1) (width G) (degreeOf 1 G):=by
 conv=>rhs;rw[G.as_sum]
 apply Submodule.sum_mem
 intro m hm
 have h₀:m=tip (m 0) (m 1) 0:=by
  have e₂:=degreeOf_le_iff.mp h₂.le m hm
  have e₃:=degreeOf_le_iff.mp h₃.le m hm
  have e₄:=degreeOf_le_iff.mp h₄.le m hm
  ext i
  fin_cases i<;>simp only[Fin.reduceFinMk,tip₀,tip₁,tip₂,tip₃,tip₄]<;>omega
 conv=>rhs;pattern monomial m _;arg 1;rw[h₀]
 rw[t5Y,pow_zero,mul_one]
 change algebraMap k Π₅ _*_∈_
 rw[←Algebra.smul_def]
 exact smul_mem _ _ (t7g (m9c G m hm) (degreeOf_le_iff.mp le_rfl _ hm))
theorem t8O(v:Fin 5→E)(l w:ℕ):
  (a6V k (MvPolynomial.X 0:Π₅) (MvPolynomial.X 1) l w).map (aeval v).toLinearMap =
   a6V k (v 0) (v 1) l w:=by
 unfold a6V
 rw[Submodule.map_span,←Set.range_comp]
 simp only[Function.comp_def,AlgHom.toLinearMap_apply,map_mul,map_pow,aeval_X]
theorem t8K(hg:G≠0)(h₂:degreeOf 2 G=0)(h₃:degreeOf 3 G=0)
  (h₄:degreeOf 4 G=0)(he:aeval v G=0)(l w:ℕ):
  finrank k (a6V k (v 0) (v 1) (width G+l) (degreeOf 1 G+w)) +
   (aS6 l w 0).card≤(aS6 (width G+l) (degreeOf 1 G+w) 0).card:=by
 let g:=(aeval v:Π₅ →ₐ[k] E).toLinearMap
 let A:=a6V k (MvPolynomial.X 0:Π₅) (MvPolynomial.X 1) (width G+l) (degreeOf 1 G+w)
 let r: ↥(aS6 l w 0)→(Fin 5 →₀ ℕ):=fun z=>tip z.val.1 z.val.2 0
 have hi:Function.Injective r:=by
  rintro ⟨⟨u,v⟩,h⟩ ⟨⟨a,b⟩,h'⟩ e
  simp[r] at e
  simp[e]
 have h₀:=((basisMonomials (Fin 5) k).linearIndependent.comp r hi).map'
  (LinearMap.mulLeft k G) (LinearMap.ker_eq_bot.mpr fun _ _ h=>mul_left_cancel₀ hg h)
 have h:Fintype.card ↥(aS6 l w 0)≤finrank k (A⊓LinearMap.ker g:Submodule k Π₅):=by
  apply t72 h₀
  rintro ⟨⟨a,b⟩,h⟩
  rw[stair_mem] at h
  simp only[Function.comp_apply,LinearMap.mulLeft_apply,coe_basisMonomials,r,
    t5Y,map_one,pow_zero,mul_one,one_mul]
  exact⟨t7h (mul_mem_mul (t8L h₂ h₃ h₄)
   (t7g (by omega) (by omega))),by simp[LinearMap.mem_ker,g,he]⟩
 rw[Fintype.card_coe] at h
 have heq:=dUF g A
 unfold g A at heq h
 rw[t8O] at heq
 exact(Nat.add_le_add_left h _).trans (heq.le.trans t8P)
theorem t7u(G:Π₅):degreeOf 1 G≤width G:=by
 refine degreeOf_le_iff.mpr fun d hd=> ?_
 exact(Nat.le_add_left _ _).trans (m9c _ _ hd)
def dWr(p q c:ℕ):=q*(c+2)+2*p*(q+c+1)
theorem t8S{p q c m:ℕ}(h:q≤p):
  (aS6 (p+(3*m+c)) (q+(m+c)) 0).card ≤
   (aS6 (3*m+c) (m+c) 0).card+(p+2*q)*m+dWr p q c:=by
 have ho:=t8R (l:=p+(3*m+c)) (w:=q+(m+c)) (by omega)
 have hi:=t8R (l:=3*m+c) (w:=m+c) (by omega)
 rw[show 2*(p+(3*m+c))+2-(q+(m+c))=5*m+c+2+(2*p-q) by omega] at ho
 rw[show 2*(3*m+c)+2-(m+c)=5*m+c+2 by omega] at hi
 have he:(q+(m+c)+1)*(5*m+c+2+(2*p-q))+(q+(m+c)+1)*q =
   (m+c+1)*(5*m+c+2)+2*(p+2*q)*m+dWr p q c+m*q:=by
  rw[←Nat.mul_add,add_assoc (5*m+c+2),Nat.sub_add_cancel (by omega)]
  unfold dWr
  ring
 rw[←ho,←hi,mul_assoc 2 (p+2*q)] at he
 have hq:m*q≤(q+(m+c)+1)*q:=Nat.mul_le_mul_right _ (by omega)
 omega
theorem t8Q(hg:G≠0)(h₂:degreeOf 2 G=0)(h₃:degreeOf 3 G=0)
  (h₄:degreeOf 4 G=0)(he:aeval v G=0)(c m:ℕ):
  finrank k (a6V k (v 0) (v 1) (3*m+c) (m+c)) ≤
   dQP G*m+dWr (width G) (degreeOf 1 G) c:=by
 have h:=(t8K hg h₂ h₃ h₄ he (3*m+c) (m+c)).trans (t8S (t7u G))
 have h':=Submodule.finrank_mono (t8M (k:=k) (x:=v 0) (y:=v 1)
  (Nat.le_add_left (3*m+c) (width G)) (Nat.le_add_left (m+c) (degreeOf 1 G)))
 unfold dQP
 omega
end ahk.Shift
end
end
section
/-! Common denominators for a fixed finite-dimensional background. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset Submodule
open scoped Classical Pointwise Polynomial
variable{k E:Type*} [Field k][Field E][Algebra k E]
  {x y s:E}{a b e l w i j:ℕ}{A B:Submodule k E}
def aQ9(k:Type*)[Field k]{E:Type*} [Field E][Algebra k E](s:E)(e:ℕ):=
 span k (Set.range fun i:Fin e=>s^i.val)
instance lane_finite (k:Type*) [Field k] {E:Type*} [Field E] [Algebra k E] (s:E) (e:ℕ):
  Module.Finite k (aQ9 k s e):=Module.Finite.span_of_finite k (Set.finite_range _)
theorem t7k(B:Submodule k E)[Module.Finite k B]:
  finrank k (B*aQ9 k s e)≤finrank k B*e:=by
 have hB:Module.Finite k (span k (B:Set E)):=by rw[span_eq];infer_instance
 obtain⟨b,_,hb,_⟩:=exists_fun_fin_finrank_span_eq k (B:Set E)
 have hb':=hb.trans (span_eq B)
 let f:=fun z:Fin (finrank k (span k (B:Set E)))×Fin e=>b z.1*s^z.2.val
 have h:B*aQ9 k s e≤ span k (Set.range f):=by
  conv=>lhs;rw[←hb',aQ9,span_mul_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact subset_span ⟨(i,j),rfl⟩
 have:Module.Finite k (span k (Set.range f)):=Module.Finite.span_of_finite k (Set.finite_range _)
 refine(Submodule.finrank_mono h).trans ((t69 f).trans ?_)
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact(congrArg (fun V:Submodule k E=>finrank k V*e) (span_eq B)).le
theorem t7e:
  a6V k x y a b*(a6V k x y l w*aQ9 k s e) ≤
   a6V k x y (a+l) (b+w)*aQ9 k s e:=by
 rw[←mul_assoc]
 exact mul_le.mpr fun _ h _ h'=>mul_mem_mul (t7h h) h'
theorem t7f{z:E}(hz:z∈IntermediateField.adjoin k ({x,y}:Set E)):
  ∃c:ℕ, ∃d:E,d≠0∧d∈a6V k x y c c∧d*z∈a6V k x y c c:=by
 induction hz using IntermediateField.adjoin_induction with
 | mem z h=>
  refine⟨1,1,one_ne_zero,t7i,?_⟩
  rw[one_mul]
  rcases h with hx|h
  · rw[hx]
    simpa using t7g (k:=k) (x:=x) (y:=y) (l:=1) (w:=1) (i:=1) (j:=0) le_rfl (by decide)
  rw[Set.mem_singleton_iff] at h
  rw[h]
  simpa using t7g (k:=k) (x:=x) (y:=y) (l:=1) (w:=1) (i:=0) (j:=1) le_rfl le_rfl
 | algebraMap a=>
  refine⟨0,1,one_ne_zero,t7i,?_⟩
  rw[one_mul,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ t7i
 | add r t _ _ hr ht=>
  obtain⟨i,d,hd,h₁,h₂⟩:=hr
  obtain⟨j,f,hf,h₃,h₄⟩:=ht
  refine⟨i+j,d*f,mul_ne_zero hd hf,t7h (mul_mem_mul h₁ h₃),?_⟩
  rw[show d*f*(r+t)=d*r*f+d*(f*t) by ring]
  exact add_mem (t7h (mul_mem_mul h₂ h₃)) (t7h (mul_mem_mul h₁ h₄))
 | inv r _ hr=>
  obtain⟨i,d,hd,h₁,h₂⟩:=hr
  by_cases h:r=0
  · exact⟨i,d,hd,h₁,by simp[h]⟩
  exact⟨i,d*r,mul_ne_zero hd h,h₂,by simpa[h]⟩
 | mul r t _ _ hr ht=>
  obtain⟨i,d,hd,h₁,h₂⟩:=hr
  obtain⟨j,f,hf,h₃,h₄⟩:=ht
  refine⟨i+j,d*f,mul_ne_zero hd hf,t7h (mul_mem_mul h₁ h₃),?_⟩
  rw[mul_mul_mul_comm]
  exact t7h (mul_mem_mul h₂ h₄)
theorem t7l{s z:E}(hs:IsAlgebraic k s)
  (hz:z∈Algebra.adjoin k ({s}:Set E)):
  z∈aQ9 k s (minpoly k s).natDegree:=by
 rw[Algebra.adjoin_singleton_eq_range_aeval] at hz
 obtain⟨q,rfl⟩:=hz
 apply PowerBasis.mem_span_pow'.mpr
 let f:=minpoly k s
 have h:IsIntegral k s:=hs.isIntegral
 refine⟨q %ₘ f,?_,?_⟩
 · rw[←Polynomial.degree_eq_natDegree (minpoly.ne_zero h)]
   exact Polynomial.degree_modByMonic_lt q (minpoly.monic h)
 have he:=congrArg (Polynomial.aeval s:(Polynomial k) →ₐ[k] E) (Polynomial.modByMonic_add_div q f)
 simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,f,map_add,map_mul,minpoly.aeval,zero_mul,add_zero] using he.symm
theorem t7j{z:E}(hz:z∈aQ9 (IntermediateField.adjoin k ({x,y}:Set E)) s e):
  ∃c:ℕ, ∃d:E,d≠0∧d∈a6V k x y c c ∧
   d*z∈a6V k x y c c*aQ9 k s e:=by
 unfold aQ9 at hz
 induction hz using Submodule.span_induction with
 | mem z h=>
  obtain⟨i,rfl⟩:=h
  exact⟨0,1,one_ne_zero,t7i,mul_mem_mul t7i (subset_span ⟨i,rfl⟩)⟩
 | zero=>exact⟨0,1,one_ne_zero,t7i,by simp⟩
 | add r t _ _ hr ht=>
  obtain⟨i,d,hd,h₁,h₂⟩:=hr
  obtain⟨j,f,hf,h₃,h₄⟩:=ht
  refine⟨i+j,d*f,mul_ne_zero hd hf,t7h (mul_mem_mul h₁ h₃),?_⟩
  rw[show d*f*(r+t)=f*(d*r)+d*(f*t) by ring]
  refine add_mem ?_ (t7e (mul_mem_mul h₁ h₄))
  rw[add_comm i j]
  exact t7e (mul_mem_mul h₃ h₂)
 | smul r t _ ht=>
  obtain⟨i,d,hd,h₁,h₂⟩:=t7f r.property
  obtain⟨j,f,hf,h₃,h₄⟩:=ht
  refine⟨i+j,d*f,mul_ne_zero hd hf,t7h (mul_mem_mul h₁ h₃),?_⟩
  change d*f*((r:E)*t)∈_
  rw[mul_mul_mul_comm]
  exact t7e (mul_mem_mul h₂ h₄)
end ahk.Shift
end
end
section
/-! Projected ranks grow at most at rate (deg + 2 vertical degree) times the extension degree. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset Submodule MvPolynomial
open scoped Classical Pointwise
variable{k E:Type*} [Field k][Field E][Algebra k E]
  {x y s:E}{e:ℕ}{A B:Submodule k E}
  {G:MvPolynomial (Fin 5) k}{v:Fin 5→E}
theorem t9J(S:Finset E)
  (hS:∀z∈S,z∈aQ9 (IntermediateField.adjoin k ({x,y}:Set E)) s e):
  ∃c:ℕ, ∃d:E,d≠0∧d∈a6V k x y c c ∧
   ∀z∈S,d*z∈a6V k x y c c*aQ9 k s e:=by
 induction S using Finset.induction_on with
 | empty=>exact⟨0,1,one_ne_zero,t7i,by simp⟩
 | @insert z S _ ih=>
  obtain⟨i,d,hd,h₁,h₂⟩:=t7j (hS _ (mem_insert_self z S))
  obtain⟨j,f,hf,h₃,h₄⟩:=ih (fun _ h=>hS _ (mem_insert_of_mem h))
  refine⟨i+j,d*f,mul_ne_zero hd hf,t7h (mul_mem_mul h₁ h₃),?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl|h
  · rw[mul_comm d f,mul_assoc,add_comm i j]
    exact t7e (mul_mem_mul h₃ h₂)
  rw[mul_assoc]
  exact t7e (mul_mem_mul h₁ (h₄ _ h))
theorem t9H(hA:A.FG)
  (h:∀z∈A,z∈aQ9 (IntermediateField.adjoin k ({x,y}:Set E)) s e):
  ∃c:ℕ, ∃d:E,d≠0∧ ∀z∈A,d*z∈a6V k x y c c*aQ9 k s e:=by
 obtain⟨S,rfl⟩:=hA
 obtain⟨c,d,hd,_,hS⟩:=t9J S (fun z hz=>h z (subset_span hz))
 refine⟨c,d,hd,?_⟩
 intro z hz
 induction hz using Submodule.span_induction with
 | mem a ha=>exact hS a ha
 | zero=>simp
 | add a b _ _ ha hb=>rw[mul_add];exact add_mem ha hb
 | smul r a _ ha=>rw[mul_smul_comm];exact smul_mem _ r ha
theorem t9I(hA:A.FG)
  (h:∀z∈A,z∈aQ9 (IntermediateField.adjoin k ({x,y}:Set E)) s e)
  (hB:B≤a6V k x y 3 1):
  ∃c:ℕ, ∀m:ℕ,finrank k (A*B^m)≤finrank k (a6V k x y (3*m+c) (m+c))*e:=by
 obtain⟨c,d,hd,hd'⟩:=t9H hA h
 refine⟨c,fun m=> ?_⟩
 let L:=LinearMap.mulLeft k d
 have hi:Function.Injective L:=fun _ _ h=>mul_left_cancel₀ hd h
 have hm:B^m≤a6V k x y (3*m) m:=by
  have ht:B^m≤(a6V k x y 3 1)^m:=by
   induction m with
   | zero=>simp
   | succ n ih=>
    rw[pow_succ,pow_succ]
    exact mul_le.mpr fun _ ha _ hb=>mul_mem_mul (ih ha) (hB hb)
  simpa using ht.trans (t8N m)
 let C:=a6V k x y (3*m+c) (m+c)
 have h₀:(A*B^m).map L≤C*aQ9 k s e:=by
  rintro _ ⟨z,hz,rfl⟩
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    change d*(u*v)∈_
    rw[mul_comm u v,mul_left_comm]
    exact t7e (mul_mem_mul (hm hv) (hd' _ hu))
  · intro u v hu hv
    rw[map_add]
    exact add_mem hu hv
 have:Module.Finite k (C*aQ9 k s e):=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance).mul
   (Module.Finite.iff_fg.mp inferInstance))
 rw[(Submodule.equivMapOfInjective L hi (A*B^m)).finrank_eq]
 exact(Submodule.finrank_mono h₀).trans (t7k C)
theorem t9K(hg:G≠0)(h₂:degreeOf 2 G=0)(h₃:degreeOf 3 G=0)
  (h₄:degreeOf 4 G=0)(he:aeval v G=0)
  (hs:IsAlgebraic (IntermediateField.adjoin k ({v 0,v 1}:Set E)) (v 3))
  (hA:A.FG)
  (h:∀z∈A,z∈Algebra.adjoin (IntermediateField.adjoin k ({v 0,v 1}:Set E)) ({v 3}:Set E))
  (hB:B≤a6V k (v 0) (v 1) 3 1):
  ∃c:ℕ, ∀m:ℕ,finrank k (A*B^m)≤dQP G*extent k v*m+c:=by
 obtain⟨c,hc⟩:=t9I (s:=v 3) (e:=extent k v) hA
  (fun z hz=>t7l hs (h z hz)) hB
 refine⟨dWr (width G) (degreeOf 1 G) c*extent k v,fun m=>(hc m).trans ?_⟩
 refine(Nat.mul_le_mul_right _ (t8Q hg h₂ h₃ h₄ he c m)).trans ?_
 exact le_of_eq (by ring)
end ahk.Shift
end
end
section
/-! Transport to the actual constant-field fiber, including the moving system.
The final span is definitionally ConstFiber.shiftSpace of the displayed family. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial ahk.avW ahk.Geo
open dRo.dTh (bdH gdz)
open bd8.dTf (dTg gfj)
open a6I.aae
open a6C (L)
open ge2 ge3 ge0 gfs gfh
open geU (gft)
open scoped Classical Polynomial
variable{E:Type} [Field E][Algebra Ω E][Algebra dVZ E][IsScalarTower dVZ Ω E]
  [Algebra gdz E][IsScalarTower dVZ gdz E]
  {y:Fin 3→E}{n t l w:ℕ}{Q:Finset bdH}
def ayS(hc:Witness (curve y) n):m6a hc →+* E:=
 (avW.inclusion y).toRingHom.comp (m6R hc).toRingHom
def baseChange:RatFunc L →+* Ω:=(algebraMap dVZ Ω).comp
  gft.symm.toRingHom
theorem t8E(hc:Witness (curve y) n)(d:RatFunc L):
  ayS hc (algebraMap (RatFunc L) (m6a hc) d) =
   algebraMap Ω E (baseChange d):=by
 obtain⟨a,rfl⟩:=gft.surjective d
 change avW.inclusion y (m6R hc (algebraMap (RatFunc L) (m6a hc) (gft a)))=_
 rw[m6S,AlgHom.commutes,←IsScalarTower.algebraMap_apply]
 simp[baseChange,←IsScalarTower.algebraMap_apply]
theorem t8D(hc:Witness (curve y) n)(p:bdH):
  ayS hc (gfC hc p)=aeval (coords y) p:=by
 let τ:=toFX L (ge1 (curve y) hc)
 change avW.inclusion y (ge1.ringEquivQuot (curve y) hc
  (τ.symm (τ (ge1.gfI (curve y) hc p))))=_
 rw[RingEquiv.symm_apply_apply]
 exact avW.eval y p
theorem t8F(hc:Witness (curve y) n):
  ayS hc (algebraMap (Polynomial (RatFunc L)) (m6a hc) Polynomial.X)=avW.seed E:=by
 rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (m6a hc)]
 change ayS hc (algebraMap (RatFunc (RatFunc L)) (m6a hc) RatFunc.X)=_
 rw[←gfD hc,t8D,aeval_X]
 rfl
def sections(hc:Witness (curve y) n)(Q:Finset bdH):
  ↥(agu hc Q)→m6a hc:=fun p=>toFX L (ge1 (curve y) hc) p.val
theorem t8I(hc:Witness (curve y) n)(W:aj0)(hg:W.gdG Q)
  {i j:ℕ}(hm:xy i j∈W.support):
  y 0^i*y 1^j∈span Ω (Set.range (ayS hc ∘ sections hc Q)):=by
 apply front (coords y) Q (ge1.gfI (curve y) hc)
  (toFX L (ge1 (curve y) hc)) (map_zero _) (ayS hc) (t8D hc) _
 · exact fun x hx=>⟨⟨x,hx⟩,rfl⟩
 rw[show span dVZ (Q:Set bdH)=_ from hg]
 exact subset_span (W.r5X hm)
theorem t8J(hc:Witness (curve y) n)(W:aj0)(hg:W.gdG Q)
  (hm:∀i j,i+j≤l→j≤w→xy i j∈W.support){s:E}{c:Ω}
  (hs:avW.seed E=s+algebraMap Ω E c)(t:ℕ):
  finrank Ω (ag9 Ω (y 0) (y 1) s l w 0 t) ≤
   finrank (RatFunc L) (span (RatFunc L) (raw (RatFunc L) (sections hc Q) (t-1))):=
 t8H baseChange (ayS hc) (t8E hc) c ((t8F hc).trans hs)
  (sections hc Q) (fun i j hi hj=>t8I hc W hg (hm i j hi hj))
theorem t8G{s:dTg}(hp:1≤ s.1)(hl:l≤ s.1)
  (hw:w≤ s.2.1)(hw':w≤ s.2.2.2)(i j:ℕ)(hi:i+j≤l)(hj:j≤w):
  xy i j∈(aj0.jet s hp).support:=by
 simp[aj0.jet,gfj,xy,Finsupp.single_apply]
 omega
end ahk.Shift
end
end
