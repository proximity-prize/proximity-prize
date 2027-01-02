-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc012
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
section
section
/-! The actual grid yields a deterministic separator. Every 159810
distinct hits of one decoder include over 26635 misses of any other. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
structure Sites(f:Family) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 aaR:T⊆f.aaR
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,102333≤c.card →
  awY V≤P⊔axK F c⊔afE (u z) 1*awY V
 axZ:∀z∈T,∀i∈f.akR z,F i∈P⊔afE (u z) 1*awY V
 point:∀z∈T,∃l U,U≤V ∧
  awN P (afE (u z) 1) (afE (u z) 1*awY V^(l+1)) (awY U*awY V^l)
theorem Family.ayg(hz:z∈f.aaR)(hy:y∈f.aaR)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.akt z)(he:b.card=159810):
  26635≤(b ∩ f.akR y).card:=by
 have hu:b ∩ f.akt y⊆f.akt z ∩ f.akt y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.ayl hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.akt y)
 rw[Family.akR,←sdiff_eq_inter_compl]
 omega
theorem Family.ax8(f:Family)(z:K)(c:Finset I)(hc:c⊆f.akt z)
  (hs:(f.akt z).card<c.card+159810):102333≤(c ∪ f.akR z).card:=by
 have hd:Disjoint c (f.akt z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[Family.akR,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega
theorem Sites.separate(h:Sites f P V T u F):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→anO P (awY V^n) (V^n) T u t:=by
 apply awM.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=159810:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=26635:=⟨_,rfl⟩
 refine⟨l,U,axn F (f.akt z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact axq h.entry (f.akt z) n
 · rw[←hn]
   exact axo (n:=n) (s:=f.akt z) h.entry fun c hc hs=>
    axg (h.generate z hz _ (f.ax8 _ _ hc (by rwa[←hn]))) (h.axZ z hz)
 · intro y hy h'
   rw[←hn,←ht,aoi,anC]
   exact axr (n:=n) (s:=f.akt z) (t:=t) h.entry (h.axZ y hy)
    (fun b hb he=>by
     rw[ht]
     exact Family.ayg (h.aaR hz) (h.aaR hy) h' b hb (he.trans hn))
end aaa
end
end
section
/-! A triangular reduction for homogeneous ideal products. If a
smaller coefficient ideal already works, the next coefficient can be
added one row at a time using a bounded number of extra factors. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}
def axO(J C A Z₀:Ideal R):Prop:= ∃r:ℕ,A^(r+1)*Z₀≤C*J^r
theorem axO.mono(h:axO J C A Z₀)(hF:F≤Z₀):axO J C A F:=by
 obtain⟨r,hr⟩:=h
 exact⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩
theorem ax7(hA:A≤J)(hB:B≤J)(hZ:A*Z₀≤C⊔B*Z₀⊔J*F)
  (hF:A^(n+1)*F≤C*J^n)(m:ℕ):
  A^(n+1+m)*Z₀≤C*J^(n+m)⊔B^m*(A^(n+1)*Z₀):=by
 induction m with
 | zero=>simp
 | succ m ih=>
  have hv:A^(n+1+m.succ)*Z₀=(A^(n+1+m))*(A*Z₀):=by
   rw[show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
  rw[hv]
  have hh:=Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
  have h1:A^(n+1+m)≤J^(n+m.succ):=by
   rw[show n+1+m=n+m.succ by omega]
   exact Ideal.pow_right_mono hA _
  refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
   ?_) ?_)
  · have h':=Ideal.mul_mono (le_refl B) ih
    rw[Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
    rw[show n+m.succ=n+m+1 by omega,pow_succ' J]
    exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
  · rw[pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
    have ht:=Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
    rw[mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
    have hu:=Ideal.mul_mono (le_refl J) ht
    rw[mul_left_comm J C,←pow_succ'] at hu
    exact hu.trans le_sup_left
theorem axO.add(hA:A≤J)(hB:B≤J)(hZ:A*Z₀≤C⊔B*Z₀⊔J*F)
  (hF:axO J C A F)(hb:axO J C B Z₀):axO J C A Z₀:=by
 obtain⟨n,hn⟩:=hF
 obtain⟨m,hm⟩:=hb
 refine⟨n+(m+1),?_⟩
 rw[show n+(m+1)+1=n+1+(m+1) by omega]
 refine(ax7 hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
 have hh:=Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
 rw[mul_assoc,mul_comm Z₀,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
 exact hh
end aaa
end
end
section
/-! Each successive coefficient may be eliminated modulo the lower
ones. Repack a whole block of rows as a single homogeneous condition. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}
theorem axO.zero(J C A:Ideal R):axO J C A ⊥ :=
 ⟨0,by simp⟩
theorem axO.bot(J C Z₀:Ideal R):axO J C ⊥ Z₀:=
 ⟨0,by simp⟩
theorem axO.row(hA:A≤J)(h:A*Z₀≤C⊔J*F)(hF:axO J C A F):
  axO J C A Z₀:=
 axO.add hA (bot_le:(⊥ : Ideal R)≤J) (by simpa using h) hF (axO.bot ..)
theorem axO.ayk(hA:A≤J)(hB:B≤J)
  (h:A*Z₀≤C⊔B*Z₀)(hb:axO J C B Z₀):axO J C A Z₀:=
 axO.add hA hB (by simpa using h) (axO.zero ..) hb
theorem axO.fold(hA:A≤J)(hB:B≤J)
  (h:axO J (C⊔B*Z₀) A Z₀)(hb:axO J C B Z₀):axO J C A Z₀:=by
 obtain⟨r,hr⟩:=h
 have hA':A^(r+1)≤J^(r+1):=Ideal.pow_right_mono hA _
 have hB':B*J^r≤J^(r+1):=by rw[pow_succ'];exact Ideal.mul_mono hB le_rfl
 have hb':axO (J^(r+1)) (C*J^r) (B*J^r) Z₀:=by
  obtain⟨n,hn⟩:=hb
  refine⟨n,?_⟩
  rw[mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
  have hh:=Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
  rw[mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
   simp[mul_add,add_mul,add_comm,add_left_comm]] at hh
  exact hh
 rw[Ideal.sup_mul,mul_right_comm B] at hr
 obtain⟨n,hn⟩:=axO.ayk hA' hB' hr hb'
 rw[←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
 refine⟨r+(r+1)*n,?_⟩
 rw[show r+(r+1)*n+1=(r+1)*(n+1) by rw[mul_add,mul_one];omega]
 exact hn
end aaa
end
end
section
/-! A low vanishing convolution supplies a triangular system of
relations on each chart selected by the first nonzero coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}
def rows(q:ℕ→R)(n:ℕ):=Ideal.span (q '' (Set.Iio n))
theorem ayz(q:ℕ→R)(hi:i<n):q i∈rows q n:=
 Ideal.subset_span ⟨i,hi,rfl⟩
theorem ayC(hh:∀i,h i∈D)(n:ℕ):rows h n≤D:=by
 apply Ideal.span_le.mpr
 rintro _ ⟨i,_,rfl⟩
 exact hh i
theorem ayD(q:ℕ→R):rows q 0= ⊥ := by
 simp[rows]
def convolution(q h:ℕ→R)(n:ℕ):= ∑i∈range (n+1),q i*h (n-i)
theorem edge(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hc:convolution q h (i+j)∈C):
  q i*h j∈C⊔rows q i*D⊔J*rows h j:=by
 let A:=C⊔rows q i*D⊔J*rows h j
 have hs: ∑a∈(range (i+j+1)).erase i,q a*h (i+j-a)∈A:=by
  apply Submodule.sum_mem
  intro a ha
  obtain⟨hne,ha⟩:=mem_erase.mp ha
  have hm:=mem_range.mp ha
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
     (ayz q hl) (hh _)))
  · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (ayz h (by omega)))
 have hu:convolution q h (i+j)∈A:=Ideal.mem_sup_left (Ideal.mem_sup_left hc)
 rw[convolution,←sum_erase_add _ _ (show i∈range (i+j+1) from mem_range.mpr (by omega)),
  Nat.add_sub_cancel_left] at hu
 exact(add_mem_cancel_left hs).mp hu
theorem ayA(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hc:convolution q h (i+j)∈C):
  rows q (i+1)*rows h (j+1)≤C⊔rows q i*D⊔J*rows h j:=by
 change Submodule.span R (q '' (Set.Iio _))*Submodule.span R (h '' (Set.Iio _))≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
 change a< i+1 at ha
 change b<j+1 at hb
 by_cases h1:a=i
 · subst a
   by_cases h2:b=j
   · subst b
     exact edge hq hh hc
   · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (ayz h (by omega)))
 · exact Ideal.mem_sup_left (Ideal.mem_sup_right
    (Ideal.mul_mem_mul (ayz q (by omega)) (hh _)))
end aaa
end
end
section
/-! The low convolution controls a power of the entire coefficient
ideal, even at a base point of the projective presentation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}
theorem axO.extend(hA:A≤J)(hD:D≤Z₀⊔F)(hF:J*F≤C)
  (h:axO J C A Z₀):axO J C A D:=by
 obtain⟨r,hr⟩:=h
 refine⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
 rw[Ideal.mul_sup]
 refine sup_le hr ?_
 have hh:=Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
 rw[pow_succ' J,mul_right_comm J] at hh
 exact hh.trans (Ideal.mul_mono hF le_rfl)
theorem ayB(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hd:D≤rows h m⊔F)(hf:J*F≤C)
  (hc:∀i<n,∀j<m,convolution q h (i+j)∈C):
  axO J C (rows q n) D:=by
 induction n with
 | zero=>rw[ayD];exact axO.bot ..
 | succ n ih=>
  have hN:=ih (fun i hi=>hc i (by omega))
  apply axO.fold (ayC hq _) (ayC hq _) _ hN
  apply axO.extend (ayC hq _) hd (hf.trans le_sup_left)
  suffices ∀j≤ m,axO J (C⊔rows q n*D) (rows q (n+1)) (rows h j)
    from this m le_rfl
  intro j hj
  induction j with
  | zero=>rw[ayD];exact axO.zero ..
  | succ j ih=>
   exact axO.row (ayC hq _) (ayA hq hh (hc _ (by omega) _ hj))
    (ih (by omega))
end aaa
end
end
section
/-! Closing the first-order generation argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{Q H:ℕ→MvPolynomial σ E}
theorem axW(hq:∀i,Q i∈J)(hh:∀i,H i∈D)
  (hd:D≤rows H 4⊔(P⊔D^2))(hj:J≤P⊔rows Q n⊔D*J)
  (hi:I≤P⊔D*J)
  (hc:∀i<n,∀j<4,convolution Q H (i+j)∈P⊔I⊔D^2*J):
  ∃l:ℕ,awN P D (D*J^(l+1)) (I*J^l):=by
 have hf:J*(P⊔D^2)≤P⊔I⊔D^2*J:=by
  rw[Ideal.mul_sup,mul_comm J (D^2)]
  exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
 obtain⟨l,hl⟩:=ayB hq hh hd hf hc
 have hgen:awN P D J (rows Q n):=
  ⟨hj,(ayC hq _).trans le_sup_right⟩
 have he:=(hgen.pow (l+1)).left D
 rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
  mul_assoc D,mul_comm _ D] at hl
 refine⟨l,?_,?_⟩
 · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
   exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
 · have hv:=awP hi (J^l)
   rw[mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
   exact hv
end aaa
end
end
section
/-! Point evaluations at field scalars generate the coefficient space
of polynomials even when the coefficients belong to a larger ring. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
theorem ax2(h:∀i,p.coeff i∈V)(c:E):
  eval (MvPolynomial.C c) p∈V:=by
 rw[eval_eq_sum_range]
 apply Submodule.sum_mem
 intro j _
 rw[←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
 exact V.smul_mem _ (h _)
theorem ax1(h:∀i,p.coeff i∈J)(c:E):
  eval (MvPolynomial.C c) p∈J:=by
 rw[eval_eq_sum_range]
 exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ (h _)
theorem ax0{κ:Type}{a:κ→E}{s:Finset κ}
  (ha:Function.Injective a)(hs:p.natDegree<s.card)(i:ℕ):
  p.coeff i∈axK (fun j=>eval (MvPolynomial.C (a j)) p) s:=by
 let W:=(axK (fun j=>eval (MvPolynomial.C (a j)) p) s).restrictScalars E
 change p.coeff i∈W
 by_contra hi
 obtain⟨L,hL,hL'⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
 let Q:=ofFn s.card (fun j=>L (p.coeff j))
 have hQ:Q.natDegree<s.card:=ofFn_natDegree_lt (by omega) _
 have hco (j:ℕ) (hj:j<s.card):Q.coeff j=L (p.coeff j):=
  ofFn_coeff_eq_val_of_lt _ hj
 have hv (j:κ) (hj:j∈s):eval (a j) Q=0:=by
  have hx:eval (MvPolynomial.C (a j)) p∈W:=Ideal.subset_span ⟨j,hj,rfl⟩
  have he:L (eval (MvPolynomial.C (a j)) p)=0:=by
   rw[←Submodule.mem_bot (R:=E),←hL']
   exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
  rw[eval_eq_sum_range' hs,map_sum] at he
  rw[eval_eq_sum_range' hQ,←he]
  apply sum_congr rfl
  intro l hl
  rw[hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
   ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
 have hne:Q≠0:=by
  intro he
  apply hL
  have hi':i<s.card:=by
   by_contra! h
   exact hL (by rw[coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
  rw[←hco i hi',he,coeff_zero]
 exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)
theorem axX{R:Type} [CommRing R](P Q:Polynomial R)(i:ℕ):
  (P*Q).coeff i=convolution P.coeff Q.coeff i:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rfl
end aaa
end
end
section
/-! Linear homogeneous coordinate forms of a numerator and denominator,
and of their error relative to a fixed decoder. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
def ayn(p q:Polynomial (MvPolynomial σ E)):=
 Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)
def ayG(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):=
 p-q*w.map MvPolynomial.C
def ahN(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):=
 Submodule.span E (Set.range (ayG p q w).coeff)
theorem ayp(p q:Polynomial (MvPolynomial σ E))(i:ℕ):
  p.coeff i∈ayn p q:=Submodule.subset_span (Or.inl ⟨i,rfl⟩)
theorem ayr(p q:Polynomial (MvPolynomial σ E))(i:ℕ):
  q.coeff i∈ayn p q:=Submodule.subset_span (Or.inr ⟨i,rfl⟩)
theorem ayH(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E)(i:ℕ):
  (ayG p q w).coeff i∈ayn p q:=by
 rw[ayG,coeff_sub,coeff_mul]
 apply sub_mem (ayp _ _ _)
 apply Submodule.sum_mem
 intro a _
 rw[coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
 exact(ayn p q).smul_mem _ (ayr _ _ _)
theorem ayI(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):
  ahN p q w≤ayn p q:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact ayH p q w i
theorem aym{w:Polynomial E}:
  awY (ahN p q w)≤J↔ ∀i,(ayG p q w).coeff i∈J:=by
 rw[ahN,aw5,Ideal.span_le,Set.range_subset_iff]
 rfl
theorem ayo(hp:∀i,(ayG p q w).coeff i∈J)
  (hq:∀i,q.coeff i∈A):awY (ayn p q)≤J⊔A:=by
 rw[ayn,aw5,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
 refine⟨fun i=> ?_,fun i=>Ideal.mem_sup_right (hq i)⟩
 refine Submodule.mem_sup.mpr ⟨_,hp i,(q*w.map MvPolynomial.C).coeff i,?_,?_⟩
 · rw[coeff_mul]
   exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ (hq _)
 · rw[ayG,coeff_sub,sub_add_cancel]
theorem ayq(hp:∀i,(ayG p q w).coeff i∈P⊔D*awY (ayn p q))
  (hq:∀i,q.coeff i∈A):awY (ayn p q)≤P⊔A⊔D*awY (ayn p q):=by
 rw[sup_right_comm]
 exact ayo hp hq
end aaa
end
end
section
/-! A common denominator clears the full convolution. At a regular
sample the denominator is a unit to first order relative to any ideal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
structure axQ(P:Ideal (MvPolynomial σ E)) (x:σ→E)
  (p q:Polynomial (MvPolynomial σ E))(w:Polynomial E)
  (L:MvPolynomial σ E)(H:ℕ→MvPolynomial σ E)(n:ℕ):Prop where
 small:q.natDegree≤102332
 bound:(ayG p q w).natDegree<n
 long:102336≤n
 akE:MvPolynomial.eval x L≠0
 acv:∀i,H i∈afE x 1
 cover:afE x 1≤rows H 4⊔(P⊔(afE x 1)^2)
 clear:∀i<n,L*(ayG p q w).coeff i-convolution q.coeff H i∈P
theorem axS(hL:MvPolynomial.eval x L≠0)
  (hg:g∈J)(he:L*g∈P⊔afE x 1*J):
  g∈P⊔afE x 1*J:=by
 let c:MvPolynomial σ E:=MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
 have hc:1-c*L∈afE x 1:=by
  rw[afF,MvPolynomial.aeval_eq_eval]
  simp[c,hL]
 have hh:=add_mem (Ideal.mul_mem_left _ c he)
  (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
 rwa[sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh
section
variable(h:axQ P x p q w L H n)
include h
theorem axQ.inside(i:ℕ):
  (ayG p q w).coeff i∈P⊔afE x 1*awY (ayn p q):=by
 by_cases hi:i<n
 · apply axS h.akE (aw1 (ayH p q w i))
   have hc:convolution q.coeff H i∈afE x 1*awY (ayn p q):=by
    rw[mul_comm]
    exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_mul
     (aw1 (ayr p q j)) (h.acv _)
   exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
 rw[coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
 exact zero_mem _
theorem axQ.point:
  ∃l U,U≤ayn p q∧awN P (afE x 1)
   (afE x 1*awY (ayn p q)^(l+1)) (awY U*awY (ayn p q)^l):=by
 have hr (i:ℕ):q.coeff i∈rows q.coeff 102333:=by
  by_cases hi:i<102333
  · exact ayz _ hi
  rw[coeff_eq_zero_of_natDegree_lt (by have:=h.small;omega)]
  exact zero_mem _
 have hh:=ayq h.inside hr
 obtain⟨l,hl⟩:=axW (fun i=>aw1 (ayr p q i))
  h.acv h.cover hh (aym.mpr h.inside)
  (fun i hi j hj=>by
   have ht:i+j<n:=by have:=h.long;omega
   apply Ideal.mem_sup_left
   have hm:(ayG p q w).coeff (i+j)∈awY (ahN p q w):=
    aw1 (Submodule.subset_span ⟨_,rfl⟩)
   have he:L*(ayG p q w).coeff (i+j)-(L*(ayG p q w).coeff (i+j)-convolution q.coeff H (i+j))∈P⊔awY (ahN p q w):=sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
    (Ideal.mem_sup_left (h.clear _ ht))
   rwa[sub_sub_cancel] at he)
 exact⟨l,_,ayI p q w,hl⟩
end
variable{ρ:K →+* E}{v:E}
def ax3(ρ:K →+* E)(v:E)(q:Polynomial (MvPolynomial σ E))(i:I):=
 eval (MvPolynomial.C (ak0 ρ v i)) q
theorem aye
  (h:axQ P x p q (translate ρ v (f.g z)) L H n)
  (i:I)(hi:i∈f.akR z)
  (hc:ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  ax3 ρ v q i∈P⊔afE x 1*awY (ayn p q):=by
 let a:=ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
 have ha:a≠0:=sub_ne_zero.mpr fun h'=>
  f.ayh.mp hi (ρ.injective h'.symm)
 have he:=ax1 h.inside (ak0 ρ v i)
 rw[ayG,eval_sub,eval_mul,eval_map_apply,ak0,al3] at he
 have hh:ax3 ρ v q i*MvPolynomial.C a∈P⊔afE x 1*awY (ayn p q):=by
  have ht:=sub_mem he (Ideal.mem_sup_left hc)
  simp only[ax3,ak0] at ht ⊢
  unfold a
  rw[map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
  rwa[sub_sub_sub_cancel_left] at ht
 have hu:=Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem ayf(ht:T⊆f.aaR)
  (hh:∀z∈T,∃L H,axQ P (u z) p q (translate ρ v (f.g z)) L H n)
  (hc:∀i,ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  Sites f P (ayn p q) T u (ax3 ρ v q):=by
 refine⟨ht,fun i=>ax2 (ayr p q) _,?_,?_,?_⟩
 · intro z hz c hc
   obtain⟨L,H,h⟩:=hh z hz
   have hd:q.natDegree<c.card:=lt_of_le_of_lt h.small hc
   exact ayq h.inside (ax0 (ak1 ρ v) hd)
 · intro z hz i hi
   obtain⟨L,H,h⟩:=hh z hz
   exact aye h i hi (hc i)
 · intro z hz
   obtain⟨L,H,h⟩:=hh z hz
   exact h.point
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:aeH E σ}{d:Derivation ℤ E E}
def ayv(M:aeH E σ)(d:Derivation ℤ E E)(w:Polynomial E)
  (n i:ℕ):MvPolynomial σ E:=
 if i<n then M.D^(n-i)*M.flow d i-M.D^n*MvPolynomial.C (w.coeff i) else 0
theorem ayx(hw:∀i<n,
  MvPolynomial.eval x (M.flow d i)=(MvPolynomial.eval x M.D)^i*w.coeff i)
  (i:ℕ):ayv M d w n i∈afE x 1:=by
 unfold ayv
 split_ifs with hi
 · rw[afF,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
    MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
 · exact zero_mem _
theorem ayw(hd:π M.D≠0)(w:Polynomial E)
  (i:ℕ)(hi:i<n):
  π (ayv M d w n i)=(π M.D)^n *
   ((anG π M.D (M.flow d) n).coeff i-π (MvPolynomial.C (w.coeff i))):=by
 rw[ayv,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
  anH hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]
theorem axT(hd:π M.D≠0)(w:Polynomial E)(i:ℕ)(hi:i<n)
  (h:π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i):
  M.D^n*(ayG p q w).coeff i -
   convolution q.coeff (ayv M d w n) i∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,ayG,coeff_sub,map_sub,h,
  axX,axX,convolution,convolution,convolution,map_sum,map_sum,
  ←sum_sub_distrib,mul_sum]
 apply sum_congr rfl
 intro j hj
 rw[map_mul,map_mul,ayw hd w _ (by omega:i-j<n),coeff_map,coeff_map]
 ring
structure axN(P:Ideal (MvPolynomial σ E)) (x:σ→E)
  (M:aeH E σ)(d:Derivation ℤ E E)(w:Polynomial E)(n:ℕ):Prop where
 amB:afE x 1≤rows (ayv M d w n) 4⊔(P⊔(afE x 1)^2)
theorem axR(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:axN (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤234368)(hq:q.natDegree≤102332)(hw':w.natDegree≤131961)
  (hn:234441<n):
  axQ (RingHom.ker π) x p q w (M.D^n) (ayv M d w n) n:=by
 refine⟨hq,?_,by omega,?_,ayx hw,hc.amB,fun i hi=>
  axT hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤131961:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end aaa
end
end
section
/-! The lower Taylor errors generate the coordinate differences in
the first infinitesimal neighbourhood, with one common clearing factor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{δ:Derivation ℤ G G}{a₀:Fin 4}
theorem Orbit.ayy(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(i:ℕ)(hi:i<n):
  δ^[i] (π (MvPolynomial.X M.value)) =
   (i.factorial:G)*(anG π M.D (M.flow d) n).coeff i:=by
 induction i with
 | zero=>
  rw[Function.iterate_zero_apply,coeff_zero_eq_eval_zero,anI _ _ _ hi,
   aeH.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
 | succ i ih=>
  have hh:=atE.auO.mp (h.horizontal hc) i (by omega)
  rw[Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
   Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  ring
theorem Orbit.ayj(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hi:a₀.val<n)
  (ho:π (MvPolynomial.X a₀)=δ^[a₀.val] (π (MvPolynomial.X M.value)))
  (hx:x∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hu:MvPolynomial.eval x M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i):
  offset x a₀∈rows (ayv M d w n) 4⊔(RingHom.ker π⊔(afE x 1)^2):=by
 let c:=MvPolynomial.C (σ:=Fin 4) (a₀.val.factorial:E)
 let p:=M.D^n*MvPolynomial.X a₀-c*(M.D^(n-a₀.val)*M.flow d a₀.val)
 have hp:p∈RingHom.ker π:=by
  have he:π c=(a₀.val.factorial:G):=by
   unfold c
   rw[map_natCast,map_natCast]
  rw[RingHom.mem_ker]
  unfold p
  rw[map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
   anH h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
   ←pow_add,Nat.sub_add_cancel hi.le,ho,h.ayy hc _ hi,sub_eq_zero]
  ring
 have hv:MvPolynomial.eval x p=0:=by
  rw[←MvPolynomial.aeval_eq_eval];exact hx p hp
 have he:x a₀=(a₀.val.factorial:E)*w.coeff a₀.val:=by
  unfold p c at hv
  rw[map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
   MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
   ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
 rw[←sup_assoc,sq]
 apply axS (L:=M.D^n) (by rw[map_pow];exact pow_ne_zero _ hu) (apq _ _)
 apply Ideal.mem_sup_left
 rw[show M.D^n*offset x a₀=c*ayv M d w n a₀.val+p by
  unfold offset p c;rw[ayv,ite_eq_left hi,he,map_mul];ring]
 exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (ayz _ a₀.isLt)))
  (Ideal.mem_sup_right hp)
def afX(π:MvPolynomial (Fin 4) E →+* G)(M:aeH E (Fin 4))
  (δ:Derivation ℤ G G)(x:Fin 4→E):Prop:=
 ∀A:Ideal (MvPolynomial (Fin 4) E),RingHom.ker π≤A→(afE x 1)^2≤A →
  (∀i:Fin 4,π (MvPolynomial.X i)=δ^[i.val] (π (MvPolynomial.X M.value)) →
   offset x i∈A)→afE x 1≤A
theorem Orbit.covers(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hn:4≤n)
  (hx:x∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hu:MvPolynomial.eval x M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hs:afX π M δ x):axN (RingHom.ker π) x M d w n:=
 ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
  (fun i hi=>h.ayj hc (i.isLt.trans_le hn) hi hx hu hw)⟩
end aaa
end
end
section
/-! Degree-preserving polynomial lifts with a single common denominator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
theorem Fractions.finite_set(h:Fractions π)(s:Finset G):
  ∃c:G,c≠0∧ ∀a∈s,∃p,π p=c*a:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,by simp⟩
 | @insert a s ha ih=>
  obtain⟨c,hc,hs⟩:=ih
  obtain⟨p,q,hq,hp⟩:=h a
  obtain⟨e,b,hb,he⟩:=h c
  refine⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact⟨e*p,by rw[map_mul,he,hp];ring⟩
  obtain⟨r,hr⟩:=hs x hx
  exact⟨b*r*q,by rw[map_mul,map_mul,hr];ring⟩
theorem ax9(h:∀a∈A₀.support.image A₀.coeff, ∃p,π p=c₀*a):
  ∃p:Polynomial (MvPolynomial (Fin 4) E),p.natDegree≤A₀.natDegree ∧
   p.map π=C c₀*A₀:=by
 choose! q hq using h
 let p:= ∑i∈A₀.support,monomial i (q (A₀.coeff i))
 refine⟨p,?_,?_⟩
 · unfold p
   apply natDegree_sum_le_of_forall_le
   exact fun i hi=>(natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
 ext i
 rw[coeff_map,coeff_C_mul]
 unfold p
 rw[finsetSum_coeff]
 by_cases hi:i∈A₀.support
 · rw[sum_eq_single_of_mem i hi]
   · rw[coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
   · exact fun j _ hj=>by rw[coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
 · rw[sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
   intro j hj
   rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he:j=i=>hi (he ▸ hj))]
structure axP(π:MvPolynomial (Fin 4) E →+* G)
  (p q:Polynomial (MvPolynomial (Fin 4) E))(A B:Polynomial G)(c:G):Prop where
 unit:c≠0
 left:p.map π=C c*A
 right:q.map π=C c*B
 ayt:p.natDegree≤A.natDegree
 ayu:q.natDegree≤B.natDegree
theorem Fractions.ayd(h:Fractions π)(A B:Polynomial G):
  ∃p q c,axP π p q A B c:=by
 obtain⟨c,hc,he⟩:=h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
 obtain⟨p,hp,hp'⟩:=ax9 (A₀:=A) (fun _ hx=>he _ (mem_union_left _ hx))
 obtain⟨q,hq,hq'⟩:=ax9 (A₀:=B) (fun _ hx=>he _ (mem_union_right _ hx))
 exact⟨p,q,c,hc,hp',hq',hp,hq⟩
namespace afV
variable(r:afV π b ρ v M d n s)
def tp:=taylor (af4 π v) r.num
def tq:=taylor (af4 π v) r.den
theorem ayE:
  Polynomial.X^n∣r.tp-r.tq*anG π M.D (M.flow d) n:=by
 let U:=anG π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair.A+row π ρ v U b.R b.S*r.pair.B):=by
  simp only[tp,tq,num,den,Duo.akS,Duo.akT,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.adO _
theorem ayF(i:I):
  eval (af4 π (ak0 ρ v i)) r.tp =
   eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,ak0,map_sub,sub_add_cancel]
 change eval (((af4 π).comp ρ) (P1.node i)) _ =
  eval (((af4 π).comp ρ) (P1.node i)) _*((af4 π).comp ρ) (f.r i)
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem aya(h:axP π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.ayE i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem ayb(h:axP π p q r.tp r.tq c₀)(i:I):
  ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,ax3,ax3,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (af4 π (ak0 ρ v i)) r.tp -
  c₀*eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i))=0
 rw[r.ayF,mul_assoc,sub_self]
theorem agI{a₀:Fin 4}(h:axP π p q r.tp r.tq c₀)
  (hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37236)(hn:234441<n):
  Sites f (RingHom.ker π) (ayn p q) T u (ax3 ρ v q):=by
 have hphy:=r.awu hjet.constant hjet.unit hjet.ae6 (by omega:0<n) hs
 have hp:p.natDegree≤234368:=h.ayt.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.ayu.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply ayf (n:=n) hjet.inside _ (r.ayb h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (aoQ hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤131961:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (b.aj9 (hjet.inside hz))
 exact⟨_,_,axR (hreg z hz) r.orbit.denom hw ho (r.aya h) hp hq hw' hn⟩
end afV
end aaa
end
end
section
/-! Linear coefficient rank after extending scalars to the Taylor base. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{W:Submodule E G}
theorem axV(k E:Type)[Field k][Field E][Algebra k E]
  [Algebra k G][Algebra E G][IsScalarTower k E G](A B:Polynomial G)(n:ℕ):
  Module.finrank E ↥(avd E A B^n:Submodule E G)≤af9 k A B n:=by
 rw[af9,avd,avd,Submodule.span_pow,Submodule.span_pow]
 apply Submodule.finrank_span_le_finrank_span
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (aud A B)
theorem ays
  (θ:MvPolynomial (Fin 4) E →ₐ[E] G)(c:G)
  (h:∀p∈V,c*θ p∈W)(n:ℕ):
  ∀p∈V^n,c^n*θ p∈W^n:=by
 induction n with
 | zero=>
  intro p hp
  rw[pow_zero] at hp
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hp
  rw[pow_zero,pow_zero,one_mul,θ.commutes]
  exact Submodule.mem_one.mpr ⟨a,rfl⟩
 | succ n ih=>
  intro p hp
  rw[pow_succ] at hp
  refine Submodule.mul_induction_on hp (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
  · rw[pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
  · rw[map_add,mul_add];exact add_mem ha hb
theorem ax5(h:∀i,A₀.coeff i∈W)
  (v:Polynomial E)(i:ℕ):
  ((v.map (algebraMap E G))*A₀).coeff i∈W:=by
 rw[coeff_mul]
 apply Submodule.sum_mem
 intro j _
 rw[coeff_map,←Algebra.smul_def]
 exact W.smul_mem _ (h _)
theorem ax6(h:∀i,A₀.coeff i∈W)(v:E)(i:ℕ):
  (taylor (algebraMap E G v) A₀).coeff i∈W:=by
 rw[taylor_coeff,eval_eq_sum_range]
 apply Submodule.sum_mem
 intro j _
 rw[hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
 apply W.smul_mem
 rw[←map_natCast (algebraMap E G),←Algebra.smul_def]
 exact W.smul_mem _ (h _)
theorem ayi(A B:Polynomial G)(p q:Polynomial K)
  (ρ:K →+* E)(v:E)(i:ℕ):
  (taylor (algebraMap E G v)
   (p.map ((algebraMap E G).comp ρ)*A+q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
   avd E A B:=by
 apply ax6
 intro j
 rw[coeff_add,←Polynomial.map_map,←Polynomial.map_map]
 exact add_mem (ax5 (fun l=>Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
  (ax5 (fun l=>Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)
end aaa
end
end
section
/-! Degree-bounded separation by the actual continued numerator and
denominator. The common multiplier drops out independently in each degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
theorem Sites.cover(h:Sites f (RingHom.ker θ.toRingHom) V T u F)
  (h0:∃p∈V,θ p≠0)
  (hc:c₀≠0)(hw:∀p∈V,c₀*θ p∈avd E A₀ B₀):
  anK (RingHom.ker θ.toRingHom) T u (af9 k A₀ B₀):=by
 obtain⟨l,hl⟩:=h.separate
 refine⟨l,fun t n hn=> ?_⟩
 let L:=(LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
 have hk:LinearMap.ker L≤(RingHom.ker θ.toRingHom).restrictScalars E:=by
  intro p hp
  change c₀^n*θ p=0 at hp
  exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
 have hr:FiniteDimensional E ↥(avd E A₀ B₀^n:Submodule E G):=
  atz.awL _ _ _ _
 obtain⟨W,hW,hb,hh⟩:=(hl t n hn).smaller hk (ays θ c₀ hw n)
 refine⟨_,W,?_,hW,hb.trans (axV k E _ _ n),hh⟩
 obtain⟨p,hp,he⟩:=h0
 intro h'
 exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
  (h' (Ideal.pow_mem_pow (aw1 hp) _)))
namespace afV
variable(r:afV θ.toRingHom b ρ v M d n s)
theorem ayc(h:axP θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈ayn p q,c₀⁻¹*θ g∈avd E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change ayn p q≤(avd E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.akS,av1]
   exact ayi _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.akT,av1]
   exact ayi _ _ _ _ _ _ _
theorem axY(hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤37236)(hn:234441<n):
  anK (RingHom.ker θ.toRingHom) T u (af9 k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.ayd r.tp r.tq
 apply(r.agI h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.ayc h)
 refine⟨q.coeff 0,ayr p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.ae6 (by omega))
end afV
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem afV.covered(r:afV π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,af4 π (κ c)=algebraMap k₀ G c)
  (hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37236)(hn:234441<n):
  anK (RingHom.ker π) T u (af9 k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(af4 π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact afV.axY (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end aaa
end
end
section
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem afV.agG
  (g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(agF d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:afO k (RingHom.ker φ)
   ((agF d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=awo E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.aay.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (agF d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (MvPolynomial.X 0)=_
  rw[awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end aaa
end
end
section
/-! A monomial tile containing a full ordinary simplex yields a
uniform lower bound on its leading affine coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ][Nonempty σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{B:Box σ}
theorem Box.ax4(hq:∀i,q*B.S i≤B.a)(hv:∀i,q*B.T i≤B.b)
  (n:ℕ)(P:Ideal (MvPolynomial σ E)):
  affineHilbertFunction P (n*q)≤affineHilbertFunction ((B.aeX E).pull P) n:=by
 let L:=((B.aeX E).factor P).toLinearMap.domRestrict
  (quotientDegreeLE ((B.aeX E).pull P) n)
 have he:quotientDegreeLE P (n*q)≤LinearMap.range L:=by
  intro p hp
  obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hp
  have hw (W:σ→ℕ) (c:ℕ) (h:∀i,q*W i≤c):
    abo W (c*n) g:=by
   let m:=univ.sup W
   apply(agO (k:=m) (fun i=>le_sup (f:=W) (mem_univ i)) g).mono
   have hm:q*m≤c:=by
    obtain⟨j,_,hj⟩:=Finset.exists_mem_eq_sup univ univ_nonempty W
    unfold m
    rw[hj]
    exact h j
   exact(Nat.mul_le_mul_right m hg).trans (by
    rw[mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
  obtain⟨Q,hQ,hh⟩:=B.lift (hw _ _ hq) (hw _ _ hv)
  exact⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
   change Ideal.Quotient.mk P ((B.aeX E).afH Q)=_
   rw[hh]⟩
 exact(Submodule.finrank_mono he).trans L.finrank_range_le
theorem Box.agk(hp:0<q)(hq:∀i,q*B.S i≤B.a)(hv:∀i,q*B.T i≤B.b)
  (hd:dim P=d):
  (affineHilbertPolynomial P).leadingCoeff*(q:ℚ)^d≤coeff (B.aeX E) P d:=by
 by_contra! ht
 obtain⟨c,hc,hc'⟩:=exists_between ht
 have hl:c/(q:ℚ)^d<(affineHilbertPolynomial P).coeff d:=by
  rw[div_lt_iff₀ (by positivity)]
  rwa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=d from hd] at hc'
 let U:=(B.aeX E).pull P
 have hh:Cap (affineHilbertFunction U) d (coeff (B.aeX E) P d):=
  ⟨_,((B.aeX E).dimension P).trans_le hd.le,le_rfl,
   (eventually_eval_affineHilbertPolynomial U).mono fun _ h=>h.ge⟩
 obtain⟨N,hN⟩:=eventually_atTop.mp (apk hd hl)
 obtain⟨n,hn,he⟩:=((eventually_ge_atTop N).and (hh.strict hc)).exists
 have h':=hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
 rw[Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
 have hs:(affineHilbertFunction P (n*q):ℚ)≤affineHilbertFunction U n:=by
  exact_mod_cast Box.ax4 hq hv n P
 exact h'.not_ge (hs.trans he.le)
end aaa
end
end
end
