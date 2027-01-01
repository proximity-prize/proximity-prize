import ProximityPrize.SubmissionLower.LegacyPart132
import ProximityPrize.SubmissionLower.LegacyPart096
import ProximityPrize.SubmissionLower.LegacyPart103
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.Arc014
import ProximityPrize.SubmissionLower.Sky096
import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.SkyPackedRows
import ProximityPrize.SubmissionLower.RevisedBases
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.QuinticPanel1N1
import ProximityPrize.SubmissionLower.PeakLots7114
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewRees71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
section
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
section
theorem power_mul(hx:x∈V^m)(hy:y∈V^n):x*y∈V^(m+n):=by
 rw[pow_add]
 exact Submodule.mul_mem_mul hx hy
theorem power_mono(h:1∈V)(hm:m≤n):V^m≤V^n:=by
 induction hm with
 | refl=>exact le_rfl
 | @step l h' ih=>
  rw[pow_succ]
  exact fun x hx=>by simpa using Submodule.mul_mem_mul (ih hx) h
def gradedSpan(E:Type)[Field E][Algebra E F](s:Set F):Subalgebra E (Polynomial F):=
 Algebra.adjoin E (monomial 1 '' s)
theorem graded_noetherian(E:Type)[Field E][Algebra E F](hs:s.Finite):
  IsNoetherianRing (gradedSpan E s):=
 isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)
theorem graded_coeff{p:Polynomial F}(hp:p∈gradedSpan E s)(i:ℕ):
  p.coeff i∈(Submodule.span E s)^i:=by
 induction hp using Algebra.adjoin_induction generalizing i with
 | mem p hp=>
  obtain⟨y,hy,rfl⟩:=hp
  rw[coeff_monomial,Finsupp.single_apply]
  split_ifs with h
  · subst i
    rw[pow_one]
    exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
 | algebraMap a=>
  rw[Polynomial.algebraMap_apply,coeff_C]
  split_ifs with h
  · subst i
    rw[pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  · exact Submodule.zero_mem _
 | add p q _ _ hp hq=>
  rw[coeff_add]
  exact Submodule.add_mem _ (hp i) (hq i)
 | mul p q _ _ hp hq=>
  rw[coeff_mul]
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ h
  rw[←mem_antidiagonal.mp h]
  exact power_mul (hp a) (hq b)
theorem graded_monomial(hx:x∈(Submodule.span E s)^n):
  monomial n x∈gradedSpan E s:=by
 induction n generalizing x with
 | zero=>
  rw[pow_zero] at hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  exact(gradedSpan E s).algebraMap_mem a
 | succ n ih=>
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on (C:=fun z=>monomial (n+1) z∈gradedSpan E s) hx ?_ ?_
  · intro x hx y hy
    rw[←monomial_mul_monomial]
    refine Subalgebra.mul_mem _ (ih hx) ?_
    induction hy using Submodule.span_induction with
    | mem y hy=>exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | zero=>rw[map_zero];exact Subalgebra.zero_mem _
    | add _ _ _ _ hu hv=>rw[map_add];exact Subalgebra.add_mem _ hu hv
    | smul r y _ hy=>
     rw[Algebra.smul_def,←C_mul_monomial]
     exact Subalgebra.mul_mem _ ((gradedSpan E s).algebraMap_mem r) hy
  · intro _ _ hx hy;rw[map_add];exact Subalgebra.add_mem _ hx hy
end
/- AtlasDewDrop71 -/
section
theorem power_drop_mul(h:∀z∈V,z*x∈V^m)
  (hy:y∈V^(n+1)):y*x∈V^(n+m):=by
 rw[pow_succ] at hy
 refine Submodule.mul_induction_on (C:=fun z=>z*x∈V^(n+m)) hy ?_ ?_
 · intro a ha b hb
   rw[mul_assoc]
   exact power_mul ha (h b hb)
 · intro _ _ ha hb;rw[add_mul];exact add_mem ha hb
def stuck(E:Type)[Field E][Algebra E F](s:Set F):Set (gradedSpan E s):=
 {p | ∃m x,x≠0∧p.val=monomial m x ∧
  ∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^m}
theorem stuck_product{p q:gradedSpan E s}(hp:p∈stuck E s)
  (hn:p.val.natDegree≤n):
  (q.val*p.val).coeff (n+1)∈(Submodule.span E s)^n:=by
 obtain⟨m,x,hx,he,hg⟩:=hp
 rw[he,natDegree_monomial_eq _ hx] at hn
 have ha:=power_drop_mul hg (graded_coeff q.property (n-m+1))
 rw[Nat.sub_add_cancel hn] at ha
 change (q.val*p.val).coeff (n+1)∈_
 rw[he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
 exact ha
theorem power_drop(E:Type)[Field E][Algebra E F](hs:s.Finite):
  ∃l:ℕ, ∀n≥l, ∀x∈(Submodule.span E s)^(n+1),
   (∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^(n+1)) →
   x∈(Submodule.span E s)^n:=by
 letI:=graded_noetherian E hs
 let R:=gradedSpan E s
 obtain⟨t,ht,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
  (Ideal.fg_of_isNoetherianRing _)
 refine⟨t.sup (fun p=>p.val.natDegree),fun n hn x hx hz=> ?_⟩
 by_cases h:x=0
 · rw[h];exact zero_mem _
 let p:R:=⟨_,graded_monomial hx⟩
 have hh:p∈Submodule.span R (t:Set R):=by
  rw[←he]
  exact Submodule.subset_span (show p∈stuck E s from ⟨n+1,x,h,rfl,hz⟩)
 have aux (g:R) (hg:g∈Submodule.span R (t:Set R)):
   ∀q:R,(q.val*g.val).coeff (n+1)∈(Submodule.span E s)^n:=by
  induction hg using Submodule.span_induction with
  | mem g hg=>exact fun q=>stuck_product (ht hg) ((le_sup hg).trans hn)
  | zero=>
   intro q
   rw[Subalgebra.coe_zero,mul_zero,coeff_zero]
   exact zero_mem _
  | add g f _ _ hg hf=>
   intro q
   rw[Subalgebra.coe_add,mul_add,coeff_add]
   exact add_mem (hg q) (hf q)
  | smul r g _ hg=>
   intro q
   rw[smul_eq_mul,Subalgebra.coe_mul,←mul_assoc]
   exact hg (q*r)
 have hh':=aux p hh 1
 change (1*monomial (n+1) x).coeff (n+1)∈_ at hh'
 rwa[one_mul,coeff_monomial,Finsupp.single_eq_same] at hh'
end
/- AtlasDewMcCoy71 -/
section
variable{G H:Polynomial F}{l:ℕ}
theorem diagonal_mem(hg:∀i,G.coeff i∈V)
  (hp:∀i,(G*H).coeff i∈V^(n+1))
  (hh:∀b,j<b→H.coeff b∈V^n)
  (hi:∀a,i<a→ ∀b,G.coeff a*H.coeff b∈V^(n+1)):
  G.coeff i*H.coeff j∈V^(n+1):=by
 have hb:=hp (i+j)
 rw[coeff_mul,←sum_erase_add _ _ (show(i,j)∈antidiagonal (i+j) from mem_antidiagonal.mpr rfl)] at hb
 suffices ∑p∈(antidiagonal (i+j)).erase (i,j),G.coeff p.1*H.coeff p.2∈V^(n+1) by
  simpa only[add_sub_cancel_left] using sub_mem hb this
 apply Submodule.sum_mem
 rintro ⟨a,b⟩ h
 obtain⟨hne,hab⟩:=mem_erase.mp h
 have he:a+b=i+j:=mem_antidiagonal.mp hab
 rcases lt_or_ge i a with ha|ha
 · exact hi a ha b
 have hj:j<b:=by
  by_contra! h
  exact hne (Prod.ext (by change a=i;omega) (by change b=j;omega))
 rw[mul_comm]
 have:=power_mul (hh _ hj) (show G.coeff a∈V^1 by rw[pow_one];exact hg a)
 exact this
theorem filtration_divide(hg:∀i,G.coeff i∈V)
  (hd:∀n≥l, ∀z:F,(∀i,G.coeff i*z∈V^(n+1))→z∈V^n)
  (hn:l≤n)(hp:∀i,(G*H).coeff i∈V^(n+1))(j:ℕ):
  H.coeff j∈V^n:=by
 suffices h:∀t m,l≤ m→ ∀P:Polynomial F,
   (∀i,(G*P).coeff i∈V^(m+1)) →
   (∀i≥t,P.coeff i∈V^m)→ ∀i,P.coeff i∈V^m by
  exact h (H.natDegree+1) n hn H hp
   (fun i hi=>by rw[coeff_eq_zero_of_natDegree_lt hi];exact zero_mem _) j
 intro t
 induction t with
 | zero=>exact fun _ _ _ _ h i=>h i (Nat.zero_le i)
 | succ t ih=>
  intro m hm P hp hh
  refine ih m hm P hp ?_
  intro j hj
  rcases eq_or_lt_of_le hj with rfl|hj'
  · by_contra hne
    have hex:∃i,G.coeff i*P.coeff t∉V^(m+1):=by
     by_contra! h
     exact hne (hd _ hm _ h)
    let s:=G.support.filter (fun a=> ∃b,G.coeff a*P.coeff b∉V^(m+1))
    have hs:s.Nonempty:=by
     obtain⟨i,hi⟩:=hex
     exact⟨i,mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hi (by rw[h,zero_mul];exact zero_mem _),t,hi⟩⟩
    let i:=s.max' hs
    have hi (a:ℕ) (ha:i<a) (b:ℕ):G.coeff a*P.coeff b∈V^(m+1):=by
     by_contra hn
     exact ha.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hn (by rw[h,zero_mul];exact zero_mem _),b,hn⟩))
    have ht:=diagonal_mem (i:=i) (j:=t) hg hp hh hi
    have hm' {b:F} {r:ℕ} (hb:b∈V^r):G.coeff i*b∈V^(r+1):=by
     rw[pow_succ']
     exact Submodule.mul_mem_mul (hg i) hb
    have hp' (a:ℕ):(G*(C (G.coeff i)*P)).coeff a∈V^(m+1+1):=by
     rw[mul_left_comm,coeff_C_mul]
     exact hm' (hp a)
    have hh' (a:ℕ) (ha:t≤a):(C (G.coeff i)*P).coeff a∈V^(m+1):=by
     rw[coeff_C_mul]
     rcases eq_or_lt_of_le ha with rfl|ha'
     · exact ht
     exact hm' (hh _ ha')
    obtain⟨b,hb⟩:=(mem_filter.mp (max'_mem s hs)).2
    have h':=ih (m+1) (Nat.le.step hm) _ hp' hh' b
    rw[coeff_C_mul] at h'
    exact hb h'
  · exact hh _ hj'
end
/- AtlasDewFold71 -/
section
variable{P:Polynomial (Polynomial F)}{J:ℕ}
def folded(J:ℕ):Polynomial (Polynomial F) →+* Polynomial F:=
 evalRingHom (Polynomial.X^J)
theorem folded_sum(J:ℕ)(hn:P.natDegree<n):
  folded J P= ∑i∈range n,P.coeff i*Polynomial.X^(J*i):=by
 change eval _ _=_
 rw[eval_eq_sum_range' hn]
 simp_rw [pow_mul]
theorem folded_keep(J:ℕ)(h:∀i j,(P.coeff i).coeff j∈V)(l:ℕ):
  (folded J P).coeff l∈V:=by
 rw[folded_sum J (Nat.lt_succ_self _),finsetSum_coeff]
 apply Submodule.sum_mem
 intro i _
 rw[coeff_mul_X_pow']
 split_ifs
 · exact h i _
 · exact zero_mem _
theorem folded_read(h:∀i,(P.coeff i).natDegree<J)(i j:ℕ)(hj:j<J):
  (folded J P).coeff (j+J*i)=(P.coeff i).coeff j:=by
 rw[folded_sum J (show P.natDegree<P.natDegree+i+1 by omega),finsetSum_coeff,
  sum_eq_single i,coeff_mul_X_pow]
 · intro l _ hne
   rw[coeff_mul_X_pow']
   split_ifs with hl
   · have hlt:l< i:=by
      by_contra! hn
      have h':=Nat.mul_le_mul_left J (show i+1≤l by omega)
      rw[Nat.mul_succ] at h'
      omega
     have h':=Nat.mul_le_mul_left J hlt
     rw[Nat.mul_succ] at h'
     exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (h l) (by omega))
   · rfl
 · exact fun h'=>(h' (mem_range.mpr (by omega))).elim
theorem folded_bound(P:Polynomial (Polynomial F)):
  ∃J:ℕ, ∀i,(P.coeff i).natDegree<J:=by
 refine⟨(P.support.sup fun i=>(P.coeff i).natDegree)+1,fun i=> ?_⟩
 by_cases hi:i∈P.support
 · exact Nat.lt_succ_of_le (le_sup (f:=fun i=>(P.coeff i).natDegree) hi)
 rw[notMem_support_iff.mp hi,natDegree_zero]
 omega
end
/- AtlasDewFiberLine71 -/
section
variable{A B:Polynomial F}{J:ℕ}
def entries(A B:Polynomial F):Set F:=
 Set.range A.coeff ∪ Set.range B.coeff
def tableSpace(E:Type)[Field E][Algebra E F](A B:Polynomial F):=
 Submodule.span E (entries A B)
theorem finite_entries(A B:Polynomial F):(entries A B).Finite:=by
 have h (P:Polynomial F):(Set.range P.coeff).Finite:=by
  apply(Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi:i∈P.support
  · exact Or.inr ⟨i,hi,rfl⟩
  exact Or.inl (notMem_support_iff.mp hi)
 exact(h A).union (h B)
def fiberLine(A B:Polynomial F):Polynomial (Polynomial F):=
 C A-C B*Polynomial.X
theorem fold_line(A B:Polynomial F)(J:ℕ):
  folded J (fiberLine A B)=A-B*Polynomial.X^J:=by
 change eval _ _=_
 rw[fiberLine,eval_sub,eval_C,eval_mul,eval_C,eval_X]
theorem fold_line_cap(E:Type)[Field E][Algebra E F](A B:Polynomial F)(J i:ℕ):
  (folded J (fiberLine A B)).coeff i∈tableSpace E A B:=by
 rw[fold_line,coeff_sub,coeff_mul_X_pow']
 refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩:A.coeff i∈entries A B)) ?_
 split_ifs
 · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
 · exact zero_mem _
theorem fold_line_generate(h:A.natDegree<J)(x:F)
  (hx:∀i,(folded J (fiberLine A B)).coeff i*x∈V):
  ∀z∈tableSpace E A B,z*x∈V:=by
 intro z hz
 rw[fold_line] at hx
 induction hz using Submodule.span_induction with
 | mem z hz=>
  rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases lt_or_ge i J with hi|hi
    · have hg:=hx i
      rwa[coeff_sub,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),sub_zero] at hg
    rw[coeff_eq_zero_of_natDegree_lt (h.trans_le hi),zero_mul]
    exact zero_mem _
  · have hg:=hx (i+J)
    rw[coeff_sub,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (h.trans_le (by omega)),
     zero_sub,neg_mul] at hg
    simpa using neg_mem hg
 | zero=>rw[zero_mul];exact zero_mem _
 | add _ _ _ _ hu hv=>rw[add_mul];exact add_mem hu hv
 | smul r u _ hu=>
  rw[smul_mul_assoc]
  exact V.smul_mem r hu
theorem fiber_divide(h1:1∈tableSpace E A B):
  ∃l:ℕ, ∀n≥l, ∀P:Polynomial (Polynomial F),
  (∀i j,((fiberLine A B*P).coeff i).coeff j∈(tableSpace E A B)^(n+1)) →
   ∀i j,(P.coeff i).coeff j∈(tableSpace E A B)^n:=by
 obtain⟨l,hl⟩:=power_drop E (finite_entries A B)
 refine⟨l,fun n hn P hp i j=> ?_⟩
 obtain⟨L,hL⟩:=folded_bound P
 let J:=L+A.natDegree+j+1
 have hJ:A.natDegree<J:=by unfold J;omega
 rw[←folded_read (J:=J) (P:=P) (fun i=>by unfold J;have:=hL i;omega) i j
  (by unfold J;omega)]
 refine filtration_divide (fold_line_cap E A B J) ?_ hn ?_ _
 · intro n hn x hx
   have hh:=fold_line_generate (V:=(tableSpace E A B)^(n+1)) hJ _ hx
   apply hl n hn _ _ hh
   simpa[tableSpace] using hh _ h1
 · rw[←map_mul]
   exact folded_keep _ hp
end
/- AtlasDewFiberRoot71 -/
section
variable{A B:Polynomial F}{P:Polynomial (Polynomial F)}
theorem line_primitive(h:IsCoprime A B):(fiberLine A B).IsPrimitive:=by
 intro r hr
 have ha:=(C_dvd_iff_dvd_coeff _ _).mp hr 0
 have hb:=(C_dvd_iff_dvd_coeff _ _).mp hr 1
 apply h.isUnit_of_dvd'
 · simpa[fiberLine] using ha
 · simpa[fiberLine] using hb
theorem line_factor{H:Type} [Field H][Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H]{u:H}
  (h:IsCoprime A B)(hb:B≠0)
  (hu:algebraMap (Polynomial F) H B*u=algebraMap (Polynomial F) H A)
  (hp:P.eval₂ (algebraMap (Polynomial F) H) u=0):
  fiberLine A B∣P:=by
 let κ:=algebraMap (Polynomial F) H
 have hz:κ B≠0:=(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
 have he:(fiberLine A B).map κ=C (-(κ B))*(Polynomial.X-C u):=by
  rw[fiberLine,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
   ←map_mul,neg_mul,hu,map_neg,map_neg]
  ring
 have hh:(Polynomial.X-C u)∣P.map κ:=
  dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw[eval₂_eq_eval_map] at hp;exact hp)
 apply(line_primitive h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
 rw[he]
 obtain⟨w,hw⟩:=(show C (-κ B)∣1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
 apply dvd_trans _ hh
 exact⟨w,by rw[mul_right_comm,←hw,one_mul]⟩
theorem line_lead(hb:B≠0)(hm:(fiberLine A B*P).natDegree≤ m)
  (h:∀i j,(P.coeff i).coeff j∈V):
  ∃Q:Polynomial F,(∀j,Q.coeff j∈V) ∧
   (fiberLine A B*P).coeff m=B*Q:=by
 by_cases hp:P=0
 · exact⟨0,fun _=>by rw[coeff_zero];exact zero_mem _,by simp[hp]⟩
 have hB:(fiberLine A B).coeff 1= -B:=by simp[fiberLine]
 have he:1≤(fiberLine A B).natDegree:=
  le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
 have hg:fiberLine A B≠0:=by
  intro hg
  exact(neg_ne_zero.mpr hb) (by rw[←hB,hg,coeff_zero])
 rw[natDegree_mul hg hp] at hm
 cases m with
 | zero=>omega
 | succ m=>
  refine⟨-P.coeff m,fun j=>by rw[coeff_neg];exact neg_mem (h _ _),?_⟩
  rw[fiberLine,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
   coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< m+1),
   mul_zero,zero_sub,mul_neg]
end
end
/- AtlasDewFresh71 -/
section
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
abbrev lifted(H:Type) [Field H] [Algebra (Polynomial F) H]:F →+* H:=
 (algebraMap (Polynomial F) H).comp C
def Fresh(E F L H:Type)[Field E][Field F][Field L][Field H]
  [Algebra E F][Algebra (Polynomial E) L][Algebra (Polynomial F) H]
  [Algebra L H]:Prop:=
 ∀p:Polynomial E,
  algebraMap L H (algebraMap (Polynomial E) L p) =
   algebraMap (Polynomial F) H (p.map (algebraMap E F))
def stretch(L H:Type)[Field L][Field H][Algebra (Polynomial F) H][Algebra L H]
  (V:Submodule E F):Submodule L H:=
 Submodule.span L (lifted H '' (V:Set F))
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
theorem clear_scalar[Finite I](f:I→ L):
  ∃d:Polynomial E,ν d≠0∧ ∃p:I→ Polynomial E, ∀i,ν (p i)=ν d*f i:=by
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial E)) f
 have h (i:I):∃p:Polynomial E,ν p=ν d*f i:=by
  obtain⟨p,hp⟩:=hd i
  exact⟨p,hp.trans (Algebra.smul_def ..)⟩
 choose p hp using h
 exact⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
  (nonZeroDivisors.ne_zero d.property),p,hp⟩
namespace Fresh
variable(h:Fresh E F L H)
include h in
theorem independent[Fintype I]{v:I→F}(hv:LinearIndependent E v):
  LinearIndependent L (lifted H ∘ v):=by
 rw[Fintype.linearIndependent_iff] at hv ⊢
 intro c hc i
 obtain⟨d,hd,p,hp⟩:=clear_scalar (E:=E) c
 have hh: ∑j,(p j).map (algebraMap E F)*C (v j)=0:=by
  apply(IsFractionRing.injective (Polynomial F) H)
  rw[map_sum,map_zero]
  have he:=congrArg (fun a:H=>λ₀ (ν d)*a) hc
  simp only[mul_sum,mul_zero,Algebra.smul_def,Function.comp_apply] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,←h,hp,map_mul,mul_assoc]
  rfl
 have hp0:p i=0:=by
  ext l
  rw[coeff_zero]
  apply hv (fun i=>(p i).coeff l) _ i
  have hs:=congrArg (fun P:Polynomial F=>P.coeff l) hh
  simp only[finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at hs
  simpa only[Algebra.smul_def] using hs
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[hp0,map_zero]))).resolve_left hd
end Fresh
end
end Dew71
end
end
/- AtlasDewDelta71 -/
section
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E](d:Derivation ℤ E E)
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
def cdiff(P:MvPolynomial σ E):MvPolynomial σ E:=
 ∑i∈P.support,monomial i (d (P.coeff i))
theorem cdiff_coeff(P:MvPolynomial σ E)(i:σ →₀ ℕ):
  (cdiff d P).coeff i=d (P.coeff i):=by
 rw[cdiff,coeff_sum]
 by_cases h:i∈P.support
 · simp[coeff_monomial,h]
 have hh:=not_not.mp (mt (mem_support_iff.mpr) h)
 simp[coeff_monomial,h,hh]
def coeffMap:MvPolynomial σ E →+ MvPolynomial σ E where
 toFun:=cdiff d
 map_zero':=by ext;simp[cdiff_coeff]
 map_add' p q:=by
  ext i
  change (cdiff d (p+q)).coeff i=(cdiff d p).coeff i+(cdiff d q).coeff i
  rw[cdiff_coeff,cdiff_coeff,cdiff_coeff]
  exact map_add d (p.coeff i) (q.coeff i)
def shift:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E):=
 Derivation.mk' (coeffMap d).toIntLinearMap (by
  intro P Q
  change cdiff d (P*Q)=P*cdiff d Q+Q*cdiff d P
  ext i
  change (cdiff d (P*Q)).coeff i=(P*cdiff d Q).coeff i+(Q*cdiff d P).coeff i
  rw[cdiff_coeff,coeff_mul,coeff_mul,mul_comm Q,coeff_mul,map_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by
   rw[d.leibniz,smul_eq_mul,smul_eq_mul,cdiff_coeff,cdiff_coeff,mul_comm (d _)])
theorem shift_coeff(P:MvPolynomial σ E)(i:σ →₀ ℕ):
  (shift d P).coeff i=d (P.coeff i):=cdiff_coeff d P i
theorem shift_C(c:E):shift d (C c:MvPolynomial σ E)=C (d c):=by
 ext i
 rw[shift_coeff,coeff_C,coeff_C]
 split_ifs<;>simp
theorem shift_X (i : σ) : shift d («X» i) = 0 := by
 ext j
 rw[shift_coeff,coeff_X]
 split_ifs<;>simp
theorem shift_cap(h:WeightCap w n P):WeightCap w n (shift d P):=by
 refine h.via fun i hi=> ?_
 rw[mem_support_iff,shift_coeff] at hi
 exact mem_support_iff.mpr (fun hh=>hi (by rw[hh,map_zero]))
variable[Fintype σ](D:MvPolynomial σ E)(v:σ→MvPolynomial σ E)
def dr:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E):=
 D•shift d + ∑i,v i•(pderiv i).restrictScalars ℤ
theorem dr_apply(P:MvPolynomial σ E):
  dr d D v P=D*shift d P + ∑i,v i*pderiv i P:=by
 simp[dr,smul_eq_mul]
theorem dr_C(c:E):dr d D v (C c)=D*C (d c):=by
 simp[dr_apply,shift_C]
theorem dr_X (i : σ) : dr d D v («X» i) = v i := by
 simp[dr_apply,shift_X,pderiv_X,Pi.single_apply,mul_ite]
theorem dr_cap(hD:WeightCap w c D)(hv:∀i,WeightCap w (w i+c) (v i))
  (h:WeightCap w n P):WeightCap w (n+c) (dr d D v P):=by
 rw[dr_apply,mul_comm D]
 refine((shift_cap d h).mul hD).add (WeightCap.sum fun i _=> ?_)
 rw[mul_comm]
 exact h.pd_mul i (hv i)
theorem dr_eval(x:σ→E)(hx:∀i,eval x (v i)=eval x D*d (x i))
  (P:MvPolynomial σ E):
  eval x (dr d D v P)=eval x D*d (eval x P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>rw[dr_C,eval_mul,eval_C,eval_C]
 | add p q hp hq=>rw[map_add,eval_add,eval_add,map_add,hp,hq,mul_add]
 | mul_X p i hp=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,dr_X,eval_add,eval_mul,eval_mul,eval_X,
   hp,eval_mul,eval_X,hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring
end Dew71
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewFamily71 -/
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical
structure Family where
 r:I→K
 g:Decoders
 labels:Finset K
 count:264940000000000000=labels.card
 mass:∀z∈labels,178286≤(marks r (g z)).card
 gap:ℕ
 low:19030≤gap
 high:gap≤21105
 degree:∀{z},z∈labels→(g z).natDegree≤94427+2*gap
 inj:Set.InjOn g (labels:Set K)
 tight:∀{z},z∈labels→(g z).natDegree≤136637
namespace Family
variable(f:Family){z y:K}{i:I}
theorem distinct(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  f.g z≠f.g y:=fun h=>hne (f.inj hz hy h)
def hits(z:K):=marks f.r (f.g z)
def misses(z:K):=(f.hits z)ᶜ
theorem mem_hits:i∈f.hits z↔eval (P1.node i) (f.g z)=f.r i:=by
 simp only[hits,marks,mem_filter,mem_univ,true_and]
theorem mem_misses:i∈f.misses z↔eval (P1.node i) (f.g z)≠f.r i:=by
 rw[misses,mem_compl,mem_hits]
theorem size_misses(hz:z∈f.labels):(f.misses z).card≤83858:=by
 have hh:178286≤(f.hits z).card:=f.mass z hz
 rw[misses,card_compl,IRSProfile.card_index]
 omega
theorem choose_hits(hz:z∈f.labels):
  ∃s⊆f.hits z,s.card=178286:=
 exists_subset_card_eq (f.mass z hz)
theorem pair_hits(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  (f.hits z ∩ f.hits y).card≤136637:=by
 have h:(f.hits z ∩ f.hits y).card≤(f.g z-f.g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
  intro i hi
  rw[eval_sub,f.mem_hits.mp (mem_inter.mp hi).1,
   f.mem_hits.mp (mem_inter.mp hi).2,sub_self]
 exact h.trans ((natDegree_sub_le ..).trans (max_le (f.tight hz) (f.tight hy)))
theorem pair:∃z∈f.labels, ∃y∈f.labels,z≠y:=by
 exact Finset.one_lt_card.mp (show 1<f.labels.card by rw[←f.count];decide)
end Family
section SiteProduct
variable{E J:Type} [Field E](x:J→E)(s:Finset J)
def locator:Polynomial E:= ∏i∈s,(Polynomial.X-C (x i))
theorem locator_monic:(locator x s).Monic:=
 monic_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)
theorem locator_ne:locator x s≠0:=(locator_monic x s).ne_zero
theorem locator_degree:(locator x s).natDegree=s.card:=by
 unfold locator
 rw[natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)]
 simp
theorem locator_eval(hx:Function.Injective x)(i:J):
  eval (x i) (locator x s)=0↔i∈s:=by
 simp[locator,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hx.eq_iff]
theorem locator_dvd(hx:Function.Injective x){P:Polynomial E}:
  locator x s∣P↔ ∀i∈s,eval (x i) P=0:=by
 constructor
 · rintro ⟨F,rfl⟩ i hi
   rw[eval_mul,(locator_eval x s hx i).mpr hi,zero_mul]
 intro h
 apply Finset.prod_dvd_of_coprime
 · intro i _ j _ hij
   exact pairwise_coprime_X_sub_C hx hij
 intro i hi
 exact dvd_iff_isRoot.mpr (h i hi)
end SiteProduct
namespace Family
variable(f:Family){z:K}
def missLoc(z:K):Polynomial K:=locator P1.node (f.misses z)
theorem miss_ne(z:K):f.missLoc z≠0:=locator_ne _ _
theorem miss_eval(z:K)(i:I):
  eval (P1.node i) (f.missLoc z)=0↔i∈f.misses z:=
 locator_eval P1.node _ P1.node.injective i
theorem miss_degree(hz:z∈f.labels):(f.missLoc z).natDegree≤83858:=by
 rw[missLoc,locator_degree]
 exact f.size_misses hz
theorem interpolate(z:K)(i:I):
  eval (P1.node i) (f.g z*f.missLoc z)=f.r i*eval (P1.node i) (f.missLoc z):=by
 rw[eval_mul]
 by_cases h:i∈f.misses z
 · rw[(f.miss_eval z i).mpr h,mul_zero,mul_zero]
 · rw[not_not.mp (mt f.mem_misses.mpr h)]
end Family
end
section
open Finset Polynomial
open scoped Classical
/- AtlasDewBasis71 -/
section
variable{E J:Type} [Field E]{D a b n:ℕ}
variable{P Q R S:Polynomial E}
structure Fit(D n:ℕ) (P Q:Polynomial E):Prop where
 num:P.natDegree≤n
 den:Q=0∨Q.natDegree+D≤n
namespace Fit
theorem mono(h:Fit D a P Q)(hab:a≤b):Fit D b P Q:=
 ⟨h.num.trans hab,h.den.imp_right (fun x=>x.trans hab)⟩
theorem neg(h:Fit D a P Q):Fit D a (-P) (-Q):=by
 exact⟨by simpa using h.num,by simpa using h.den⟩
theorem lower(h:Fit D a P Q)(hne:Q≠0):D≤a:=
 le_trans (Nat.le_add_left _ _) (h.den.resolve_left hne)
theorem scale(h:Fit D a P Q)(c:E):Fit D a (C c*P) (C c*Q):=by
 refine⟨(natDegree_C_mul_le ..).trans h.num, ?_⟩
 rcases h.den with hq|hq
 · exact Or.inl (by rw[hq,mul_zero])
 exact Or.inr (le_trans (Nat.add_le_add_right (natDegree_C_mul_le ..) _) hq)
theorem sub(h:Fit D a P Q)(g:Fit D a R S):Fit D a (P-R) (Q-S):=by
 refine⟨(natDegree_sub_le ..).trans (max_le h.num g.num), ?_⟩
 rcases h.den with hq|hq
 · rw[hq,zero_sub,natDegree_neg,neg_eq_zero]
   exact g.den
 rcases g.den with hs|hs
 · rw[hs,sub_zero]
   exact .inr hq
 right
 have h':=natDegree_sub_le Q S
 omega
theorem mul(h:Fit D a P Q)(A:Polynomial E):
  Fit D (a+A.natDegree) (P*A) (Q*A):=by
 refine⟨(natDegree_mul_le ..).trans (Nat.add_le_add_right h.num _), ?_⟩
 rcases h.den with hq | hq
 · exact Or.inl (by rw[hq,zero_mul])
 right
 have:=show(Q*A).natDegree≤Q.natDegree+A.natDegree from natDegree_mul_le
 omega
theorem step(h:Fit D a P Q)(x:E):
  Fit D (a+1) (P*(Polynomial.X-C x)) (Q*(Polynomial.X-C x)):=by
 have hg:(Polynomial.X-C x).natDegree=1:=Polynomial.natDegree_X_sub_C x
 exact(h.mul _).mono (Nat.add_le_add_left hg.le _)
theorem det(h:Fit D a P Q)(g:Fit D b R S)(hne:P*S-Q*R≠0):
  (P*S-Q*R).natDegree+D≤a+b:=by
 have hp:=h.num
 have hr:=g.num
 have ht:=natDegree_sub_le (P*S) (Q*R)
 have h₁:=show(P*S).natDegree≤P.natDegree+S.natDegree from natDegree_mul_le
 have h₂:=show(Q*R).natDegree≤Q.natDegree+R.natDegree from natDegree_mul_le
 rcases h.den with hq | hq<;>rcases g.den with hs | hs
 · simp[hq,hs] at hne
 · rw[hq,zero_mul,sub_zero]
   omega
 · rw[hs,mul_zero,zero_sub,natDegree_neg]
   omega
 · omega
end Fit
def Matches(x w:J→E)(s:Finset J)(P Q:Polynomial E):Prop:=
 ∀i∈s,eval (x i) P=w i*eval (x i) Q
variable{x w:J→E}{s:Finset J}
structure Duo(x w:J→E) (s:Finset J) (D:ℕ) where
 P:Polynomial E
 Q:Polynomial E
 R:Polynomial E
 S:Polynomial E
 a:ℕ
 b:ℕ
 fitL:Fit D a P Q
 fitR:Fit D b R S
 sum:a+b=D+s.card
 det:P*S-Q*R=locator x s
 left:Matches x w s P Q
 right:Matches x w s R S
namespace Duo
variable(d:Duo x w s D)
def swap:Duo x w s D where
 P:=d.R
 Q:=d.S
 R:= -d.P
 S:= -d.Q
 a:=d.b
 b:=d.a
 fitL:=d.fitR
 fitR:=d.fitL.neg
 sum:=(add_comm ..).trans d.sum
 det:=by rw[←d.det];ring
 left:=d.right
 right:=by
  intro i hi
  rw[eval_neg,eval_neg,d.left i hi,mul_neg]
def diff(x v:E)(P Q:Polynomial E):=eval x P-v*eval x Q
theorem diff_ne(hx:Function.Injective x){i:J}(hi:i∉s):
  diff (x i) (w i) d.P d.Q≠0∨diff (x i) (w i) d.R d.S≠0:=by
 by_contra! h
 have h₁:=sub_eq_zero.mp h.1
 have h₂:=sub_eq_zero.mp h.2
 apply hi
 apply(locator_eval x s hx i).mp
 rw[←d.det,eval_sub,eval_mul,eval_mul,h₁,h₂]
 ring
def addLeft{i:J}(hi:i∉s)(c:E)
  (hc:diff (x i) (w i) d.R d.S=c*diff (x i) (w i) d.P d.Q)
  (hab:c=0∨d.a≤d.b):Duo x w (insert i s) D where
 P:=d.P*(Polynomial.X-C (x i))
 Q:=d.Q*(Polynomial.X-C (x i))
 R:=d.R-C c*d.P
 S:=d.S-C c*d.Q
 a:=d.a+1
 b:=d.b
 fitL:=d.fitL.step _
 fitR:=by
  apply d.fitR.sub
  rcases hab with hc|hle
  · simp only[hc,map_zero,zero_mul]
    exact⟨by simp, .inl rfl⟩
  · exact(d.fitL.scale _).mono hle
 sum:=by
  rw[card_insert_of_notMem hi]
  have:=d.sum
  omega
 det:=by
  rw[locator,prod_insert hi,←locator,←d.det]
  ring
 left:=by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · simp
  · rw[eval_mul,eval_mul,d.left j hj,mul_assoc]
 right:=by
  intro j hj
  rw[eval_sub,eval_sub,eval_mul,eval_mul,eval_C]
  rcases mem_insert.mp hj with rfl|hj
  · unfold diff at hc
    linear_combination hc
  · rw[d.right j hj,d.left j hj]
    ring
include d in
theorem extend{i:J}(hi:i∉s):
  Nonempty (Duo x w (insert i s) D):=by
 let u:=diff (x i) (w i) d.P d.Q
 let v:=diff (x i) (w i) d.R d.S
 have neg:diff (x i) (w i) d.swap.R d.swap.S= -u:=by
  simp only[swap,diff,u,eval_neg,mul_neg]
  ring
 by_cases hv:v=0
 · exact⟨d.addLeft hi 0 (by rw[zero_mul];exact hv) (.inl rfl)⟩
 by_cases hu:u=0
 · exact⟨d.swap.addLeft hi 0 (by rw[neg,hu,neg_zero,zero_mul]) (.inl rfl)⟩
 rcases Nat.le_total d.a d.b with h|h
 · exact⟨d.addLeft hi (v/u) (div_mul_cancel₀ v hu).symm (.inr h)⟩
 · exact⟨d.swap.addLeft hi (-u/v) (neg.trans (div_mul_cancel₀ (-u) hv).symm) (.inr h)⟩
theorem exists_duo(x w:J→E)(s:Finset J)(D:ℕ):
  Nonempty (Duo x w s D):=by
 induction s using Finset.induction_on with
 | empty=>
  refine⟨⟨1,0,0,1,0,D,⟨by simp, .inl rfl⟩,⟨by simp, .inr (by simp)⟩,
   by simp,by simp[locator], ?_, ?_⟩⟩<;>intro i hi<;>simp at hi
 | @insert i s hi ih=>
  obtain⟨d⟩:=ih
  exact d.extend hi
theorem ordered(x w:J→E)(s:Finset J)(D:ℕ):
  ∃d:Duo x w s D,d.a≤d.b:=by
 obtain⟨d⟩:=exists_duo x w s D
 rcases Nat.le_total d.a d.b with h|h
 · exact⟨d,h⟩
 · exact⟨d.swap,h⟩
end Duo
end
/- AtlasDewCramer71 -/
section
variable{E J:Type} [Field E]{D a b n:ℕ}{x w:J→E}{s:Finset J}
variable{P Q R S A B:Polynomial E}
def Small(a n:ℕ)(P:Polynomial E):Prop:=
 P=0∨P.natDegree+a≤n
theorem Small.le(h:Small a n P)(hp:P≠0):a≤n:=
 le_trans (Nat.le_add_left _ _) (h.resolve_left hp)
theorem Small.mul(h:Small a n P)(Q:Polynomial E):
  Small a (n+Q.natDegree) (P*Q):=by
 rcases h with rfl|h
 · exact Or.inl (zero_mul _)
 right
 have hh:(P*Q).natDegree≤P.natDegree+Q.natDegree:=natDegree_mul_le
 omega
theorem Matches.det_dvd(h:Matches x w s P Q)(g:Matches x w s R S)
  (hx:Function.Injective x):locator x s∣P*S-Q*R:=by
 apply(locator_dvd x s hx).mpr
 intro i hi
 rw[eval_sub,eval_mul,eval_mul,h i hi,g i hi]
 ring
namespace Duo
variable(d:Duo x w s D)
theorem det_ne:d.P*d.S-d.Q*d.R≠0:=d.det.symm ▸ locator_ne x s
include d in
theorem clean(hx:Function.Injective x){i:J}(hi:i∈s):
  eval (x i) d.Q≠0∨eval (x i) d.S≠0:=by
 by_contra! hn
 have hq:=dvd_iff_isRoot.mpr (show IsRoot d.Q (x i) from hn.1)
 have hs:=dvd_iff_isRoot.mpr (show IsRoot d.S (x i) from hn.2)
 have hp:=dvd_iff_isRoot.mpr (show IsRoot d.P (x i) by
  rw[IsRoot,d.left i hi,hn.1,mul_zero])
 have hr:=dvd_iff_isRoot.mpr (show IsRoot d.R (x i) by
  rw[IsRoot,d.right i hi,hn.2,mul_zero])
 have hd:(Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣locator x s:=
  d.det ▸ dvd_sub (mul_dvd_mul hp hs) (mul_dvd_mul hq hr)
 have dec:locator x s=(Polynomial.X-C (x i))*locator x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
theorem solve(hx:Function.Injective x)
  (h:Matches x w s P Q)(hn:Fit D n P Q):
  ∃A B:Polynomial E,Small d.a n A∧Small d.b n B ∧
   P=A*d.P+B*d.R∧Q=A*d.Q+B*d.S:=by
 obtain⟨A,hA⟩:=h.det_dvd d.right hx
 obtain⟨B,hB⟩:=d.left.det_dvd h hx
 have h0:=locator_ne x s
 have ht:=d.sum
 refine⟨A,B,?_,?_,?_,?_⟩
 · by_cases ha:A=0
   · exact .inl ha
   right
   have hc:=hn.det d.fitR (by rw[hA];exact mul_ne_zero h0 ha)
   rw[hA,natDegree_mul h0 ha,locator_degree] at hc
   omega
 · by_cases hb:B=0
   · exact .inl hb
   right
   have hc:=d.fitL.det hn (by rw[hB];exact mul_ne_zero h0 hb)
   rw[hB,natDegree_mul h0 hb,locator_degree] at hc
   omega
 · apply mul_left_cancel₀ h0
   rw[mul_add,←mul_assoc,←mul_assoc _ B,←hA,←hB,←d.det]
   ring
 · apply mul_left_cancel₀ h0
   rw[mul_add,←mul_assoc,←mul_assoc _ B,←hA,←hB,←d.det]
   ring
theorem independent(hp:A*d.P+B*d.R=0)(hq:A*d.Q+B*d.S=0):
  A=0∧B=0:=by
 constructor
 · apply mul_right_cancel₀ d.det_ne
   rw[zero_mul]
   linear_combination d.S*hp-d.R*hq
 · apply mul_right_cancel₀ d.det_ne
   rw[zero_mul]
   linear_combination d.P*hq-d.Q*hp
theorem bound(hx:Function.Injective x)
  (hm:Matches x w s P Q)(hn:Fit D n P Q)
  (gm:Matches x w s R S)(gn:Fit D n R S)(hne:P*S-Q*R≠0):
  d.a≤n∧d.b≤n:=by
 obtain⟨A,B,ha,hb,hp,hq⟩:=d.solve hx hm hn
 obtain⟨A',B',ha',hb',hr,hs⟩:=d.solve hx gm gn
 rw[hp,hq,hr,hs] at hne
 constructor
 · by_contra! hn'
   have h0:A=0:=Classical.byContradiction (fun h=>hn'.not_ge (ha.le h))
   have h1:A'=0:=Classical.byContradiction (fun h=>hn'.not_ge (ha'.le h))
   apply hne
   rw[h0,h1]
   ring
 · by_contra! hn'
   have h0:B=0:=Classical.byContradiction (fun h=>hn'.not_ge (hb.le h))
   have h1:B'=0:=Classical.byContradiction (fun h=>hn'.not_ge (hb'.le h))
   apply hne
   rw[h0,h1]
   ring
theorem restrict_bound(hx:Function.Injective x)
  {t:Finset J}(d':Duo x w t D)(ht:t⊆s):
  d'.a≤ max d.a d.b∧d'.b≤ max d.a d.b:=by
 exact d'.bound hx (fun i hi=>d.left i (ht hi)) (d.fitL.mono (le_max_left ..))
  (fun i hi=>d.right i (ht hi)) (d.fitR.mono (le_max_right ..)) d.det_ne
end Duo
end
end
end Dew71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShift71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
theorem locator_simple{E J:Type} [Field E](x:J→E)(s:Finset J)
  (hx:Function.Injective x){i:J}(hi:i∈s):
  ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣locator x s:=by
 intro hd
 have dec:locator x s=(Polynomial.X-C (x i))*locator x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
namespace Family
variable(f:Family){z y:K}
theorem fits(hz:z∈f.labels):
  Fit (94428+2*f.gap) (178286+2*f.gap) (f.g z*f.missLoc z) (f.missLoc z):=by
 have h:=f.miss_degree hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=f.degree hz
 omega
theorem fits_matches(z:K):
  Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z):=
 fun i _=>f.interpolate z i
theorem independent(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  f.g z*f.missLoc z*f.missLoc y-f.missLoc z*(f.g y*f.missLoc y)≠0:=by
 rw[show f.g z*f.missLoc z*f.missLoc y-f.missLoc z*(f.g y*f.missLoc y) =
  (f.g z-f.g y)*f.missLoc z*f.missLoc y by ring]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
  (f.miss_ne y)
structure Basis extends Duo P1.node f.r univ (94428+2*f.gap) where
 d:ℕ
 leftSize:a+d=(178286+f.gap)
 rightSize:b=(178286+f.gap)+d
 range:d≤f.gap
theorem basis:Nonempty f.Basis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ (94428+2*f.gap)
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
  (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-(178286+f.gap),by omega,by omega,by omega⟩⟩
theorem one_simple_root{i:I}(hi:i∈f.misses z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i))∣f.missLoc z:=by
 exact locator_simple P1.node _ P1.node.injective hi
theorem simple_defect{i:I}(hi:i∈f.misses z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
   f.g z*f.missLoc z-C (f.r i)*f.missLoc z:=by
 intro hd
 rw[←sub_mul] at hd
 have hpr:=prime_X_sub_C (P1.node i)
 have hn:¬ Polynomial.X-C (P1.node i)∣f.g z-C (f.r i):=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_eq_zero]
  exact f.mem_misses.mp hi
 obtain⟨T,hT⟩:=dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
 rw[hT,mul_left_comm,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 have hc:=(hpr.dvd_or_dvd hd).resolve_left hn
 apply f.one_simple_root hi
 rw[hT]
 exact mul_dvd_mul_left _ hc
end Family
namespace Family.Basis
variable{f:Family}(b:f.Basis){z:K}
structure Locator(z:K) where
 L:Polynomial K
 M:Polynomial K
 smallL:Small b.a (178286+2*f.gap) L
 smallM:Small b.b (178286+2*f.gap) M
 numerator:f.g z*f.missLoc z=L*b.P+M*b.R
 denominator:f.missLoc z=L*b.Q+M*b.S
theorem exists_locator(hz:z∈f.labels):Nonempty (b.Locator z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.fits_matches z) (f.fits hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace Locator
variable{b}(h:b.Locator z)
theorem ne:h.L≠0∨h.M≠0:=by
 by_contra! hn
 exact f.miss_ne z (by rw[h.denominator,hn.1,hn.2,zero_mul,zero_add,zero_mul])
theorem at_miss{i:I}(hi:i∈f.misses z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.simple_defect hi
 rw[h.numerator,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end Locator
end Family.Basis
end Dew71
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewSplit71 -/
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:Family}{z:K}{b:f.Basis}
def translate(ρ:K →+* E)(u:E)(P:Polynomial K):=
 taylor u (P.map ρ)
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
theorem translate_degree:(translate ρ u P).natDegree=P.natDegree:=by
 rw[translate,natDegree_taylor,natDegree_map]
theorem translate_mul:translate ρ u (P*Q)=translate ρ u P*translate ρ u Q:=by
 rw[translate,Polynomial.map_mul,taylor_mul]
 rfl
theorem translate_sub:translate ρ u (P-Q)=translate ρ u P-translate ρ u Q:=by
 rw[translate,Polynomial.map_sub,map_sub]
 rfl
theorem translate_neg:translate ρ u (-P)= -translate ρ u P:=by
 rw[translate,Polynomial.map_neg,map_neg]
 rfl
theorem translate_eval(v:K):
  eval (ρ v-u) (translate ρ u P)=ρ (eval v P):=by
 rw[translate,taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
  eval_map_apply]
namespace Family
def hitLoc(f:Family)(z:K):=locator P1.node (f.hits z)
theorem cover(f:Family)(z:K):
  f.missLoc z*f.hitLoc z=locator P1.node univ:=by
 unfold missLoc hitLoc locator misses
 rw[mul_comm]
 exact prod_mul_prod_compl _ _
namespace Basis.Locator
variable(l:b.Locator z)
theorem splitL:b.P-f.g z*b.Q=f.hitLoc z*l.M:=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.numerator
theorem splitR:b.R-f.g z*b.S=f.hitLoc z*(-l.L):=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.numerator
theorem heightM:l.M.natDegree+b.d≤f.gap:=by
 have:=b.rightSize
 rcases l.smallM with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem heightL:l.L.natDegree≤f.gap+b.d:=by
 have:=b.leftSize
 rcases l.smallL with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem miss_proportional{i:I}(hi:i∈f.misses z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.miss_eval z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.at_miss hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.Locator
end Family
end
/- AtlasDewTaylor71 -/
section
open Polynomial Koala73.Protocol
open scoped Classical
variable{E:Type} [Field E]{d:Derivation ℤ E E}{ι:K →+* E}{u:E}
theorem translate_add(ι:K →+* E)(u:E)(p q:Polynomial K):
  translate ι u (p+q)=translate ι u p+translate ι u q:=by
 rw[translate,Polynomial.map_add,map_add];rfl
theorem translate_const(ι:K →+* E)(u:E)(a:K):
  translate ι u (C a)=C (ι a):=by rw[translate,Polynomial.map_C,taylor_C]
theorem translate_variable(ι:K →+* E)(u:E):
  translate ι u Polynomial.X=Polynomial.X+C u:=by
 rw[translate,Polynomial.map_X,taylor_X]
theorem mono_next{A:Type} [Field A](a:A)(n:ℕ):
  monomial (n+1) a=monomial n a*Polynomial.X:=by
 rw[←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]
theorem translated_derivative(hd:∀c,d (ι c)=0)(hu:d u=1)
  (p:Polynomial K)(i:ℕ):
  d ((translate ι u p).coeff i) =
   (i+1:E)*(translate ι u p).coeff (i+1):=by
 induction p using Polynomial.induction_on' generalizing i with
 | add p q hp hq=>
  rw[translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
 | monomial n a=>
  induction n generalizing i with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,translate_const]
   cases i<;>simp[hd]
  | succ n ih=>
   rw[mono_next,
    translate_mul,translate_variable,mul_add,coeff_add,coeff_add,coeff_mul_C,
    coeff_mul_C,coeff_mul_X]
   cases i with
   | zero=>
    rw[coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
    simp;ring
   | succ i=>
    rw[coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
    push_cast
    ring
theorem advance(d:Derivation ℤ E E)(a z y:E)(i:ℕ)
  (hi:(i+1:E)≠0)(hd:d z=(i+1:E)*y):
  (i+1:E)⁻¹*(a*d (a^i*z)-(i:E)*(d a)*(a^i*z))=a^(i+1)*y:=by
 rw[d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
 apply mul_left_cancel₀ hi
 rw[←mul_assoc,mul_inv_cancel₀ hi,one_mul]
 cases i with
 | zero=>simp
 | succ i=>
  rw[Nat.succ_sub_one,pow_succ,pow_succ]
  ring
end
/- AtlasDewFrame71 -/
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F J:Type} [Field E][Field F]{x w:J→E}{s:Finset J}
 {D a b n:ℕ}{P Q R S:Polynomial E}
def nodeAt(ρ:K →+* E)(u:E)(i:I):=ρ (P1.node i)-u
theorem nodeAt_inj(ρ:K →+* E)(u:E):Function.Injective (nodeAt ρ u):=
 fun _ _ h=>P1.node.injective (ρ.injective (sub_left_inj.mp h))
def move(ρ:K →+* E)(u:E):Polynomial K →+* Polynomial E:=
 (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)
theorem move_line(ρ:K →+* E)(u:E)(a:K):
  move ρ u (Polynomial.X-C a)=Polynomial.X-C (ρ a-u):=by
 have hm:∀P,move ρ u P=translate ρ u P:=fun _=>rfl
 rw[hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
  taylor_X,taylor_C,map_sub]
 ring
namespace Duo
def rebase(d:Duo x w s D)(T:Polynomial E →+* Polynomial F)
  (ρ:E →+* F)(y:J→F)
  (hdeg:∀U,(T U).natDegree=U.natDegree)
  (hline:∀i,T (Polynomial.X-C (x i))=Polynomial.X-C (y i))
  (heval:∀i U,eval (y i) (T U)=ρ (eval (x i) U)):
  Duo y (ρ ∘ w) s D where
 P:=T d.P
 Q:=T d.Q
 R:=T d.R
 S:=T d.S
 a:=d.a
 b:=d.b
 fitL:=by
  refine⟨by rw[hdeg];exact d.fitL.num,?_⟩
  rw[hdeg]
  exact d.fitL.den.imp_left fun h=>by rw[h,map_zero]
 fitR:=by
  refine⟨by rw[hdeg];exact d.fitR.num,?_⟩
  rw[hdeg]
  exact d.fitR.den.imp_left fun h=>by rw[h,map_zero]
 sum:=d.sum
 det:=by
  rw[←map_mul,←map_mul,←map_sub,d.det,locator,locator,map_prod]
  exact prod_congr rfl fun i _=>hline i
 left:=fun i hi=>by rw[heval,heval,d.left i hi,map_mul,Function.comp_apply]
 right:=fun i hi=>by rw[heval,heval,d.right i hi,map_mul,Function.comp_apply]
def lift(d:Duo x w s D)(ρ:E →+* F):Duo (ρ ∘ x) (ρ ∘ w) s D:=
 d.rebase (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _=>natDegree_map ρ)
  (fun i=>by
   change (Polynomial.X-C (x i)).map ρ=_
   rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
  (fun i _=>eval_map_apply ρ (x i))
def shift{w:I→K}{s:Finset I}(d:Duo P1.node w s D)
  (ρ:K →+* E)(u:E):Duo (nodeAt ρ u) (ρ ∘ w) s D:=
 d.rebase (move ρ u) ρ (nodeAt ρ u) (translate_degree ρ u)
  (fun i=>move_line ρ u (P1.node i)) (fun i U=>translate_eval ρ u U (P1.node i))
end Duo
theorem Fit.combine(h:Fit D a P Q)(g:Fit D b R S)(A B:Polynomial E)
  (ha:a+A.natDegree≤n)(hb:b+B.natDegree≤n):
  Fit D n (P*A+R*B) (Q*A+S*B):=by
 simpa only[sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg
theorem Matches.combine(h:Matches x w s P Q)(g:Matches x w s R S)
  (A B:Polynomial E):
  Matches x w s (P*A+R*B) (Q*A+S*B):=by
 intro i hi
 simp only[eval_add,eval_mul,h i hi,g i hi]
 ring
variable[Fintype J][DecidableEq J]
theorem drop_sites(hx:Function.Injective x)(h:Matches x w univ P Q)
  (hg:Fit D n P Q)(hq:Q≠0)(hs:∀i,i∈s↔eval (x i) Q≠0):
  ∃U V,P=locator x sᶜ*U∧Q=locator x sᶜ*V ∧
   Matches x w s U V∧Fit D (n-sᶜ.card) U V∧sᶜ.card≤n:=by
 obtain⟨V,hV⟩:=(locator_dvd x sᶜ hx (P:=Q)).mpr (fun i hi=>
  not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
 obtain⟨U,hU⟩:=(locator_dvd x sᶜ hx (P:=P)).mpr (fun i hi=>by
  rw[h i (mem_univ i),hV,eval_mul,(locator_eval x sᶜ hx i).mpr hi,zero_mul,mul_zero])
 have hne:V≠0:=fun hh=>hq (by rw[hV,hh,mul_zero])
 have hb:=hg.den.resolve_left hq
 rw[hV,natDegree_mul (locator_ne _ _) hne,locator_degree] at hb
 refine⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
 · intro i hi
   have hn:eval (x i) (locator x sᶜ)≠0:=fun e=>
    (mem_compl.mp ((locator_eval x sᶜ hx i).mp e)) hi
   apply mul_left_cancel₀ hn
   rw[←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
 · by_cases hu:U=0
   · rw[hu,natDegree_zero];omega
   have h':=hg.num
   rw[hU,natDegree_mul (locator_ne _ _) hu,locator_degree] at h'
   omega
end
/- AtlasDewResidual71 -/
section
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]{x w:J→E}
 {s:Finset J}{D n t k:ℕ}
namespace Duo
variable(d:Duo x w univ D)(g:Duo x w s D)(ρ:E →+* F)(A B:Polynomial F)
def mixP:Polynomial F:=d.P.map ρ*A+d.R.map ρ*B
def mixQ:Polynomial F:=d.Q.map ρ*A+d.S.map ρ*B
def retained:Finset J:=univ.filter fun i=>eval (ρ (x i)) (d.mixQ ρ A B)≠0
theorem mem_retained(i:J):i∈d.retained ρ A B↔
  eval (ρ (x i)) (d.mixQ ρ A B)≠0:=by simp only[retained,mem_filter,mem_univ,true_and]
structure Residual(d:Duo x w univ D) (g:Duo x w s D) (ρ:E →+* F)
  (A B:Polynomial F)(t:ℕ) where
 L:Polynomial F
 M:Polynomial F
 capL:L.natDegree≤t
 capM:M.natDegree≤t
 num:d.mixP ρ A B=locator (ρ ∘ x) sᶜ*(L*g.P.map ρ+M*g.R.map ρ)
 den:d.mixQ ρ A B=locator (ρ ∘ x) sᶜ*(L*g.Q.map ρ+M*g.S.map ρ)
 sites:∀i∈s,eval (ρ (x i)) (d.mixQ ρ A B)≠0
theorem residual(hx:Function.Injective x)(hg:g.a≤g.b)
  (ha:d.a+A.natDegree≤n)(hb:d.b+B.natDegree≤n)
  (hq:d.mixQ ρ A B≠0)(hs:s=d.retained ρ A B):
  ∃t,t+g.a+sᶜ.card=n∧Nonempty (d.Residual g ρ A B t):=by
 have hin:=ρ.injective.comp hx
 have htm:Matches (ρ ∘ x) (ρ ∘ w) univ (d.mixP ρ A B) (d.mixQ ρ A B):=
  (d.lift ρ).left.combine (d.lift ρ).right A B
 have htf:Fit D n (d.mixP ρ A B) (d.mixQ ρ A B):=
  (d.lift ρ).fitL.combine (d.lift ρ).fitR A B ha hb
 have hmem:∀i,i∈s↔eval ((ρ ∘ x) i) (d.mixQ ρ A B)≠0:=
  fun i=>hs.symm ▸ d.mem_retained ρ A B i
 obtain⟨U,V,hU,hV,hm,hf,hc⟩:=drop_sites hin htm htf hq hmem
 obtain⟨L,M,hL,hM,hu,hv⟩:=(g.lift ρ).solve hin hm hf
 change Small g.a (n-sᶜ.card) L at hL
 change Small g.b (n-sᶜ.card) M at hM
 have hne:L≠0∨M≠0:=by
  by_contra! hh
  apply hq
  rw[hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
 have hc':g.a≤n-sᶜ.card:=hne.elim (fun h=>hL.le h) (fun h=>hg.trans (hM.le h))
 refine⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi=>(hmem i).mp hi⟩⟩⟩
 · rcases hL with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rcases hM with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rw[hU,hu]
   rfl
 · rw[hV,hv]
   rfl
end Duo
end
end Dew71
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewConsecutive71 -/
section
open Polynomial
open scoped Classical
variable{E:Type} [Field E]{a b d k m n y:ℕ}
variable{V W L M R S A B:Polynomial E}
def Approx(V W:Polynomial E)(d y:ℕ)(L M:Polynomial E):Prop:=
 (L≠0∨M≠0)∧L.natDegree<y+d∧M.natDegree+d<y ∧
  Polynomial.X^(2*y)∣V*L+W*M
theorem small_power{f:Polynomial E}(hd:f.natDegree<n)
  (h:Polynomial.X^n∣f):f=0:=by
 by_contra hn
 have he:=Polynomial.natDegree_le_of_dvd h hn
 rw[natDegree_X_pow] at he
 exact hd.not_ge he
theorem order_cancel_degree{f g:Polynomial E}(hg:g≠0)
  (hd:g.natDegree+m≤n)(h:Polynomial.X^n∣g*f):
  Polynomial.X^m∣f:=by
 by_cases hf:f=0
 · rw[hf];exact dvd_zero _
 have h₁:n≤(g*f).rootMultiplicity 0:=
  (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
 rw[rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
 have h₂:g.rootMultiplicity 0≤g.natDegree:=by
  have hx:(Polynomial.X:Polynomial E)^(g.rootMultiplicity 0)∣g:=by
   simpa using ((le_rootMultiplicity_iff hg (a:=0)).mp le_rfl)
  simpa only[natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
 have h₃:m≤f.rootMultiplicity 0:=by omega
 simpa using (le_rootMultiplicity_iff hf).mp h₃
theorem same_ray(hv:¬ Polynomial.X∣V)
  (hL:Polynomial.X^n∣V*L+W*M)(hR:Polynomial.X^n∣V*R+W*S)
  (hs:L.natDegree+S.natDegree<n)(hr:M.natDegree+R.natDegree<n):
  L*S=M*R:=by
 apply sub_eq_zero.mp
 apply small_power (lt_of_le_of_lt (natDegree_sub_le _ _)
  (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
 apply prime_X.pow_dvd_of_dvd_mul_left n hv
 rw[show V*(L*S-M*R)=(V*L+W*M)*S-(V*R+W*S)*M by ring]
 exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)
namespace Approx
theorem nonzero(h:Approx V W d y L M)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W):
  L≠0∧M≠0:=by
 obtain⟨hne,hl,hm,hf⟩:=h
 constructor
 · intro h
   have hM:=hne.resolve_left (not_not.mpr h)
   rw[h,mul_zero,zero_add] at hf
   exact hM (small_power (by omega:M.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
 · intro h
   have hL:=hne.resolve_right (not_not.mpr h)
   rw[h,mul_zero,add_zero] at hf
   exact hL (small_power (by omega:L.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))
theorem next_ray(h:Approx V W d y L M)(h':Approx V W d (y+1) R S)
  (hv:¬Polynomial.X∣V):L*S=M*R:=by
 obtain⟨_,hl,hm,h₀⟩:=h
 obtain⟨_,hr,hs,h₁⟩:=h'
 exact same_ray hv h₀ ((pow_dvd_pow _ (by omega:2*y≤2*(y+1))).trans h₁)
  (by omega) (by omega)
theorem walk(h:Approx V W d a L M)(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃U T,Approx V W d b U T∧L*T=M*U:=by
 induction b,hab using Nat.le_induction with
 | base=>exact⟨L,M,h,mul_comm ..⟩
 | succ k ha ih=>
  obtain⟨U,T,hk,he⟩:=ih (fun y hy hy'=>all y hy (Nat.le_succ_of_le hy'))
  obtain⟨U',T',h'⟩:=all (k+1) (Nat.le_succ_of_le ha) le_rfl
  have hf:=hk.next_ray h' hv
  refine⟨U',T',h',?_⟩
  apply mul_left_cancel₀ (hk.nonzero hv hw).1
  linear_combination L*hf+U'*he
end Approx
theorem coprime_pair{L M:Polynomial E}(hl:L≠0)(hm:M≠0):
  ∃C A B:Polynomial E,C≠0∧A≠0∧B≠0 ∧
   IsCoprime A B∧L=C*A∧M=C*B:=by
 let C:=GCDMonoid.gcd L M
 have hc:C≠0:=gcd_ne_zero_of_right hm
 refine⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
  isCoprime_div_gcd_div_gcd hm,?_,?_⟩
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm
theorem coprime_ray(hc:IsCoprime A B)(ha:A≠0)(h:A*M=B*L):
  ∃C:Polynomial E,L=C*A∧M=C*B:=by
 have hd:A∣L:=hc.dvd_of_dvd_mul_left (by rw[←h];exact dvd_mul_right _ _)
 obtain⟨C,hC⟩:=hd
 refine⟨C,hC.trans (mul_comm _ _),?_⟩
 apply mul_left_cancel₀ ha
 rw[h,hC]
 ring
structure Primitive(V W:Polynomial E) (d x n:ℕ) where
 A:Polynomial E
 B:Polynomial E
 nonzeroA:A≠0
 nonzeroB:B≠0
 gcd:IsCoprime A B
 capA:A.natDegree≤x+d
 capB:B.natDegree+d≤x
 full:A.natDegree=x+d∨B.natDegree+d=x
 contact:Polynomial.X^n∣V*A+W*B
theorem consecutive(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃x,d≤x∧x<a∧Nonempty (Primitive V W d x (b+x)):=by
 obtain⟨L,M,h⟩:=all a le_rfl hab
 obtain⟨R,S,hb,he⟩:=h.walk hv hw hab all
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨hr,hs⟩:=hb.nonzero hv hw
 obtain⟨C,A,B,hc,ha,hb',cop,hL,hM⟩:=coprime_pair hl hm
 have h':A*S=B*R:=by
  apply mul_left_cancel₀ hc
  rw[←mul_assoc, ←mul_assoc, ←hL, ←hM]
  exact he
 obtain⟨C',hR,hS⟩:=coprime_ray cop ha h'
 have hc':C'≠0:=by
  intro h0
  apply hr
  rw[hR,h0,zero_mul]
 obtain⟨_,h₁,h₂,_⟩:=h
 obtain⟨_,h₃,h₄,h₅⟩:=hb
 rw[hL,natDegree_mul hc ha] at h₁
 rw[hM,natDegree_mul hc hb'] at h₂
 rw[hR,natDegree_mul hc' ha] at h₃
 rw[hS,natDegree_mul hc' hb'] at h₄
 let x:=max (A.natDegree-d) (B.natDegree+d)
 have hx:x=max (A.natDegree-d) (B.natDegree+d):=rfl
 refine⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
 apply order_cancel_degree hc' (by omega:C'.natDegree+(b+x)≤2*b)
 rw[show C'*(V*A+W*B)=V*R+W*S by rw[hR,hS];ring]
 exact h₅
namespace Primitive
variable{x:ℕ}(p:Primitive V W d x n)
theorem kernel(hv:¬Polynomial.X∣V)(hprec:2*x+k≤n)(hk:0<k):
  (L.natDegree<x+d+k∧M.natDegree+d<x+k ∧
   Polynomial.X^(2*x+k)∣V*L+W*M)↔
  ∃C:Polynomial E,C.natDegree<k∧L=C*p.A∧M=C*p.B:=by
 have hd:=p.capB
 have ha:=p.capA
 have hc:=(pow_dvd_pow Polynomial.X hprec).trans p.contact
 constructor
 · rintro ⟨hl,hm,hf⟩
   have ray:p.A*M=p.B*L:=same_ray hv hc hf (by omega) (by omega)
   obtain⟨C,hL,hM⟩:=coprime_ray p.gcd p.nonzeroA ray
   refine⟨C,?_,hL,hM⟩
   by_cases hC:C=0
   · simpa[hC] using hk
   rw[hL,natDegree_mul hC p.nonzeroA] at hl
   rw[hM,natDegree_mul hC p.nonzeroB] at hm
   have:=p.full
   omega
 · rintro ⟨C,hC,rfl,rfl⟩
   refine⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
   · have h':(C*p.B).natDegree≤C.natDegree+p.B.natDegree:=natDegree_mul_le
     omega
   · rw[show V*(C*p.A)+W*(C*p.B)=C*(V*p.A+W*p.B) by ring]
     exact dvd_mul_of_dvd_right hc _
end Primitive
end
/- AtlasDewTable71 -/
section
open Polynomial Matrix Finset
open scoped Classical
abbrev Col(a b:ℕ):=Fin a ⊕ Fin b
def index{a b:ℕ}:Col a b→ℕ:=Sum.elim Fin.val Fin.val
variable{R:Type} [CommRing R]{a b m k d n x:ℕ}
def shiftRow(V W:Polynomial R)(i:ℕ):Col a b→R:=
 Sum.elim (fun j=>(V*Polynomial.X^(j:ℕ)).coeff i)
  (fun j=>(W*Polynomial.X^(j:ℕ)).coeff i)
def tableau(V W:Polynomial R)(a b m:ℕ):Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i=>shiftRow V W i
def square(V W:Polynomial R)(a b:ℕ):Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i=>shiftRow V W (finSumFinEquiv i)
def leftPoly(v:Col a b→R):=Polynomial.ofFn a (v ∘ Sum.inl)
def rightPoly(v:Col a b→R):=Polynomial.ofFn b (v ∘ Sum.inr)
theorem row_sum(V:Polynomial R)(i:ℕ)(v:Fin a→R):
  ∑j:Fin a,(V*Polynomial.X^(j:ℕ)).coeff i*v j =
   (V*Polynomial.ofFn a v).coeff i:=by
 rw[ofFn_eq_sum_monomial,mul_sum,finsetSum_coeff]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_comm (C _), ←mul_assoc,coeff_mul_C]
theorem dot_row(V W:Polynomial R)(i:ℕ)(v:Col a b→R):
  shiftRow V W i ⬝ᵥ v=(V*leftPoly v+W*rightPoly v).coeff i:=by
 rw[dotProduct,Fintype.sum_sum_type,coeff_add]
 exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))
theorem zero_pair{v:Col a b→R}(hl:leftPoly v=0)(hr:rightPoly v=0):
  v=0:=by
 have h₁:v ∘ Sum.inl=0:=injective_ofFn a (hl.trans (ofFn_zero a).symm)
 have h₂:v ∘ Sum.inr=0:=injective_ofFn b (hr.trans (ofFn_zero b).symm)
 funext j
 cases j with
 | inl j=>exact congrFun h₁ j
 | inr j=>exact congrFun h₂ j
theorem tableau_kernel(V W:Polynomial R)(v:Col a b→R):
  tableau V W a b m *ᵥ v=0↔
   Polynomial.X^m∣V*leftPoly v+W*rightPoly v:=by
 rw[ X_pow_dvd_iff]
 constructor
 · intro h j hj
   rw[←dot_row]
   exact congrFun h (⟨j,hj⟩:Fin m)
 intro h
 funext i
 exact(dot_row _ _ i _).trans (h i i.isLt)
theorem square_kernel(V W:Polynomial R)(v:Col a b→R):
  square V W a b *ᵥ v=0↔
   Polynomial.X^(a+b)∣V*leftPoly v+W*rightPoly v:=by
 rw[ X_pow_dvd_iff]
 constructor
 · intro h j hj
   obtain⟨i,hi⟩:=(finSumFinEquiv (m:=a) (n:=b)).surjective ⟨j,hj⟩
   have hh:shiftRow V W (finSumFinEquiv i) ⬝ᵥ v=0:=congrFun h i
   rw[dot_row,hi] at hh
   exact hh
 intro h
 funext i
 exact(dot_row _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)
theorem shifted_product(V:Polynomial R)(v:Fin k→R):
  (Matrix.of (fun i:Fin a=>fun j:Fin k=>
   (V*Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v=toFn a (V*Polynomial.ofFn k v):=by
 funext i
 exact row_sum V i v
def shifts(A B:Polynomial R)(a b k:ℕ):Matrix (Col a b) (Fin k) R:=
 Matrix.of (Sum.elim
  (fun i j=>(A*Polynomial.X^(j:ℕ)).coeff i)
  (fun i j=>(B*Polynomial.X^(j:ℕ)).coeff i))
theorem read_left(A B:Polynomial R)(v:Fin k→R)(h:A.natDegree+k≤a):
  leftPoly (shifts A B a b k *ᵥ v)=A*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,leftPoly]
 unfold leftPoly
 change Polynomial.ofFn a ((Matrix.of fun i:Fin a=>fun j:Fin k=>
  (A*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[shifted_product]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
theorem read_right(A B:Polynomial R)(v:Fin k→R)(h:B.natDegree+k≤b):
  rightPoly (shifts A B a b k *ᵥ v)=B*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,rightPoly]
 unfold rightPoly
 change Polynomial.ofFn b ((Matrix.of fun i:Fin b=>fun j:Fin k=>
  (B*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[shifted_product]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
section
variable{E:Type} [Field E]{V W:Polynomial E}{y:ℕ}
theorem approx_of_singular(hy:d<y)(hs:(square V W (y+d) (y-d)).det=0):
  ∃L M,Approx V W d y L M:=by
 obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hs
 rw[square_kernel,show y+d+(y-d)=2*y by omega] at h
 refine⟨leftPoly v,rightPoly v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
 · by_contra! hn
   exact hv (zero_pair hn.1 hn.2)
 · have he:(rightPoly v).natDegree<y-d:=ofFn_natDegree_lt (by omega) _
   omega
theorem jet_of_square_run{l u:ℕ}(hd:d<l)(h:l≤u)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hs:∀y,l≤y→y≤u→(square V W (y+d) (y-d)).det=0):
  ∃x,d≤x∧x<l∧Nonempty (Primitive V W d x (u+x)):=
 consecutive hv hw h (fun y hl hu=>
  approx_of_singular (hd.trans_le hl) (hs y hl hu))
end
end
end Dew71
end
end
/- AtlasDewStack71 -/
section
set_option maxRecDepth 13000
noncomputable section
namespace Dew71
open Matrix Module
open scoped Classical
variable{I J U E R:Type} [Fintype I][Fintype J][Fintype U]
 [DecidableEq I][DecidableEq J][CommRing R][Field E]
def stackDet(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):R:=
 ((fromRows M N).submatrix id e).det
theorem stack_factor(e:(I ⊕ J) ≃ U)
  (M:Matrix I U E)(A:Matrix U J E)
  (H:∀v,M *ᵥ v=0↔ ∃w,A *ᵥ w=v)
  (Hin:∀v,A *ᵥ v=0→v=0):
  ∃c:E,c≠0∧ ∀N:Matrix J U E,stackDet e M N=c*(N*A).det:=by
 have ker:LinearMap.ker M.mulVecLin=LinearMap.range A.mulVecLin:=by
  ext v
  exact H v
 have surj:Function.Surjective M.mulVec:=by
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hd:=M.mulVecLin.finrank_range_add_finrank_ker
  have hp:=A.mulVecLin.finrank_range_le
  have ht:=Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw[ker,Module.finrank_pi] at hd
  rw[Module.finrank_pi] at hp ht ⊢
  have he:=Fintype.card_congr e
  rw[Fintype.card_sum] at he
  omega
 obtain⟨B,hB⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
 have hA:M*A=0:=by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw[zero_mulVec,←mulVec_mulVec]
  exact(H _).mpr ⟨_,rfl⟩
 let T:=(fromCols B A).submatrix e id
 have hT:T.det≠0:=by
  intro hd
  obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hx:fromCols B A *ᵥ v=0:=by
   funext i
   obtain⟨j,rfl⟩:=e.surjective i
   exact congrFun h j
  rw[fromCols_mulVec] at hx
  have h1:=congrArg (fun z=>M *ᵥ z) hx
  change M *ᵥ (_+_)=M *ᵥ 0 at h1
  rw[mulVec_add,mulVec_mulVec,mulVec_mulVec,hA,hB,one_mulVec,
   zero_mulVec,add_zero,mulVec_zero] at h1
  rw[h1,mulVec_zero,zero_add] at hx
  have h2:=Hin _ hx
  apply hv
  funext i
  cases i with
  | inl i=>exact congrFun h1 i
  | inr j=>exact congrFun h2 j
 refine⟨T.det⁻¹,inv_ne_zero hT,fun N=> ?_⟩
 apply mul_left_cancel₀ hT
 rw[←mul_assoc,mul_inv_cancel₀ hT,one_mul]
 rw[mul_comm,stackDet,←Matrix.det_mul]
 unfold T
 rw[submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
  det_fromBlocks_zero₁₂,det_one,one_mul]
end Dew71
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewRect71 -/
section
open Polynomial Matrix
open scoped Classical
variable{E:Type} [Field E]{V W:Polynomial E}{x d a b m k n:ℕ}
theorem same_pair{v w:Col a b→E}(l:leftPoly v=leftPoly w)
  (r:rightPoly v=rightPoly w):v=w:=by
 have hl:v ∘ Sum.inl=w ∘ Sum.inl:=injective_ofFn a l
 have hr:v ∘ Sum.inr=w ∘ Sum.inr:=injective_ofFn b r
 funext j
 cases j with
 | inl j=>exact congrFun hl j
 | inr j=>exact congrFun hr j
namespace Primitive
variable(p:Primitive V W d x n)
theorem shift_injective(ha:a=x+d+k)(v:Fin k→E)
  (h:shifts p.A p.B a b k *ᵥ v=0):v=0:=by
 have h':p.A*ofFn k v=0:=by
  rw[←read_left (b:=b) p.A p.B v
   (show p.A.natDegree+k≤a from by have:=p.capA;omega),h]
  exact ofFn_zero _
 exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.nonzeroA |>.trans
  (ofFn_zero _).symm)
theorem rectangular(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(v:Col a b→E):
  tableau V W a b m *ᵥ v=0↔ ∃w,shifts p.A p.B a b k *ᵥ w=v:=by
 have hd:=p.capB
 have hl:p.A.natDegree+k≤a:=by have:=p.capA;omega
 have hr:p.B.natDegree+k≤b:=by omega
 rw[tableau_kernel,hm]
 have H:=p.kernel (L:=leftPoly v) (M:=rightPoly v) hv (by omega) hk
 constructor
 · intro h
   have h₁:(leftPoly v).natDegree<a:=ofFn_natDegree_lt (by omega) _
   have h₂:(rightPoly v).natDegree<b:=ofFn_natDegree_lt (by omega) _
   obtain⟨C,hc,hA,hB⟩:=H.mp ⟨by omega,by omega,h⟩
   refine⟨toFn k C,same_pair ?_ ?_⟩
   · rw[read_left _ _ _ hl,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hA,mul_comm]
   · rw[read_right _ _ _ hr,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hB,mul_comm]
 rintro ⟨w,hw⟩
 refine(H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
 · rw[←hw,read_left _ _ _ hl,mul_comm]
 · rw[←hw,read_right _ _ _ hr,mul_comm]
theorem multiplier(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(e:(Fin m ⊕ Fin k) ≃ Col a b):
  ∃c:E,c≠0∧ ∀N:Matrix (Fin k) (Col a b) E,
   stackDet e (tableau V W a b m) N=c*(N*shifts p.A p.B a b k).det:=
 stack_factor e _ _ (p.rectangular hv ha hb hm hp hk) (p.shift_injective ha)
end Primitive
end
/- AtlasDewDen71 -/
section
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]
 {x w:J→E}{D n t d k:ℕ}{ρ:E →+* F}
 {V W A B:Polynomial F}
namespace Duo
variable(g:Duo x w univ D)
theorem unit_at_zero(hx:∀i,x i≠0):
  eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R≠0:=by
 rw[←eval_mul,←eval_mul,←eval_sub,g.det,locator,eval_prod]
 exact prod_ne_zero_iff.mpr fun i _=>by
  rw[eval_sub,eval_X,eval_C,zero_sub]
  exact neg_ne_zero.mpr (hx _)
theorem mix_independent(hx:∀i,x i≠0)
  (hp:eval 0 (g.mixP ρ A B)=0)(hq:eval 0 (g.mixQ ρ A B)=0):
  eval 0 A=0∧eval 0 B=0:=by
 let D:=g.lift ρ
 have hh:=D.unit_at_zero (fun i=>(map_ne_zero_iff ρ ρ.injective).mpr (hx i))
 change eval 0 (D.P*A+D.R*B)=0 at hp
 change eval 0 (D.Q*A+D.S*B)=0 at hq
 rw[eval_add,eval_mul,eval_mul] at hp hq
 constructor
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.S*hp-eval 0 D.R*hq
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.P*hq-eval 0 D.Q*hp
theorem mix_degree(ρ:E →+* F)(A B:Polynomial F)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.mixQ ρ A B≠0):
  (g.mixQ ρ A B).natDegree+D≤n:=by
 have H:Fit D n (g.mixP ρ A B) (g.mixQ ρ A B):=
  (g.lift ρ).fitL.combine (g.lift ρ).fitR A B ha hb
 exact H.den.resolve_left hq
theorem active(hx:Function.Injective x)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.mixQ ρ A B≠0)(hn:n<Fintype.card J+D):
  (g.retained ρ A B).Nonempty:=by
 by_contra hempty
 have hall (i:J) (_:i∈(univ:Finset J)):eval ((ρ ∘ x) i) (g.mixQ ρ A B)=0:=
  not_not.mp fun h=>hempty ⟨i,(g.mem_retained _ _ _ _).mpr h⟩
 have hh:=Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
  (ρ.injective.comp hx).injOn hall
 rw[card_univ] at hh
 have:=g.mix_degree _ _ _ ha hb hq
 omega
end Duo
theorem Primitive.mix_nonzero(p:Primitive V W d t n)(g:Duo x w univ D)
  (ρ:E →+* F)(u:F)(hx:∀i,x i≠0)(hn:0<n)
  (hv:eval 0 V=eval 0 (g.P.map ρ)-u*eval 0 (g.Q.map ρ))
  (hw:eval 0 W=eval 0 (g.R.map ρ)-u*eval 0 (g.S.map ρ)):
  g.mixQ ρ p.A p.B≠0:=by
 have hc:eval 0 (V*p.A+W*p.B)=0:=by
  obtain⟨G,hG⟩:=p.contact
  rw[hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
 rw[eval_add,eval_mul,eval_mul,hv,hw] at hc
 intro h
 have hq:eval 0 (g.mixQ ρ p.A p.B)=0:=by rw[h,eval_zero]
 have hp:eval 0 (g.mixP ρ p.A p.B)=0:=by
  unfold Duo.mixQ at hq
  unfold Duo.mixP
  rw[eval_add,eval_mul,eval_mul] at hq ⊢
  linear_combination hc+u*hq
 obtain⟨hA,hB⟩:=g.mix_independent hx hp hq
 obtain⟨L,M,hLM⟩:=p.gcd
 have he:=congrArg (eval (0:F)) hLM
 rw[eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
 exact zero_ne_one he
end
/- AtlasDewPrice71 -/
section
open Finset
open scoped Classical
variable{x d m a b k e:ℕ}
def ladder(m:ℕ):= ∑i:Fin m,i.val
def baseWeight(a b:ℕ):= ∑j:Col a b,index j
def tailWeight(e k:ℕ):=k*e+ladder k
def tariff(d x k e:ℕ):=x*x-d*d+k*e
theorem ladder_eq(m:ℕ):2*ladder m+m=m*m:=by
 rw[ladder,Fin.sum_univ_eq_sum_range (fun i=>i),mul_comm,sum_range_id_mul_two]
 cases m<;>simp only[Nat.succ_sub_one,Nat.zero_sub]<;>ring
theorem base_eq(a b:ℕ):baseWeight a b=ladder a+ladder b:=by
 rw[baseWeight,Fintype.sum_sum_type]
 rfl
theorem sum_lower(s:Finset ℕ):
  s.card*s.card≤2*(∑i∈s,i)+s.card:=by
 induction s using Finset.induction_on_max with
 | empty=>simp
 | insert i s h ih=>
  have hn:i∉s:=fun hi=>(h _ hi).false
  have hs:s⊆range i:=fun j hj=>mem_range.mpr (h j hj)
  have hc:s.card≤ i:=by simpa using card_le_card hs
  rw[card_insert_of_notMem hn,sum_insert hn]
  nlinarith only[hc,ih]
theorem tail_le(f:Fin k→Fin (e+k))(hf:Function.Injective f):
  (∑i,(f i).val)≤tailWeight e k:=by
 let g:=fun i=>e+k-1-(f i).val
 have hg:Function.Injective g:=by
  intro i j h
  apply hf
  apply Fin.ext
  unfold g at h
  have:=(f i).isLt
  have:=(f j).isLt
  omega
 have hlo:=sum_lower (univ.image g)
 rw[card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
 have ht:(∑i,(f i).val)+(∑i,g i)+k=k*(e+k):=by
  have ht:(∑i,((f i).val+g i+1))= ∑_:Fin k,(e+k):=by
   exact sum_congr rfl fun i _=>by unfold g;have:=(f i).isLt;omega
  simpa[sum_add_distrib] using ht
 unfold tailWeight
 nlinarith only[hlo,ht,ladder_eq k]
theorem price_identity(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hd:d≤x)(e:ℕ):
  ladder m+tailWeight e k=baseWeight a b+tariff d x k e:=by
 rw[base_eq,tailWeight,tariff]
 have hx:x*x-d*d+d*d=x*x:=Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
 have ha₂:=congrArg (fun i:ℕ=>i*i) ha
 have hm₂:=congrArg (fun i:ℕ=>i*i) hm
 have hb':b*b+2*d*(x+k)=(x+k)*(x+k)+d*d:=by
  rw[←hb]
  ring
 nlinarith only[hx,ha,hb,hm,ha₂,hm₂,hb',ladder_eq a,ladder_eq b,
  ladder_eq m,ladder_eq k]
theorem square_identity(hd:d≤x):
  ladder (x+d+(x-d))=baseWeight (x+d) (x-d)+(x*x-d*d):=by
 have h:=price_identity (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
  (by omega) (by omega) (by omega) hd 0
 simpa[tailWeight,tariff,show ladder 0=0 by simp[ladder]] using h
end
/- AtlasDewWeight71 -/
section
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ I:Type} [Field E][Fintype I][DecidableEq I]{w:σ→ℕ}
 {c s n d x a b r q i j:ℕ}
def Priced(w:σ→ℕ)(c s i j:ℕ)(p:MvPolynomial σ E):Prop:=
 p≠0→j≤ i∧WeightCap w ((i-j)*c+s) p
theorem price_det{M:Matrix I I (MvPolynomial σ E)}(u v h:I→ℕ)
  (hh:∀i j,Priced w c (h i) (u i) (v j) (M i j))
  (hu:(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q):
  WeightCap w (r*c+q) M.det:=by
 rw[det_apply']
 refine WeightCap.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
 refine WeightCap.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he]
   exact WeightCap.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply(WeightCap.prod (fun i _=>(hc i).2)).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
structure Budget(w:σ→ℕ) (c s n:ℕ) (V W:Polynomial (MvPolynomial σ E)):Prop where
 left:∀i<n,WeightCap w (i*c+s) (V.coeff i)
 right:∀i<n,WeightCap w (i*c+s) (W.coeff i)
variable{V W:Polynomial (MvPolynomial σ E)}
theorem price_shift(h:∀i<n,WeightCap w (i*c+s) (V.coeff i))(hi:i<n):
  Priced w c s i j ((V*Polynomial.X^j).coeff i):=by
 rw[coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,h _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem Budget.row(h:Budget w c s n V W)(hi:i<n)(j:Col a b):
  Priced w c s i (index j) (shiftRow V W i j):=by
 cases j with
 | inl j=>exact price_shift h.left hi
 | inr j=>exact price_shift h.right hi
theorem Budget.square(h:Budget w c s n V W)(hd:d≤x)(hn:2*x≤n):
  WeightCap w ((x*x-d*d)*c+2*x*s) (Dew71.square V W (x+d) (x-d)).det:=by
 refine price_det (fun i=>(finSumFinEquiv i).val) index (fun _=>s)
  (fun i j=>h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
 · rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact le_of_eq ((square_identity hd).trans (add_comm _ _))
 · rw[sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul,show x+d+(x-d)=2*x by omega]
end
/- AtlasDewPanel71 -/
section
open Polynomial Matrix Finset
open scoped Classical
variable{R E:Type} [CommRing R][Field E]{m n a b k:ℕ}
 {φ:R →+* E}{D:R}{V W:Polynomial R}{P Q:Polynomial E}
structure Presents(φ:R →+* E) (D:R) (V W:Polynomial R)
  (P Q:Polynomial E)(m:ℕ):Prop where
 unit:φ D≠0
 left:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i
 right:∀i< m,φ (W.coeff i)=(φ D)^i*Q.coeff i
def panel(D:R)(V W:Polynomial R)(a b m:ℕ):
  Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i j=>D^index j*shiftRow V W i j
def weighed(D:R)(V W:Polynomial R)(a b:ℕ):
  Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i j=>D^index j*square V W a b i j
theorem det_weighed:
  (weighed D V W a b).det =
   (∏j:Col a b,D^index j)*(square V W a b).det:=
 Matrix.det_mul_row _ _
theorem short_shift(h:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i)
  {i:ℕ}(hi:i< m)(j:ℕ):
  φ (D^j*(V*Polynomial.X^j).coeff i) =
   (φ D)^i*(P*Polynomial.X^j).coeff i:=by
 rw[coeff_mul_X_pow',coeff_mul_X_pow',map_mul,map_pow]
 by_cases hh:j≤ i
 · rw[ite_eq_left hh,ite_eq_left hh,h _ (by omega),←mul_assoc,←pow_add,Nat.add_sub_of_le hh]
 rw[ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]
namespace Presents
variable(h:Presents φ D V W P Q n)
include h in
theorem row{i:ℕ}(hi:i<n)(j:Col a b):
  φ (D^index j*shiftRow V W i j)=(φ D)^i*shiftRow P Q i j:=by
 cases j with
 | inl j=>exact short_shift h.left hi j
 | inr j=>exact short_shift h.right hi j
include h in
theorem square_det(hn:a+b≤n):
  φ (∏j:Col a b,D^index j)*φ (square V W a b).det =
   (∏i:Col a b,(φ D)^(finSumFinEquiv i).val)*(square P Q a b).det:=by
 rw[←map_mul, ←det_weighed,RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j
include h in
theorem square_zero(hn:a+b≤n):
  φ (square V W a b).det=0↔(square P Q a b).det=0:=by
 have hd₁:φ (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 have hd₂:(∏i:Col a b,(φ D)^(finSumFinEquiv i).val)≠0:=
  prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 have hc:=congrArg (· = 0) (h.square_det hn)
 simpa only[mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc
include h in
theorem stack_det(hn:m≤n)(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (N:Matrix (Fin k) (Col a b) R):
  φ (stackDet e (panel D V W a b m) N) =
   (∏i:Fin m,(φ D)^i.val)*stackDet e (tableau P Q a b m) (N.map φ):=by
 let v:Fin m ⊕ Fin k→E:=Sum.elim (fun i=>(φ D)^i.val) (fun _=>1)
 have hp:(∏i:Fin m,(φ D)^i.val)= ∏i,v i:=by
  simp[Fintype.prod_sum_type,v]
 rw[hp,stackDet,stackDet,RingHom.map_det, ←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>exact h.row (i.isLt.trans_le hn) (e j)
 | inr i=>
  change φ (N i (e j))=1*φ (N i (e j))
  simp
end Presents
end
/- AtlasDewLaplace71 -/
section
open Matrix Finset
open scoped Classical
variable{R I J U V:Type} [CommRing R][Fintype I][Fintype J][Fintype V]
 [DecidableEq I][DecidableEq J]
theorem stack_transpose(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):
  stackDet e M N=((fromRows M N).submatrix id e).transpose.det:=
 (det_transpose _).symm
theorem stack_sum(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (B:Matrix J V R)(A:Matrix V U R):
  stackDet e M (B*A) =
   ∑f:J→V,(∏i,B i (f i))*stackDet e M (A.submatrix f id):=by
 simp only[stack_transpose,det_apply',transpose_apply,submatrix_apply,id_eq,
  Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
 simp_rw [prod_univ_sum (fun _:J=>(univ:Finset V)) (fun j v=>B j v*A v _),
  Fintype.piFinset_univ,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun f _=> ?_
 refine sum_congr rfl fun π _=> ?_
 rw[prod_mul_distrib]
 ring
omit [Fintype V] in
theorem stack_repeat(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (A:Matrix V U R){f:J→V}(h:¬Function.Injective f):
  stackDet e M (A.submatrix f id)=0:=by
 unfold Function.Injective at h
 push Not at h
 obtain⟨i,j,he,hij⟩:=h
 have hne:(Sum.inr i:I ⊕ J)≠Sum.inr j:=fun hh=>hij (Sum.inr.inj hh)
 unfold stackDet
 apply Matrix.det_zero_of_row_eq hne
 funext l
 simp only[submatrix_apply,id_eq,fromRows_apply_inr,he]
end
/- AtlasDewTail71 -/
section
open Polynomial Matrix Finset
open scoped Classical
variable{E:Type} [Field E]{m n a b k:ℕ}
def pairColumns(U V:Polynomial E){a b:ℕ}:Col a b→ Polynomial E:=
 Sum.elim (fun j=>U*Polynomial.X^(j:ℕ)) (fun j=>V*Polynomial.X^(j:ℕ))
def completion(U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)(a b:ℕ):
  Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>L i (pairColumns U V j)
def jetRow(c:E)(i:ℕ):Polynomial E →ₗ[E] E:=
 lcoeff E i ∘ₗ taylor c
def jetBlock(P:Polynomial E)(c:E)(k:ℕ):Matrix (Fin k) (Fin k) E:=
 Matrix.of fun i j=>(taylor c (P*Polynomial.X^(j:ℕ))).coeff i
theorem block_det(P:Polynomial E)(c:E)(k:ℕ):
  (jetBlock P c k).det=(eval c P)^k:=by
 let L:=Matrix.of fun i j:Fin k=>(taylor c P*Polynomial.X^(j:ℕ)).coeff i
 let U:=Matrix.of fun i j:Fin k=>(taylor c (Polynomial.X^(j:ℕ):Polynomial E)).coeff i
 have hL:L.IsLowerTriangular:=by
  intro i j h
  change i.val<j.val at h
  rw[show L i j=_ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
 have hU:U.IsUpperTriangular:=by
  intro i j h
  change j.val< i.val at h
  exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor,natDegree_X_pow];exact h)
 have mU (i:Fin k):U i i=1:=by
  have h:=coeff_taylor_natDegree c (Polynomial.X^(i:ℕ):Polynomial E)
  rw[natDegree_X_pow,leadingCoeff_X_pow] at h
  exact h
 have mL (i:Fin k):L i i=eval c P:=by
  dsimp only[L,Matrix.of_apply]
  rw[coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero]
 have h:jetBlock P c k=L*U:=by
  ext i j
  rw[Matrix.mul_apply,jetBlock,Matrix.of_apply,taylor_mul]
  change _= ∑r:Fin k,(taylor c P*Polynomial.X^(r:ℕ)).coeff i *
   toFn k (taylor c (Polynomial.X^(j:ℕ):Polynomial E)) r
  rw[row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
   (by rw[natDegree_taylor,natDegree_X_pow];exact j.isLt)]
 rw[h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
 simp[mL,mU]
theorem functional_sum(L:Polynomial E →ₗ[E] E)(P:Polynomial E)(v:Fin a→E):
  ∑j:Fin a,L (P*Polynomial.X^(j:ℕ))*v j =
   L (P*Polynomial.ofFn a v):=by
 rw[ofFn_eq_sum_monomial,mul_sum,map_sum]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_left_comm, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
theorem functional_pair(L:Polynomial E →ₗ[E] E)(U V:Polynomial E)
  (v:Col a b→E):
  (fun j=>L (pairColumns U V j)) ⬝ᵥ v=L (U*leftPoly v+V*rightPoly v):=by
 rw[dotProduct,Fintype.sum_sum_type,map_add]
 exact congrArg₂ (· + ·) (functional_sum L U (v ∘ Sum.inl)) (functional_sum L V (v ∘ Sum.inr))
theorem completion_mul(A B U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)(i j:Fin k):
  (completion U V L a b*shifts A B a b k) i j =
   L i ((U*A+V*B)*Polynomial.X^(j:ℕ)):=by
 let v:=(shifts A B a b k).col j
 have hA:leftPoly v=A*Polynomial.X^(j:ℕ):=by
  change ofFn a (toFn a (A*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 have hB:rightPoly v=B*Polynomial.X^(j:ℕ):=by
  change ofFn b (toFn b (B*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 change (fun j=>L i (pairColumns U V j)) ⬝ᵥ v=_
 rw[functional_pair,hA,hB,add_mul,mul_assoc,mul_assoc V]
theorem jet_completion(A B U V:Polynomial E)(c:E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b):
  (completion U V (fun i:Fin k=>jetRow c i) a b*shifts A B a b k).det =
   (eval c (U*A+V*B))^k:=by
 rw[←block_det]
 congr 1
 ext i j
 exact completion_mul A B U V _ ha hb i j
end
/- AtlasDewDefect71 -/
section
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical
variable{E σ I J U V:Type} [Field E][Fintype I][DecidableEq I]
 [Fintype J][DecidableEq J][Fintype U][Fintype V]
 {d m:ℕ}{a:σ→E}
local notation "R" => MvPolynomial σ E
theorem rank_defect{M:Matrix I I R}(P:U→I→E)(Q:U→I→E)
  (h:∀i j,MvPolynomial.eval a (M i j)= ∑l,P l i*Q l j)
  (he:Fintype.card U+m≤Fintype.card I):
  M.det∈thick a m:=by
 let v:=(Fintype.equivFin I).symm
 let u:=(Fintype.equivFin U).symm
 rw[←det_submatrix_equiv_self v M]
 refine Koala73.Window.defect (fun l i=>P (u l) (v i))
  (fun l j=>Q (u l) (v j)) (fun i j=> ?_) he
 rw[submatrix_apply,h]
 exact(Equiv.sum_comp u (fun l=>P l (v i)*Q l (v j))).symm
theorem coefficient_identity(L:Polynomial E →ₗ[E] E){P:Polynomial E}
  (h:P.natDegree<d):
  L P= ∑i:Fin d,L (Polynomial.X^(i:ℕ))*P.coeff i:=by
 conv=>lhs;rw[←ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
 rw[map_sum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
 rfl
theorem row_defect{M:Matrix I I R}(L:I→ Polynomial E →ₗ[E] E)(P:I→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  M.det∈thick a m:=by
 refine rank_defect (fun (l:Fin d) i=>L i (Polynomial.X^(l:ℕ)))
  (fun l j=>(P j).coeff l) (fun i j=> ?_) (by rwa[Fintype.card_fin])
 rw[h]
 exact coefficient_identity _ (hp _)
theorem stack_defect(e:(I ⊕ J) ≃ V){M:Matrix I V R}(N:Matrix J V R)
  (L:I→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  stackDet e M N∈thick a m:=by
 let A:Fin d ⊕ J→I ⊕ J→E:=Sum.elim
  (fun l=>Sum.elim (fun i=>L i (Polynomial.X^(l:ℕ))) (fun _=>0))
  (fun l=>Sum.elim (fun _=>0) (fun j=>if l=j then 1 else 0))
 let B:Fin d ⊕ J→I ⊕ J→E:=Sum.elim (fun l j=>(P (e j)).coeff l)
  (fun i j=>MvPolynomial.eval a (N i (e j)))
 refine rank_defect A B (fun i j=> ?_) (by simp only[Fintype.card_sum,Fintype.card_fin];omega)
 cases i with
 | inl i=>
  change MvPolynomial.eval a (M i (e j))=_
  rw[h,Fintype.sum_sum_type]
  simp only[A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
  exact coefficient_identity _ (hp _)
 | inr i=>
  change MvPolynomial.eval a (N i (e j))=_
  simp[A,B,Fintype.sum_sum_type,ite_mul]
theorem stack_full_defect(e:(I ⊕ J) ≃ V){M:Matrix I V R}{N:Matrix J V R}
  (L:I→ Polynomial E →ₗ[E] E)(W:J→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hw:∀i j,MvPolynomial.eval a (N i j)=W i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I+Fintype.card J):
  stackDet e M N∈thick a m:=by
 refine row_defect (Sum.elim L W) (P ∘ e) (fun i j=> ?_) (fun j=>hp _)
  (by rwa[Fintype.card_sum])
 cases i with
 | inl i=>exact h i _
 | inr i=>exact hw i _
end
end Dew71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewOrder71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E]{m n a b k d r:ℕ}{s:σ→E}
variable{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}{P Q H:Polynomial E}
def factorRow(c:E)(H:Polynomial E)(i:ℕ):Polynomial E →ₗ[E] E:=
 c^i•(lcoeff E i ∘ₗ LinearMap.mulLeft E H)
structure Short(P Q:Polynomial E) (a b d:ℕ):Prop where
 left:P.natDegree+a≤d
 right:Q.natDegree+b≤d
theorem Short.bound(h:Short P Q a b d)(j:Col a b):
  (pairColumns P Q j).natDegree<d:=by
 cases j with
 | inl j=>
  change (P*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.left;omega)
 | inr j=>
  change (Q*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.right;omega)
namespace Trace
theorem factors(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  {i:ℕ}(hi:i<n)(j:Col a b):
  MvPolynomial.eval s (D^index j*shiftRow V W i j) =
   factorRow (MvPolynomial.eval s D) H i (pairColumns P Q j):=by
 rw[h.row hi]
 cases j with
 | inl j=>
  change _*((H*P)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(P*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
 | inr j=>
  change _*((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(Q*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
theorem square_order(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:a+b≤n)(hd:Short P Q a b d)(he:d+r≤a+b):
  (square V W a b).det∈thick s r:=by
 have hne:MvPolynomial.eval s (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 apply Koala73.Window.cancel hne
 rw[←det_weighed]
 refine row_defect (fun i=>factorRow (MvPolynomial.eval s D) H (finSumFinEquiv i))
  (pairColumns P Q) (fun i j=>factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
  hd.bound (by simpa using he)
theorem stack_order(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(N:Matrix (Fin k) (Col a b) (MvPolynomial σ E)):
  stackDet e (panel D V W a b m) N∈thick s r:=by
 refine stack_defect e N (fun i=>factorRow (MvPolynomial.eval s D) H i)
  (pairColumns P Q) (fun i j=>factors h (i.isLt.trans_le hn) _) hd.bound ?_
 simpa using he
theorem miss_order(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m+k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(c:E):
  stackDet e (panel D V W a b m)
   ((completion P Q (fun i:Fin k=>jetRow c i) a b).map MvPolynomial.C) ∈
    thick s r:=by
 refine stack_full_defect e (fun i=>factorRow (MvPolynomial.eval s D) H i)
  (fun i=>jetRow c i) (pairColumns P Q) (fun i j=>factors h (i.isLt.trans_le hn) _)
  (fun i j=> ?_) hd.bound (by simpa using he)
 rw[Matrix.map_apply,MvPolynomial.eval_C]
 rfl
end Trace
end Dew71
end
end
/- AtlasDewCommon71 -/
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r:ℕ}{s:σ→E}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def Near(φ:MvPolynomial σ E →+* F)(s:σ→E)(n:ℕ)
  (P:MvPolynomial σ E):Prop:=
 P∈RingHom.ker φ⊔thick s n
theorem Near.cancel{p q:MvPolynomial σ E}(h:Near φ s n (q*p))
  (hu:MvPolynomial.eval s q≠0):Near φ s n p:=by
 induction n with
 | zero=>
  apply Ideal.mem_sup_right
  exact in_thick.mpr fun i hi=>(Nat.not_lt_zero _ hi).elim
 | succ n ih=>
  have h₀:=ih ((sup_le_sup_left (thick_anti s (Nat.le_succ n)) _) h)
  have hv:MvPolynomial.C (MvPolynomial.eval s q)-q∈thick s 1:=by
   rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
  obtain⟨u,hu',v,hv',he⟩:=Submodule.mem_sup.mp h₀
  have h₁:Near φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)):=by
   rw[←he,add_mul]
   exact Submodule.mem_sup.mpr
    ⟨_,Ideal.mul_mem_right _ _ hu',_,thick_mul hv' hv,rfl⟩
  have h₂:=Ideal.mul_mem_left (RingHom.ker φ⊔thick s (n+1))
   (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
  rwa[mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
   map_one,one_mul] at h₂
theorem near_of_equal{p q:MvPolynomial σ E}
  (he:φ p=φ q)(h:q∈thick s n):Near φ s n p:=by
 have hh:p-q∈RingHom.ker φ:=by rw[RingHom.mem_ker,map_sub,he,sub_self]
 exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩
structure Common(φ:MvPolynomial σ E →+* F) (ρ:E →+* F)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(D:MvPolynomial σ E)
  (P Q:Polynomial (MvPolynomial σ E))(A B:Polynomial F) where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 unit:φ D≠0
 capA:A.natDegree+k≤a
 capB:B.natDegree+k≤b
 c:F
 ne:c≠0
 mul:∀N:Matrix (Fin k) (Col a b) E,
  φ (stackDet e (panel D P Q a b m) (N.map MvPolynomial.C)) =
   c*(N.map ρ*shifts A B a b k).det
theorem Primitive.common(p:Primitive V W d x n)
  (hφ:∀y,φ (MvPolynomial.C y)=ρ y)
  (h:Presents φ D P Q V W r)
  (hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hr:m≤r)(hk:0<k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b):
  Nonempty (Common φ ρ e D P Q p.A p.B):=by
 obtain⟨c,hc,H⟩:=p.multiplier hv ha hb hm hp hk e
 let g:= ∏i:Fin m,(φ D)^i.val
 have hg:g≠0:=prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 refine⟨⟨hφ,h.unit,by have:=p.capA;omega,by have:=p.capB;omega,
  g*c,mul_ne_zero hg hc,fun N=> ?_⟩⟩
 have hmap:(N.map (MvPolynomial.C (σ:=σ))).map φ=N.map ρ:=
  Matrix.ext fun i j=>hφ _
 rw[h.stack_det hr,hmap,H,←mul_assoc]
end Dew71
end
end
/- AtlasDewLive71 -/
section
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s (94428+2*f.gap)}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
theorem basic_order{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
  {H L M:Polynomial E}{j:σ→E}{n y d δ:ℕ}
  (h:Presents (MvPolynomial.eval j) D V W (H*L) (H*M) n)
  (hn:2*y≤n)(hd:d≤δ)(hy:δ≤y)
  (hs:Short L M (y+d) (y-d) (y+δ)):
  (Dew71.square V W (y+d) (y-d)).det∈thick j (y-δ):=by
 exact Trace.square_order h (by omega) hs (by omega)
namespace Family.Basis
def Sample(b:f.Basis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 Presents (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem Sample.present(h:b.Sample ι u D V W n z j)(l:b.Locator z):
  Presents (MvPolynomial.eval j) D V W
   (translate ι u (f.hitLoc z)*translate ι u l.M)
   (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n:=by
 rw[←translate_mul,←translate_mul,←l.splitL,←l.splitR]
 exact h
theorem Locator.short(l:b.Locator z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+f.gap):=by
 constructor
 · rw[translate_degree]
   have:=l.heightM
   omega
 rw[translate_degree,natDegree_neg]
 have:=l.heightL
 omega
theorem Sample.square(h:b.Sample ι u D V W n z j)(hz:z∈f.labels)
  {δ:ℕ}(hδ:f.gap=δ)(hy:δ≤y)(hn:2*y≤n):
  (Dew71.square V W (y+b.d) (y-b.d)).det∈thick j (y-δ):=by
 let l:b.Locator z:=Classical.choice (b.exists_locator hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact basic_order (Sample.present h l) hn hb hy hs
end Family.Basis
end Dew71
end
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewGeneric71 -/
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
theorem moving_first{P Q:Polynomial E}(h:∀c,v≠ρ c)
  (hp:eval 0 Q=0→eval 0 P≠0)
  (hv:eval 0 V=eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)):
  ¬ Polynomial.X∣V:=by
 intro hd
 obtain⟨G,hG⟩:=hd
 rw[hG,eval_mul,eval_X,zero_mul] at hv
 have h₀ (U:Polynomial E):eval 0 (U.map ρ)=ρ (eval 0 U):=by
  simpa only[map_zero] using eval_map_apply (p:=U) ρ 0
 rw[h₀,h₀] at hv
 by_cases hq:eval 0 Q=0
 · rw[hq,map_zero,mul_zero,sub_zero] at hv
   exact(map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
 apply h (eval 0 P/eval 0 Q)
 rw[map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
 exact(sub_eq_zero.mp hv.symm).symm
structure Generic(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 fresh:∀i,nodeAt ι u i≠0
 moving:∀c,v≠ρ c
 presents:Presents φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)
include h in
theorem liveL:¬ Polynomial.X∣V:=by
 refine moving_first h.moving ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem liveR:¬ Polynomial.X∣W:=by
 refine moving_first h.moving ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end Generic
end
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
/- AtlasDewFeed71 -/
section
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
def defect(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ)(P Q:Polynomial E):=
 ofFn n fun i=>D^i.val*MvPolynomial.C (P.coeff i) -
  ∑j∈antidiagonal i.val,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2
theorem defect_cap(hD:WeightCap w c D)
  (hG:∀i<n,WeightCap w (i*c+c) (G i))(P Q:Polynomial E)
  (i:ℕ)(hi:i<n):
  WeightCap w (i*c+c) ((defect D G n P Q).coeff i):=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi]
 refine(WeightCap.mono ((hD.pow i).mul (WeightCap.const _)) (by omega)).sub ?_
 refine WeightCap.sum fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 have h:=((hD.pow j.1).mul (WeightCap.const (Q.coeff j.1))).mul (hG j.2 (by omega))
 exact h.mono (by rw[add_zero,←add_assoc,←add_mul,he])
theorem defect_eval(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  {A:Polynomial F}(hG:∀i<n,φ (G i)=(φ D)^i*A.coeff i)
  (P Q:Polynomial E)(i:ℕ)(hi:i<n):
  φ ((defect D G n P Q).coeff i) =
   (φ D)^i*(P.map ρ-Q.map ρ*A).coeff i:=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
  coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
 apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
 refine sum_congr rfl fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 rw[map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,←he,pow_add]
 ring
namespace Family.Basis
def sourceL(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def sourceR(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem source_budget(b:f.Basis)(ι:K →+* E)(u:E)
  (hD:WeightCap w c D)(hG:∀i<n,WeightCap w (i*c+c) (G i)):
  Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n):=
 ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩
theorem source_sample(b:f.Basis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←translate_mul,←translate_sub] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end Family.Basis
end
/- AtlasDewUnwind71 -/
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
def unwind(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(n:ℕ):=
 ofFn n fun i=>φ (G i)/(φ D)^i.val
theorem unwind_coeff(hD:φ D≠0)(G:ℕ→MvPolynomial σ E)
  (i:ℕ)(hi:i<n):
  φ (G i)=(φ D)^i*(unwind φ D G n).coeff i:=by
 rw[unwind,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]
theorem unwind_value(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(hn:0<n):
  eval 0 (unwind φ D G n)=φ (G 0):=by
 rw[←coeff_zero_eq_eval_zero,unwind,ofFn_coeff_eq_val_of_lt _ hn]
 simp
namespace Family.Basis
theorem source_generic(b:f.Basis)(ι:K →+* E)(u:E)
  (hf:∀i,nodeAt ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  Generic b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*unwind φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*unwind φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
  defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end Family.Basis
end
end
/- AtlasDewLift71 -/
section
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
structure Embedding(E σ τ:Type) [Field E] where
 tile:MvPolynomial τ E →ₐ[E] MvPolynomial σ E
 slot:σ→τ
 unit:∀i,tile (MvPolynomial.X (slot i))=MvPolynomial.X i
namespace Embedding
variable(B:Embedding E σ τ)
def image(x:σ→E)(i:τ):=eval x (B.tile (MvPolynomial.X i))
def pull(P:Ideal (MvPolynomial σ E)):=Ideal.comap B.tile P
theorem value(x:σ→E)(i:σ):B.image x (B.slot i)=x i:=by
 rw[image,B.unit,eval_X]
theorem image_inj:Function.Injective B.image:=by
 intro x y h
 funext i
 exact(B.value x i).symm.trans ((congrFun h (B.slot i)).trans (B.value y i))
theorem eval_image(x:σ→E)(R:MvPolynomial τ E):
  eval (B.image x) R=eval x (B.tile R):=by
 have he:(aeval (B.image x):MvPolynomial τ E →ₐ[E] E) =
   (aeval x).comp B.tile:=by
  ext i
  rw[aeval_X,AlgHom.comp_apply,aeval_eq_eval]
  rfl
 simpa only[aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R
theorem retract(R:MvPolynomial σ E):
  B.tile (aeval (fun i=>MvPolynomial.X (B.slot i)) R)=R:=by
 have h:B.tile.comp (aeval fun i=>MvPolynomial.X (B.slot i)) =
   AlgHom.id E (MvPolynomial σ E):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
 exact DFunLike.congr_fun h R
theorem surjective:Function.Surjective B.tile:=fun R=>⟨_,B.retract R⟩
def lifts(R:MvPolynomial σ E)(r:ℕ):Prop:=
 ∃L:MvPolynomial τ E,L.totalDegree≤r∧B.tile L=R
end Embedding
end
/- AtlasDewBox71 -/
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
def inside(S T:σ→ℕ)(a b n:ℕ)(x:σ →₀ ℕ):=
 Finsupp.weight S x≤a*n∧Finsupp.weight T x≤b*n
structure Box(σ:Type) where
 S:σ→ℕ
 T:σ→ℕ
 a:ℕ
 b:ℕ
 positive:∀i,1≤S i
 first:∀i,S i≤a
 second:∀i,T i≤b
 split:∀{n x},inside S T a b (n+1) x →
  ∃u v,x=u+v∧inside S T a b n u∧inside S T a b 1 v
namespace Box
variable(p:Box σ)
def mem(n:ℕ):=inside p.S p.T p.a p.b n
abbrev Exps(n:ℕ):={x:σ →₀ ℕ // p.mem n x}
theorem degree{x:σ →₀ ℕ}(hx:p.mem n x):x.degree≤p.a*n:=by
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ hx.1
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (p.positive i)
instance (p:Box σ) (n:ℕ):Fintype (p.Exps n):=by
 let f:p.Exps n→ ↥(Finsupp.degreeLEFinset σ (p.a*n)):=
  fun x=>⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
 exact Fintype.ofInjective f (fun _ _ h=>Subtype.ext (congrArg (fun y=>(y.1:σ →₀ ℕ)) h))
def single(i:σ):p.Exps 1:=
 ⟨Finsupp.single i 1,by
  rw[mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
  exact⟨p.first _,p.second _⟩⟩
def chart(E:Type)[Field E]:Embedding E σ (p.Exps 1) where
 tile:=aeval (fun a=>monomial a.val 1)
 slot:=p.single
 unit:=by
  intro i
  rw[aeval_X]
  rfl
theorem tile_var(i:p.Exps 1):(p.chart E).tile (MvPolynomial.X i)=monomial i.val 1:=
 by simp[chart]
theorem tile_monomial{x:σ →₀ ℕ}(hx:p.mem n x)(c:E):
  (p.chart E).lifts (monomial x c) n:=by
 induction n generalizing x with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
  subst x
  exact⟨C c,by simp,by rw[monomial_zero'];exact(p.chart E).tile.commutes _⟩
 | succ n ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=p.split hx
  obtain⟨Q,hQ,e⟩:=ih hu
  refine⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
   (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
  rw[map_mul,p.tile_var,e,monomial_mul_monomial,mul_one]
theorem lift{R:MvPolynomial σ E}(hS:WeightCap p.S (p.a*n) R)
  (hT:WeightCap p.T (p.b*n) R):
  (p.chart E).lifts R n:=by
 choose Q hQ e using fun x: ↥R.support=>p.tile_monomial (n:=n) (x:=x.val)
  ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
 refine⟨∑x,Q x,totalDegree_finsetSum_le fun i _=>hQ i,?_⟩
 rw[map_sum]
 simp_rw [e]
 exact(sum_attach R.support (fun x=>monomial x (R.coeff x))).trans (as_sum R).symm
theorem power{R:MvPolynomial σ E}(hS:WeightCap p.S (n*a) R)
  (hT:WeightCap p.T (n*b) R)(ha:l*a≤p.a)(hb:l*b≤p.b):
  (p.chart E).lifts (R^l) n:=by
 exact p.lift ((hS.pow l).mono (by rw[mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ ha))
  ((hT.pow l).mono (by rw[mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))
end Box
end
/- AtlasDewMotion71 -/
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{d:Derivation ℤ E E}
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
structure Motion(E σ:Type) [Field E] where
 D:MvPolynomial σ E
 R:MvPolynomial σ E
 v:σ→MvPolynomial σ E
 value:σ
namespace Motion
variable(m:Motion E σ)
def step(d:Derivation ℤ E E)(i:ℕ)(P:MvPolynomial σ E):=
 C (i+1:E)⁻¹*(dr d m.D m.v P-C (i:E)*(m.R*P))
def flow(d:Derivation ℤ E E):ℕ→MvPolynomial σ E
 | 0=>MvPolynomial.X m.value
 | i+1=>m.step d i (flow d i)
structure Small(m:Motion E σ) (w:σ→ℕ) (c:ℕ):Prop where
 denom:WeightCap w c m.D
 rate:WeightCap w c m.R
 velocity:∀i,WeightCap w (w i+c) (m.v i)
 start:w m.value≤c
theorem Small.flow{m:Motion E σ}(h:m.Small w c)(d:Derivation ℤ E E)(i:ℕ):
  WeightCap w (i*c+c) (m.flow d i):=by
 induction i with
 | zero=>
  rw[Motion.flow,zero_mul,zero_add]
  exact(WeightCap.var _).mono h.start
 | succ i ih=>
  rw[Motion.flow,step,Nat.succ_mul]
  apply WeightCap.scal
  refine(dr_cap d _ _ h.denom h.velocity ih).sub ?_
  rw[mul_comm m.R]
  exact(ih.mul h.rate).scal _
structure Regular(m:Motion E σ) (d:Derivation ℤ E E) (x:σ→E):Prop where
 unit:eval x m.D≠0
 rate:eval x m.R=d (eval x m.D)
 velocity:∀i,eval x (m.v i)=eval x m.D*d (x i)
theorem Regular.run{m:Motion E σ}{x:σ→E}(h:m.Regular d x)
  (q:ℕ→E)(h0:x m.value=q 0)
  (hq:∀i,d (q i)=(i+1:E)*q (i+1))
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (i:ℕ)(hi:i<n):
  eval x (m.flow d i)=(eval x m.D)^i*q i:=by
 induction i with
 | zero=>rw[flow,eval_X,h0,pow_zero,one_mul]
 | succ i ih=>
  rw[flow,step,eval_mul,eval_C,eval_sub,dr_eval _ _ _ _ h.velocity,eval_mul,eval_C,
   eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
  exact advance d _ _ _ i (hc i hi) (hq i)
variable{f:Family}{ι:K →+* E}{u:E}{j:K→σ→E}
 {T:Finset K}{B:Box σ}{a l:ℕ}
theorem sample_stream(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (z:K)(hz:z∈T)(i:ℕ)(hi:i<n):
  eval (j z) (m.flow d i) =
   (eval (j z) m.D)^i*(translate ι u (f.g z)).coeff i:=
 (h z hz).run (fun i=>(translate ι u (f.g z)).coeff i)
  (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi
end Motion
end
/- AtlasDewImplicit71 -/
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{w:σ→ℕ}{n t c:ℕ}
 {Q:MvPolynomial σ E}{x:σ→E}{i:σ}
namespace Implicit
variable(d:Derivation ℤ E E)(nextJet:σ→MvPolynomial σ E)
 (Q:MvPolynomial σ E)(i:σ)
def W(j:σ):=
 pderiv i Q*nextJet j-if j=i then dr d 1 nextJet Q else 0
def delta:=dr d (pderiv i Q) (W d nextJet Q i)
def motion(head:σ):Motion E σ where
 D:=pderiv i Q*pderiv i Q
 R:=delta d nextJet Q i (pderiv i Q)+delta d nextJet Q i (pderiv i Q)
 v:=fun j=>pderiv i Q*W d nextJet Q i j
 value:=head
theorem delta_formula(P:MvPolynomial σ E):
  delta d nextJet Q i P=pderiv i Q*dr d 1 nextJet P-dr d 1 nextJet Q*pderiv i P:=by
 rw[delta,dr_apply,dr_apply d 1 nextJet P,one_mul,mul_add,mul_sum]
 simp only[W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
  mem_univ,if_true,mul_assoc]
 ring
theorem delta_Q:delta d nextJet Q i Q=0:=by
 rw[delta_formula,mul_comm,sub_self]
theorem weight_W(hY:∀j,WeightCap w (w j+t) (nextJet j))
  (hQ:WeightCap w n Q)(j:σ):
  WeightCap w (w j+(n-w i+t)) (W d nextJet Q i j):=by
 apply WeightCap.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
 split
 · subst j
   exact(dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
 exact WeightCap.zero
theorem weight_delta(hY:∀j,WeightCap w (w j+t) (nextJet j))
  (hQ:WeightCap w n Q){P:MvPolynomial σ E}(hP:WeightCap w c P):
  WeightCap w (c+(n-w i+t)) (delta d nextJet Q i P):=
 dr_cap d _ _ ((hQ.pd i).mono (by omega)) (weight_W d nextJet Q i hY hQ) hP
theorem small(head:σ)(hY:∀j,WeightCap w (w j+t) (nextJet j))
  (hQ:WeightCap w n Q)(hh:w head≤c)(hc:2*(n-w i)+t≤c):
  (motion d nextJet Q i head).Small w c:=by
 have h:=hQ.pd i
 have hk:=(weight_delta d nextJet Q i hY hQ h).mono (show _≤c by omega)
 exact⟨(h.mul h).mono (by omega),hk.add hk,fun j=>
  (h.mul (weight_W d nextJet Q i hY hQ j)).mono (by omega),hh⟩
theorem correction(x:σ→E)(hY:∀j,j≠i→eval x (nextJet j)=d (x j))
  (hQ:eval x Q=0):
  eval x (dr d 1 nextJet Q)=(eval x (nextJet i)-d (x i))*eval x (pderiv i Q):=by
 let V:σ→MvPolynomial σ E:=
  fun j=>nextJet j-if j=i then C (eval x (nextJet i)-d (x i)) else 0
 have hh (j:σ):eval x (V j)=eval x (1: MvPolynomial σ E)*d (x j):=by
  by_cases e:j=i
  · simp[V,e]
  simp[V,e,hY j e]
 have h:=dr_eval d _ _ x hh Q
 rw[hQ,map_zero,mul_zero,dr_apply] at h
 simp only[V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
 rw[dr_apply]
 rw[←add_sub_assoc,map_sub,eval_mul,eval_C] at h
 exact sub_eq_zero.mp h
theorem regular(head:σ)(x:σ→E)
  (hY:∀j,j≠i→eval x (nextJet j)=d (x j))
  (hQ:eval x Q=0)(hu:eval x (pderiv i Q)≠0):
  (motion d nextJet Q i head).Regular d x:=by
 have hW (j:σ):eval x (W d nextJet Q i j)=eval x (pderiv i Q)*d (x j):=by
  by_cases e:j=i
  · subst j
    rw[W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
    ring
  rw[W,if_neg e,sub_zero,eval_mul,hY j e]
 refine⟨?_,?_,?_⟩
 · simpa only[motion,eval_mul] using mul_ne_zero hu hu
 · simp only[motion,delta,eval_add,dr_eval d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
 intro j
 simp only[motion,eval_mul,hW,mul_assoc]
end Implicit
end
end Dew71
end
end
/- AtlasDewTrim71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n t c:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i j:Coord}
def active(Q:MvPolynomial Coord E)(i:Coord):Prop:=
 ∀j∈Q.vars,j≤ i
def mask(i j:Coord):=if j≤ i then 0 else 1
def freeze(i:Coord)(x:Coord→E)(j:Coord):=if j≤ i then x j else 0
def after(i j:Coord):MvPolynomial Coord E:=
 if h:j< i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0
theorem kept_iff:WeightCap (mask i) 0 Q↔active Q i:=by
 constructor
 · intro h j hj
   obtain⟨a,ha,hj⟩:=coord_term hj
   obtain⟨u,rfl⟩:=lower_term hj
   have hh:=h _ ha
   rw[map_add,Finsupp.weight_single,one_smul,mask] at hh
   split at hh<;>omega
 intro h a ha
 rw[Finsupp.weight_eq_sum]
 have he (j:Coord):a j•mask i j=0:=by
  by_cases hj:a j=0
  · simp[hj]
  have h':=h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
  simp[mask,h']
 exact(sum_eq_zero fun j _=>he j).le
theorem kept_value(h:WeightCap (mask i) 0 Q)(x:Coord→E):
  eval (freeze i x) Q=eval x Q:=by
 apply hom_congr_vars _ _ rfl
 · ext a;simp
 intro j hj _
 rw[eval_X,eval_X,freeze,ite_eq_left (kept_iff.mp h j hj)]
theorem active_pd(h:active Q i):active (pderiv j Q) i:=
 kept_iff.mp ((kept_iff.mpr h).pd j |>.mono (by omega))
theorem mask_after (i j : Coord) : WeightCap (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact WeightCap.zero
theorem small_mask(h:active Q i):
  (Implicit.motion d (after i) Q i 0).Small (mask i) 0:=
 Implicit.small _ _ _ _ _ (mask_after i) (kept_iff.mpr h) (by simp[mask]) (by simp)
theorem flow_value(h:active Q i)(d:Derivation ℤ E E)(x:Coord→E)(n:ℕ):
  eval (freeze i x) ((Implicit.motion d (after i) Q i 0).flow d n) =
  eval x ((Implicit.motion d (after i) Q i 0).flow d n):=
 kept_value (by simpa using (small_mask (d:=d) h).flow d n) x
def Aligned(d:Derivation ℤ E E)(x:Coord→E)(i:Coord):Prop:=
 ∀j:Coord, ∀h:j< i,d (x j)=x ⟨j.val+1,by omega⟩
theorem Aligned.sub(h:Aligned d x i)(hj:j≤ i):Aligned d x j:=
 fun _ h'=>h _ (h'.trans_le hj)
theorem Aligned.trimmed(h:Aligned d x i)(j:Coord)(hj:j≠i):
  eval (freeze i x) (after i j)=d (freeze i x j):=by
 unfold after
 split
 · rename_i hj'
   rw[eval_X,freeze,freeze,ite_eq_left (show(⟨j.val+1,by omega⟩:Coord)≤ i from hj'),
    ite_eq_left hj'.le,h _ hj']
 rw[map_zero,freeze,ite_eq_right (by omega),map_zero]
theorem Aligned.regular(ha:Aligned d x i)(h:active Q i)
  (hQ:eval x Q=0)(hA:eval x (pderiv i Q)≠0):
  (Implicit.motion d (after i) Q i 0).Regular d (freeze i x):=
 Implicit.regular d _ _ _ _ _ ha.trimmed
  ((kept_value (kept_iff.mpr h) _).trans hQ)
  (by rwa[kept_value (kept_iff.mpr (active_pd h))])
end Dew71
end
end
/- AtlasDewLocal71 -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]{x:σ→E}{n t L:ℕ}
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
theorem local_near(h:g∈P⊔thick x t)(n:ℕ):
  localSize P x (n+t)≤localSize (P⊔Ideal.span {g}) x (n+t)+localSize P x n:=by
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
 have hv':v∈P⊔Ideal.span {g}:=by
  have hh:=(P⊔Ideal.span {g}).sub_mem (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
  rwa[←he,add_sub_cancel_left,he] at hh
 have heq:P⊔Ideal.span {v}=P⊔Ideal.span {g}:=by
  apply le_antisymm
  · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
  refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw[←he]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self v))
 rw[←heq]
 exact local_step P P v x n t Ideal.le_colon hv
theorem local_small(h:g∈P⊔thick x t)(hn:n<t):
  localSize P x n=localSize (P⊔Ideal.span {g}) x n:=by
 have hh:g∈P⊔thick x (n+1):=(sup_le_sup_left (thick_anti x hn) _) h
 have he:P⊔Ideal.span {g}⊔thick x (n+1)=P⊔thick x (n+1):=by
  rw[sup_right_comm]
  exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
 rw[localSize,localSize,he]
theorem local_product(h:g∈P⊔thick x t)(n:ℕ):
  localSize P x n*t≤(n+t)*localSize (P⊔Ideal.span {g}) x n:=by
 by_cases ht:t=0
 · rw[ht,mul_zero]
   exact Nat.zero_le _
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  by_cases hn:n<t
  · rw[local_small h hn,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hu:=ih (n-t) (by omega)
  rw[Nat.sub_add_cancel (by omega)] at hu
  have hw:=hu.trans (Nat.mul_le_mul_left n
   (local_mono (P⊔Ideal.span {g}) x (Nat.sub_le _ _)))
  have hh:=local_near h (n-t)
  rw[Nat.sub_add_cancel (by omega)] at hh
  apply(Nat.mul_le_mul_right t hh).trans
  rw[add_mul,add_mul,mul_comm _ t,add_comm]
  exact Nat.add_le_add_right hw _
theorem site_sum{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hv:∀z∈T,g∈P⊔thick (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,localSize P (u z) n*ord z) ≤
   (n+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
 rw[volume,sum_image hu,mul_sum]
 refine sum_le_sum fun z hz=> ?_
 exact(local_product (hv z hz) n).trans
  (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))
theorem site_degree{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hp:P.IsPrime)(hd:dim P=1)
  (hg:g∉P)(hv:∀z∈T,g∈P⊔thick (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,(localSize P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff:=by
 have h₁:(∑z∈T,(localSize P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
  exact_mod_cast site_sum hu hv hl n
 obtain⟨h₂,h₃⟩:=principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
  le_rfl
 rw[show(affineHilbertPolynomial P).natDegree=1 from hd] at h₂ h₃
 have h₄:=volume_dim_zero _ (show dim (P⊔Ideal.span {g})=0 by exact Nat.eq_zero_of_le_zero h₂)
  (T.image u) n
 rw[mul_assoc]
 refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
 simpa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=1 from hd] using h₃
end Dew71
end
end
section
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewSum71 -/
section
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}
theorem top_difference(m:ℕ)(t c:ℚ):
  (backwardDifference t (monomial (m+1) c)).coeff m=t*(m+1:ℕ)*c:=by
 by_cases h:c=0
 · simp[h,backwardDifference]
 have H:=coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
 simpa only[natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H
theorem summation(t:ℚ)(ht:t≠0)(d:ℕ)
  (P:ℚ[X])(hp:P.natDegree≤d):
  ∃Q:ℚ[X],Q.natDegree≤d+1∧backwardDifference t Q=P ∧
   Q.coeff (d+1)=P.coeff d/(t*(d+1:ℕ)):=by
 induction d using Nat.strong_induction_on generalizing P with
 | ind d ih=>
  let c:=P.coeff d/(t*(d+1:ℕ))
  let M:=monomial (d+1) c
  let R:=P-backwardDifference t M
  have hm:M.natDegree≤d+1:=by unfold M;rw[natDegree_monomial];split<;>omega
  have hr:R.natDegree≤d:=
   (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
  have hc:R.coeff d=0:=by
   unfold R M c
   rw[coeff_sub,top_difference,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
  by_cases hz:R=0
  · refine⟨M,hm,(sub_eq_zero.mp hz).symm,by simp[M,c]⟩
  have hh:R.natDegree<d:=lt_of_le_of_ne hr fun e=>
   leadingCoeff_ne_zero.mpr hz (by rw[leadingCoeff,e,hc])
  obtain⟨L,hL,he,_⟩:=ih (d-1) (by omega) R (by omega)
  refine⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
  · rw[backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
    exact add_sub_cancel _ _
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<d+1),add_zero]
  simp[M,c]
theorem accumulate(hv:∀n,V (n+t)≤F (n+t)+V n)
  (hf:Cap F (d-1) c)(ht:0<t)(hd:0<d)
  (he:c≤t*(d:ℚ)*q):Cap V d q:=by
 obtain⟨Q,hq,hc,hf⟩:=hf
 obtain⟨P,hp,hP,hP'⟩:=summation t (by positivity) (d-1) Q hq
 rw[Nat.sub_add_cancel hd] at hp hP'
 obtain⟨N,hN⟩:=eventually_atTop.mp hf
 let diff:=fun n:ℕ=>(V n:ℚ)-P.eval (n:ℚ)
 obtain⟨M,hM⟩:=((Set.finite_Iic (N+t)).image diff).bddAbove
 have hbd (n:ℕ):diff n≤M:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   rcases le_or_gt n (N+t) with hn|hn
   · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
   have hvt:(V n:ℚ)≤F n+(V (n-t):ℚ):=by
    have a:=hv (n-t)
    rw[Nat.sub_add_cancel (by omega:t≤n)] at a
    exact_mod_cast a
   have h₁:=hN n (by omega)
   have hh:=ih (n-t) (by omega)
   rw[←hP,eval_backwardDifference,←Nat.cast_sub (by omega:t≤n)] at h₁
   unfold diff at hh ⊢
   linarith only[hvt,h₁,hh]
 refine⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
 · rw[coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
   exact hc.trans he
 filter_upwards with n
 rw[eval_add,eval_C,add_comm]
 exact sub_le_iff_le_add.mp (hbd n)
end
/- AtlasDewWeighted71 -/
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{F G:ℕ→ℕ}
theorem cap_mono(h:Cap F d c)(hg:∀n,G n≤F n)(hb:c≤b):Cap G d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Q,hq,hc.trans hb,?_⟩
 filter_upwards [he] with n hn
 exact(show(G n:ℚ)≤F n by exact_mod_cast hg n).trans hn
theorem cap_scale(h:Cap F d c)(l:ℕ):
  Cap (fun n=>l*F n) d (l*c):=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul]
   exact mul_le_mul_of_nonneg_left hc (by positivity)
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left hn (by positivity)
theorem cap_cancel(h:Cap (fun n=>l*F n) d c)(hl:0<l)(hb:c≤l*b):
  Cap F d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)⁻¹*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
   exact hc.trans hb
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
 rwa[Nat.cast_mul] at hn
def load(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w:J→ℕ)(n:ℕ):= ∑z∈T,w z*localSize P (u z) n
def band(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w v:J→ℕ)(n:ℕ):=
 ∑z∈T,w z * ∑i∈range (v z),localSize P (u z) (n+i)
omit [Finite σ] in
theorem load_one(h:Set.InjOn u (T:Set J)):
  load P T u (fun _=>1)=volume P (T.image u):=by
 funext n
 rw[load,volume,sum_image h]
 simp
omit [Finite σ] in
theorem load_scale(l:ℕ):
  load P T u (fun z=>l*w z)=fun n=>l*load P T u w n:=by
 funext n
 rw[load,load,mul_sum]
 simp only[mul_assoc]
omit [Finite σ] in
theorem load_mono(hw:∀z∈T,w z≤v z)(n:ℕ):load P T u w n≤load P T u v n:=
 sum_le_sum fun z hz=>Nat.mul_le_mul_right _ (hw z hz)
theorem load_subadd(g:MvPolynomial σ E)(n:ℕ):
  load P T u w n≤load (P⊔Ideal.span {g}) T u w n+load (P.colon {g}) T u w n:=by
 rw[load,load,load,←sum_add_distrib]
 apply sum_le_sum
 intro z _
 rw[←mul_add]
 exact Nat.mul_le_mul_left _ (by
  simpa[volume] using volume_subadd P g {u z} n)
theorem band_ge(n:ℕ):load P T u (fun z=>w z*v z) n≤band P T u w v n:=by
 apply sum_le_sum
 intro z _
 rw[mul_assoc]
 apply Nat.mul_le_mul_left
 have he:=sum_le_sum (s:=range (v z)) (f:=fun _=>localSize P (u z) n)
  (g:=fun i=>localSize P (u z) (n+i)) (fun i _=>local_mono P (u z) (by omega))
 simpa only[sum_const,card_range,smul_eq_mul] using he
theorem band_step(hv:∀z∈T,g∈P⊔thick (u z) (v z))(hl:∀z∈T,v z≤l)
  (n:ℕ):band P T u w v (n+1) ≤
   load (P⊔Ideal.span {g}) T u w (n+1+l)+band P T u w v n:=by
 rw[band,load,band,←sum_add_distrib]
 apply sum_le_sum
 intro z hz
 rw[←mul_add]
 apply Nat.mul_le_mul_left
 have he:=sum_range_succ' (fun i=>localSize P (u z) (n+i)) (v z)
 rw[sum_range_succ] at he
 have heq:(fun i=>localSize P (u z) (n+(i+1)))=(fun i=>localSize P (u z) (n+1+i)):=by
  funext i
  rw[show n+(i+1)=n+1+i by omega]
 rw[heq] at he
 simp only[Nat.add_zero] at he
 have hi:=local_near (hv z hz) n
 have ht:=local_mono (P⊔Ideal.span {g}) (u z)
  (show n+v z≤n+1+l by have:=hl z hz;omega)
 refine Nat.add_le_add_iff_right.mp (show _+localSize P (u z) n≤_ from ?_)
 rw[←he]
 omega
theorem load_cut(hv:∀z∈T,g∈P⊔thick (u z) (v z))
  (hd:0<d)(h:Cap (load (P⊔Ideal.span {g}) T u w) (d-1) c)
  (hb:c≤d*b):Cap (load P T u (fun z=>w z*v z)) d b:=by
 let l:=T.sup v
 have hh:∀z∈T,v z≤l:=fun z hz=>le_sup hz
 have ha:Cap (band P T u w v) d b:=
  accumulate (t:=1) (F:=fun n=>load (P⊔Ideal.span {g}) T u w (n+l))
   (band_step hv hh) (h.shift l) (by decide) hd (by simpa using hb)
 exact cap_mono ha band_ge le_rfl
end
end Dew71
end
end
/- AtlasDewImage71 -/
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71.Embedding
open MvPolynomial Finset Koala73.Geometry Module
open scoped Classical
variable{E σ τ:Type} [Field E](B:Embedding E σ τ)
def factor(P:Ideal (MvPolynomial σ E)):
  MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P:=
 Ideal.quotientMapₐ P B.tile le_rfl
theorem factor_mk(P:Ideal (MvPolynomial σ E))(p:MvPolynomial τ E):
  B.factor P (Ideal.Quotient.mk (B.pull P) p)=Ideal.Quotient.mk P (B.tile p):=rfl
theorem factor_bij(P:Ideal (MvPolynomial σ E)):Function.Bijective (B.factor P):=by
 constructor
 · intro x y h
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
   rw[Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
   exact h
 intro a
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨y,rfl⟩:=B.surjective x
 exact⟨_,B.factor_mk P y⟩
theorem dimension[Finite σ][Finite τ](P:Ideal (MvPolynomial σ E)):
  dim (B.pull P)=dim P:=
 (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
  (RingHom.Finite.of_surjective _ (B.factor_bij P).2) (B.factor_bij P).1).symm
theorem thick_map(x:σ→E)(n:ℕ):
  thick (B.image x) n≤B.pull (thick x n):=by
 have h:(thick (B.image x) 1).map B.tile≤thick x 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro p hp
  change B.tile p∈thick x 1
  rw[thick_one,aeval_eq_eval,←B.eval_image,←aeval_eq_eval]
  exact thick_one.mp hp
 rw[pull,←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
 exact Ideal.pow_right_mono h _
theorem pull_local(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  B.pull P⊔thick (B.image x) n=B.pull (P⊔thick x n):=by
 refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
  ((B.thick_map x n).trans (Ideal.comap_mono le_sup_right))) ?_
 intro p hp
 change B.tile p∈P⊔thick x n at hp
 obtain⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hp
 let q:MvPolynomial τ E:=aeval (fun i=>MvPolynomial.X (B.slot i)) b
 have hq:q∈thick (B.image x) n:=
  mapped_thick (fun i=>by rw[eval_X,B.value]) hb
 have hq':p-q∈B.pull P:=by
  change B.tile (p-q)∈P
  rw[map_sub,←he,show B.tile q=b from B.retract b,add_sub_cancel_right]
  exact ha
 exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩
theorem local_eq(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  localSize (B.pull P) (B.image x) n=localSize P x n:=by
 rw[localSize,localSize,B.pull_local]
 exact(LinearEquiv.ofBijective (B.factor (P⊔thick x (n+1))).toLinearMap
  (B.factor_bij _)).finrank_eq
theorem volume_eq(P:Ideal (MvPolynomial σ E))(T:Finset (σ→E)):
  volume (B.pull P) (T.image B.image)=volume P T:=by
 funext n
 rw[volume,volume,sum_image B.image_inj.injOn]
 exact sum_congr rfl fun _ _=>B.local_eq _ _ _
end Dew71.Embedding
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
/- AtlasDewHilbert71 -/
section
theorem around_degree(u:σ→E)(f:MvPolynomial σ E):
  (around u f).totalDegree≤f.totalDegree:=by
 letI:=Fintype.ofFinite σ
 exact mapped_price (F:=fun i=>MvPolynomial.C (u i)+MvPolynomial.X i)
  (fun i=>(totalDegree_add ..).trans (by simp)) (WeightCap.of_total le_rfl)
theorem local_hilbert(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  localSize P x n≤affineHilbertFunction P n:=by
 let hP:P≤P⊔thick x (n+1):=le_sup_left
 let F:=(Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
 suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
 intro a
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨g,hg,he⟩:=low_part (around x f) n
 refine⟨⟨Ideal.Quotient.mk P (around (-x) g),
  mk_mem_quotientDegreeLE ((around_degree _ _).trans hg)⟩,?_⟩
 symm
 change Ideal.Quotient.mk _ f=Ideal.Quotient.mk _ (around (-x) g)
 rw[Ideal.Quotient.eq]
 apply Ideal.mem_sup_right
 change around x (f-around (-x) g)∈idealOfVars σ E^(n+1)
 rwa[map_sub,around_around]
theorem load_hilbert(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  Cap (load P T u w) (dim P)
   ((∑z∈T,w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff):=by
 have h:Cap (affineHilbertFunction P) (dim P)
   (affineHilbertPolynomial P).leadingCoeff:=
  ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h=>h.ge⟩
 refine cap_mono (cap_scale h (∑z∈T,w z)) (fun n=> ?_) le_rfl
 rw[load,sum_mul]
 exact sum_le_sum fun z _=>Nat.mul_le_mul_left _ (local_hilbert P (u z) n)
theorem load_lower_dim(hd:dim P<d):
  Cap (load P T u w) d 0:=cap_raise (load_hilbert ..) hd le_rfl
def coeff(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))(d:ℕ):ℚ:=
 (affineHilbertPolynomial (B.pull P)).coeff d
theorem coeff_nonneg(hd:dim P≤d):0≤coeff B P d:=
 hp_nonneg _ _ ((B.dimension P).trans_le hd)
theorem coeff_pos(hp:P≠ ⊤)(hd:dim P=d):0<coeff B P d:=by
 have h:B.pull P≠ ⊤ := by
  intro h
  have ht:(1:MvPolynomial τ E)∈B.pull P:=(Ideal.eq_top_iff_one _).mp h
  change B.tile 1∈P at ht
  rw[map_one] at ht
  exact hp ((Ideal.eq_top_iff_one _).mpr ht)
 rw[coeff,←hd,←B.dimension P]
 exact leadingCoeff_affineHilbertPolynomial_pos h
theorem coeff_lower(hd:dim P<d):coeff B P d=0:=
 Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)
theorem Embedding.pull_span(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P⊔Ideal.span {B.tile g})=B.pull P⊔Ideal.span {g}:=by
 refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
 · intro p hp
   change B.tile p∈P⊔Ideal.span {B.tile g} at hp
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hp
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hv
   obtain⟨a,rfl⟩:=B.surjective q
   have h:p-g*a∈B.pull P:=by
    change B.tile (p-g*a)∈P
    rwa[map_sub,map_mul,←he,add_sub_cancel_right]
   exact Submodule.mem_sup.mpr
    ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
theorem Embedding.pull_colon(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P.colon {B.tile g})=(B.pull P).colon {g}:=by
 ext p
 rw[Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
  Submodule.mem_colon_singleton,smul_eq_mul,map_mul]
theorem coeff_step(hd:dim P≤d)(g:MvPolynomial σ E):
  coeff B (P⊔Ideal.span {g}) d+coeff B (P.colon {g}) d≤coeff B P d:=by
 obtain⟨a,rfl⟩:=B.surjective g
 rw[coeff,coeff,B.pull_span,B.pull_colon]
 exact hp_step _ _ _ ((B.dimension P).trans_le hd)
end
/- AtlasDewPrime71 -/
section
def RateCap(B:Embedding E σ τ)(I:Ideal (MvPolynomial σ E))
  (T:Finset J)(u:J→σ→E)(w:J→ℕ)(d:ℕ)(b:ℚ):=
 ∀P:Ideal (MvPolynomial σ E),I≤P→ P.IsPrime→dim P=d →
  Cap (load P T u w) d (b*coeff B P d)
theorem RateCap.restrict(h:RateCap B I T u w d b)(hi:I≤P):
  RateCap B P T u w d b:=
 fun Q hq=>h Q (hi.trans hq)
omit [Finite σ] in
theorem split_not_prime(hp:¬ P.IsPrime)(ht:P≠ ⊤):
  ∃g,P<P⊔Ideal.span {g}∧P<P.colon {g}:=by
 have he:∃f g,f*g∈P∧f∉P∧g∉P:=by
  by_contra! h
  exact hp ⟨ht,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
 obtain⟨f,g,hfg,hf,hg⟩:=he
 refine⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
 · exact fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
 exact fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem RateCap.all(h:RateCap B I T u w d b)(hb:0≤b)(hd:0<d)(hI:dim I≤d):
  Cap (load I T u w) d (b*coeff B I d):=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal (MvPolynomial σ E))) with
 | h I ih=>
  rcases hI.eq_or_lt with hI|hI
  · by_cases hp:I.IsPrime
    · exact h _ le_rfl hp hI
    have ht:I≠ ⊤ := by
     rintro rfl
     simp[dim] at hI
     omega
    obtain⟨g,ha,hc⟩:=split_not_prime hp ht
    have h₁:=ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
    have h₂:=ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
    refine Cap.plus (load_subadd g) h₁ h₂ ?_
    rw[←mul_add]
    exact mul_le_mul_of_nonneg_left (coeff_step hI.le g) hb
  rw[coeff_lower hI,mul_zero]
  exact load_lower_dim hI
theorem RateCap.bound(h:RateCap B I T u w d b)(hb:0≤b)(hd:0<d)
  (hP:I≤P)(hp:dim P≤d)(hc:b*coeff B P d≤c):
  Cap (load P T u w) d c:=
 cap_mono ((h.restrict hP).all hb hd hp) (fun _=>le_rfl) hc
theorem cut_drop(hp:P.IsPrime)(hg:g∉P):
  dim (P⊔Ideal.span {g})≤dim P-1:=
 (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1
theorem coeff_principal(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)
  (h:B.lifts g l):
  coeff B (P⊔Ideal.span {g}) (d-1)≤l*(d:ℚ)*coeff B P d:=by
 obtain⟨a,ha,rfl⟩:=h
 have hp':(B.pull P).IsPrime:=Ideal.comap_isPrime _ _
 have hg':a∉B.pull P:=hg
 have hd':dim (B.pull P)=d:=(B.dimension P).trans hd
 have hc:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hp' hg' le_rfl).2
 change (affineHilbertPolynomial (B.pull P)).natDegree=d at hd'
 rw[hd',Polynomial.leadingCoeff,hd'] at hc
 rw[coeff,B.pull_span]
 refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
  (coeff_nonneg hd.le))
 exact_mod_cast ha
end
end Dew71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPower71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
section
omit [Finite σ] in
theorem colon_span_power(hp:P.IsPrime)(hg:g∉P)(n:ℕ):
  (P⊔Ideal.span {g^(n+1)}).colon {g}=P⊔Ideal.span {g^n}:=by
 ext f
 rw[Submodule.mem_colon_singleton,smul_eq_mul]
 constructor
 · intro h
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
   obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
   have h:(f-g^n*a)*g∈P:=by
    rw[sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
    exact hu
   exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
    _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 intro h
 obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp h
 obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
 rw[add_mul]
 exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
  (Ideal.mem_span_singleton.mpr ⟨a,by rw[pow_succ,mul_right_comm]⟩)
omit [Finite σ] in
theorem span_sup_power(P:Ideal (MvPolynomial σ E))(g:MvPolynomial σ E)(n:ℕ):
  P⊔Ideal.span {g^(n+1)}⊔Ideal.span {g}=P⊔Ideal.span {g}:=by
 rw[sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
  (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]
theorem coeff_power(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)(n:ℕ):
  n*coeff B (P⊔Ideal.span {g}) (d-1)≤coeff B (P⊔Ideal.span {g^n}) (d-1):=by
 have he (m:ℕ):dim (P⊔Ideal.span {g^m})≤d-1:=
  (cut_drop hp (fun h=>hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw[hd])
 induction n with
 | zero=>rw[Nat.cast_zero,zero_mul];exact coeff_nonneg (he _)
 | succ n ih=>
  have h:=coeff_step (B:=B) (he (n+1)) g
  rw[colon_span_power hp hg,span_sup_power] at h
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add_right ih _).trans h
def Allowed(B:Embedding E σ τ)(g:MvPolynomial σ E)(c:ℚ):=
 ∃n l:ℕ,0<n∧B.lifts (g^n) l∧(l:ℚ)≤n*c
theorem coeff_allowed(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)
  (h:Allowed B g c):
  coeff B (P⊔Ideal.span {g}) (d-1)≤c*d*coeff B P d:=by
 obtain⟨n,l,hn,hl,h⟩:=h
 apply le_of_mul_le_mul_left _ (show 0<(n:ℚ) by positivity)
 have hk:=coeff_principal hp hd (g:=g^n) (fun h=>hg (hp.mem_of_pow_mem _ h)) hl
 rw[←mul_assoc,←mul_assoc]
 exact(coeff_power hp hd hg n).trans (hk.trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
   (coeff_nonneg hd.le)))
theorem RateCap.cut(h:RateCap B I T u w (d-1) b)(hb:0≤b)(hd:1<d)
  (hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P)(hl:Allowed B g c)
  (hv:∀z∈T,g∈P⊔thick (u z) (v z)):
  Cap (load P T u (fun z=>w z*v z)) d (b*c*coeff B P d):=by
 refine load_cut hv (by omega) (h.bound hb (by omega)
  (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw[he])) le_rfl) ?_
 exact(mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)
end
/- AtlasDewIncident71 -/
section
def incident(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E):=
 T.filter fun z=>u z∈zeroLocus E P
omit [Finite σ] in
theorem mem_incident{z:J}:
  z∈incident P T u↔z∈T∧u z∈zeroLocus E P:=mem_filter
omit [Finite σ] in
theorem incident_sub:incident P T u⊆T:=filter_subset _ _
omit [Finite σ] in
theorem incident_eval{z:J}(h:z∈incident P T u)(hg:g∈P):
  eval (u z) g=0:=by
 rw[←aeval_eq_eval]
 exact(mem_incident.mp h).2 g hg
omit [Finite σ] in
theorem load_incident(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  load P (incident P T u) u w=load P T u w:=by
 funext n
 apply sum_subset incident_sub
 intro z hz h
 rw[localSize_off _ _ n (fun h'=>h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]
omit [Finite σ] in
theorem load_sub(S:Finset J)(h:S⊆T):
  ∀n,load P S u w n≤load P T u w n:=fun _=>sum_le_sum_of_subset h
theorem RateCap.sub(h:RateCap B I T u w d b){S:Finset J}(hs:S⊆T):
  RateCap B I S u w d b:=by
 intro P hi hp hd
 exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl
theorem RateCap.mono(h:RateCap B I T u w d b)(hb:b≤c):
  RateCap B I T u w d c:=by
 intro P hi hp hd
 exact cap_mono (h P hi hp hd) (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
theorem load_upper(hd:dim P=d)(hb:(∑z∈T,w z:ℕ)≤b):
  Cap (load P T u w) d (b*coeff B P d):=by
 have h:=load_hilbert (B.pull P) T (B.image ∘ u) w
 have h':(affineHilbertPolynomial (B.pull P)).natDegree=d:=
  (B.dimension P).trans hd
 rw[B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
 refine cap_mono h (fun n=> ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
 rw[load,load]
 simp only[Function.comp_apply,B.local_eq,le_refl]
theorem load_unit(hd:dim P=d)(hb:(T.card:ℚ)≤b):
  Cap (load P T u (fun _=>1)) d (b*coeff B P d):=
 load_upper hd (by simpa using hb)
omit [Finite σ] in
theorem prime_map(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial σ E →+* F),P=RingHom.ker φ:=by
 let _:=hp
 let R:=MvPolynomial σ E ⧸ P
 let F:=FractionRing R
 let ρ:=algebraMap R F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
 ext g
 rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
  Ideal.Quotient.eq_zero_iff_mem]
end
/- AtlasDewRich71 -/
section
theorem interpolate_thick(N n:ℕ)
  (h:load P T u (fun _=>1) n<affineHilbertFunction (B.pull P) N):
  ∃g,g∉P∧B.lifts g N∧ ∀z∈T,g∈P⊔thick (u z) (n+1):=by
 let R:=MvPolynomial σ E
 let A:=quotientDegreeLE (B.pull P) N
 let U (z:T):=P⊔thick (u z.val) (n+1)
 have hu (z:T):P≤U z:=le_sup_left
 let F:A →ₗ[E] ((z:T)→R ⧸ U z):=
  LinearMap.pi fun z=>((Ideal.Quotient.factorₐ E (hu z)).toLinearMap.comp
   (B.factor P).toLinearMap).domRestrict A
 let _:∀z:T,Module.Finite E (R ⧸ U z):=fun z=>thick_finite P (u z.val) n
 have hn:¬ Function.Injective F:=by
  intro hF
  have hb:=LinearMap.finrank_le_finrank_of_injective hF
  rw[Module.finrank_pi_fintype] at hb
  rw[load,←sum_coe_sort] at h
  simp only[one_mul] at h
  exact h.not_ge hb
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hne⟩:=hn
 obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨B.tile p,?_,⟨p,hp,rfl⟩,?_⟩
 · intro hm
   exact hne (Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
 intro z hz
 exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨z,hz⟩)
omit [Finite σ] in
theorem lower_eventual{Q:Ideal (MvPolynomial τ E)}(hd:dim Q=d)
  (hc:c<(affineHilbertPolynomial Q).coeff d):
  ∀ᶠ n:ℕ in atTop,c*(n:ℚ)^d<affineHilbertFunction Q n:=by
 have hl:(Polynomial.monomial d c).natDegree≤d:=Polynomial.natDegree_monomial_le c
 have hh:(Polynomial.monomial d c).coeff d<(affineHilbertPolynomial Q).coeff d:=by
  simpa using hc
 filter_upwards [cap_lower hl hd.le hh,eventually_eval_affineHilbertPolynomial Q] with n hn he
 rwa[Polynomial.eval_monomial,he] at hn
theorem rich(h:Cap (load P T u (fun _=>1)) d c)
  (hd:dim P=d){a:ℕ}(ha:0<a)(hl:0<l)
  (hc:c*(l:ℚ)^d<coeff B P d*(a:ℚ)^d):
  ∃n:ℕ,0<n∧ ∃g,g∉P∧B.lifts g (a*n) ∧
   ∀z∈T,g∈P⊔thick (u z) (l*n):=by
 have ha':0<(a:ℚ)^d:=by positivity
 have hl':0<(l:ℚ)^d:=by positivity
 obtain⟨x,hx,hx'⟩:=exists_between hc
 have hv:=h.strict ((lt_div_iff₀ hl').mpr hx)
 have hh:=lower_eventual ((B.dimension P).trans hd) ((div_lt_iff₀ ha').mpr hx')
 obtain⟨N,hN⟩:=eventually_atTop.mp hv
 obtain⟨M,hM⟩:=eventually_atTop.mp hh
 let n:=N+M+1
 have hn:0<n:=by unfold n;omega
 have h₁:=hN (l*n) ((show N≤n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ hl))
 have h₂:=hM (a*n) ((show M≤n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ ha))
 rw[Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ hl'.ne'] at h₁
 rw[Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ ha'.ne'] at h₂
 have h₃:load P T u (fun _=>1) (l*n)<affineHilbertFunction (B.pull P) (a*n):=
  by exact_mod_cast h₁.trans h₂
 obtain⟨g,hg,hg',hv⟩:=interpolate_thick _ _ h₃
 exact⟨n,hn,g,hg,hg',fun z hz=>(sup_le_sup_left (thick_anti _ (Nat.le_succ _)) _) (hv z hz)⟩
end
/- AtlasDewSurface71 -/
section
theorem RateCap.uniform(h:RateCap B I T u (fun _=>1) (d-1) b)(hb:0≤b)
  (hd:1<d)(hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P){a:ℚ}(ha:Allowed B g a)
  (hv:∀z∈T,g∈P⊔thick (u z) l)(hl:0<l)
  (hc:b*a≤l*c):
  Cap (load P T u (fun _=>1)) d (c*coeff B P d):=by
 have H:=h.cut hb hd hP hp he hg ha (v:=fun _=>l) hv
 have hw:(fun _:J=>1*l)=fun _=>l*1:=by simp
 rw[hw,load_scale (w:=fun _=>1)] at H
 refine cap_cancel H hl ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right hc (coeff_nonneg he.le)
omit [Finite σ] [Finite τ] in
theorem lift_allowed{n:ℕ}(h:B.lifts g n):Allowed B g n:=
 ⟨1,n,by decide,by simpa using h,by simp⟩
theorem reduce_step{a m:ℕ}(ha:a< m)(hl:0<l):
  ((a:ℚ)/l*((m+1:ℚ)/l))*l^2<(m:ℚ)^2:=by
 have hx:(a:ℚ)+1≤(m:ℚ):=by exact_mod_cast ha
 have h:=mul_le_mul_of_nonneg_right hx (show 0≤(m:ℚ)+1 by positivity)
 have h':(a:ℚ)*(m+1)<(m:ℚ)^2:=by linarith
 convert h' using 1
 field_simp
theorem RateCap.reduce{a m:ℕ}
  (h:RateCap B I T u (fun _=>1) 1 ((a:ℚ)/l))
  (hP:I≤P)(hp:P.IsPrime)(hd:dim P=2)
  (ha:a< m)(hl:0<l)
  (hcap:Cap (load P T u (fun _=>1)) 2
   ((a:ℚ)/l*((m+1:ℚ)/l)*coeff B P 2)):
  Cap (load P T u (fun _=>1)) 2 ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2):=by
 have hc:=mul_lt_mul_of_pos_left (reduce_step ha hl) (coeff_pos (B:=B) hp.ne_top hd)
 rw[←mul_assoc,mul_comm (coeff B P 2)] at hc
 obtain⟨n,hn,g,hg,hg',hv⟩:=rich hcap hd (Nat.zero_lt_of_lt ha) hl hc
 refine h.uniform (d:=2) (by positivity) (by decide) hP hp hd hg (lift_allowed hg') hv
  (by positivity) ?_
 rw[Nat.cast_mul,Nat.cast_mul]
 exact le_of_eq (by field_simp)
theorem RateCap.surface{a:ℕ}(h:RateCap B I T u (fun _=>1) 1 ((a:ℚ)/l))
  (ha:0<a)(hl:0<l):
  RateCap B I T u (fun _=>1) 2 ((a:ℚ)/l*((a+1:ℚ)/l)):=by
 intro P hP hp hd
 let H (m:ℕ):=Cap (load P T u (fun _=>1)) 2
  ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2)
 have hex:∃m,a< m∧H m:=by
  obtain⟨n,hn⟩:=exists_nat_gt ((T.card:ℚ)*l/((a:ℚ)/l))
  refine⟨n+a+1,by omega,load_unit hd ?_⟩
  rw[div_lt_iff₀ (by positivity),mul_comm (n:ℚ)] at hn
  rw[←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact hn.le.trans (mul_le_mul_of_nonneg_left
   (Nat.cast_le.mpr (by omega)) (by positivity))
 obtain⟨m,hm,hm'⟩:=hex
 have aux (n:ℕ) (hn:a<n) (hn':H n):H (a+1):=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   by_cases he:n=a+1
   · rwa[←he]
   cases n with
   | zero=>omega
   | succ n=>
    have hc:H n:=h.reduce hP hp hd (by omega) hl (by simpa[H] using hn')
    exact ih n (by omega) (by omega) hc
 simpa[H] using aux m hm hm'
end
end Dew71
end
end
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewJets71 -/
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}  {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
structure JetData(f:Family) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(i:Coord)(n:ℕ):Prop where
 constant:∀c,d (ι c)=0
 unit:d u=1
 char:∀m,m+1<n→(m+1:E)≠0
 fresh:∀a,nodeAt ι u a≠0
 inside:T⊆f.labels
 values:Set.InjOn (fun z=>j z 0) (T:Set K)
 init:∀z∈T,j z 0=(translate ι u (f.g z)).coeff 0
 aligned:∀z∈T,Aligned d (j z) i
theorem JetData.inj(h:JetData f ι u d j T i n):Set.InjOn j (T:Set K):=
 fun _ hz _ hy h'=>h.values hz hy (congrFun h' 0)
theorem JetData.sub{a:Coord}(h:JetData f ι u d j T i n)
  (hs:S⊆T)(ha:a≤ i):JetData f ι u d j S a n:=
 ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
  fun z hz=>h.init z (hs hz),fun z hz=>(h.aligned z (hs hz)).sub ha⟩
structure Speeds(B:Box Coord) (l s v:ℕ):Prop where
 first:B.S=fun _=>1
 second:B.T=Fin.val
 pos:0<l
 ordinary:0<s
 index:0<v
 horizontal:l*s≤B.a
 vertical:l*v≤B.b
theorem after_one(i j:Coord):
  WeightCap (fun _=>1) (1+0) (after i j:MvPolynomial Coord E):=by
 unfold after
 split
 · exact WeightCap.var _
 exact WeightCap.zero
theorem after_index(i j:Coord):
  WeightCap Fin.val (j.val+1) (after i j:MvPolynomial Coord E):=by
 unfold after
 split
 · exact WeightCap.var _
 exact WeightCap.zero
structure Law(Q:MvPolynomial Coord E) (i:Coord) (b w:ℕ):Prop where
 ordinary:Q.totalDegree≤b
 index:WeightCap Fin.val w Q
 upper:active Q i
theorem Law.first(h:Law Q i b w)(hs:0<s)(hb:2*(b-1)≤ s):
  (Implicit.motion d (after i) Q i 0).Small (fun _=>1) s:=
 Implicit.small _ _ _ _ _ (after_one i) (WeightCap.of_total h.ordinary) hs hb
theorem Law.second(h:Law Q i b w)(hw:2*(w-i.val)+1≤v):
  (Implicit.motion d (after i) Q i 0).Small Fin.val v:=
 Implicit.small _ _ _ _ _ (after_index i) h.index (Nat.zero_le _) hw
theorem Law.allowed(h:Law Q i b w)(hc:Speeds B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v):
  Allowed (B.chart E) (pderiv i Q) (1/(l:ℚ)):=by
 have hl:=hc.pos
 refine⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
 · rw[hc.first,one_mul]
   exact((WeightCap.of_total h.ordinary).pd i).mono (by omega)
 · rw[hc.second,one_mul]
   exact(h.index.pd i).mono (by omega)
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
end
/- AtlasDewStill71 -/
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{R:Type} [CommRing R]{P:Ideal R}{D:Derivation ℤ R R}
 {f g:R}{m n:ℕ}
def Still(D:Derivation ℤ R R)(P:Ideal R)(n:ℕ)(f:R):=
 ∀i<n,D^[i] f∈P
def Tangent(D:Derivation ℤ R R)(P:Ideal R):= ∀f∈P,D f∈P
theorem Tangent.still(h:Tangent D P)(hf:f∈P)(n:ℕ):Still D P n f:=by
 intro i hi
 clear hi
 induction i with
 | zero=>exact hf
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  exact h _ ih
theorem iter_add(D:Derivation ℤ R R)(n:ℕ)(f g:R):
  D^[n] (f+g)=D^[n] f+D^[n] g:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Function.iterate_succ_apply',ih,map_add,
   Function.iterate_succ_apply',Function.iterate_succ_apply']
theorem iter_product(D:Derivation ℤ R R)(n:ℕ)(f g:R):
  D^[n+1] (f*g)=D^[n] (D f*g)+D^[n] (f*D g):=by
 rw[Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g,
  iter_add]
namespace Still
theorem mono(h:Still D P n f)(hm:m≤n):Still D P m f:=
 fun i hi=>h i (hi.trans_le hm)
theorem now(h:Still D P (n+1) f):f∈P:=h 0 (by omega)
theorem step(h:Still D P (n+1) f):Still D P n (D f):=
 fun i hi=>h (i+1) (by omega)
theorem mul(h:Still D P n f)(g:R):Still D P n (f*g):=by
 induction n generalizing f g with
 | zero=>intro _ hi;omega
 | succ n ih=>
  rintro (_|i) hi
  · exact Ideal.mul_mem_right _ _ h.now
  rw[iter_product]
  exact P.add_mem (ih h.step _ i (by omega)) (ih (h.mono (Nat.le_succ _)) _ i (by omega))
theorem leading(h:Still D P n f)(g:R):
  D^[n] (f*g)-D^[n] f*g∈P:=by
 induction n generalizing f with
 | zero=>simp
 | succ n ih=>
  rw[iter_product,Function.iterate_succ_apply,add_sub_right_comm]
  exact P.add_mem (ih h.step) (h.mul (D g) n (Nat.lt_succ_self _))
theorem next(h:Still D P n f)(g:R):
  D^[n+1] (f*g)-D^[n+1] f*g-(n+1:R)*D^[n] f*D g∈P:=by
 induction n generalizing f with
 | zero=>
  rw[iter_product]
  simp
 | succ n ih=>
  have h₁:=ih h.step
  have h₂:=h.leading (D g)
  convert P.add_mem h₁ h₂ using 1
  rw[iter_product,Function.iterate_succ_apply (n:=n+1),
   Function.iterate_succ_apply (n:=n) D f,Nat.cast_add_one]
  ring
def ideal(D:Derivation ℤ R R)(P:Ideal R)(n:ℕ):Ideal R where
 carrier:={f | Still D P n f}
 zero_mem':=by
  intro i hi
  clear hi
  have he:D^[i] 0=0:=by
   induction i with
   | zero=>rfl
   | succ i ih=>rw[Function.iterate_succ_apply',ih,map_zero]
  rw[he]
  exact P.zero_mem
 add_mem':=by
  intro f g hf hg i hi
  rw[iter_add]
  exact P.add_mem (hf i hi) (hg i hi)
 smul_mem':=by
  intro r f hf
  rw[smul_eq_mul,mul_comm]
  exact Still.mul hf r
theorem mem_ideal:f∈ideal D P n↔Still D P n f:=Iff.rfl
theorem cancel(hp:P.IsPrime)(hg:g∈P)(ht:D g∉P)
  (hc:∀i:ℕ,i<n→(i+1:R)∉P)(h:Still D P (n+1) (f*g)):
  Still D P n f:=by
 intro i hi
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  have hh:Still D P i f:=fun j hj=>ih j hj (hj.trans hi)
  have h₁:=P.sub_mem (h (i+1) (by omega)) (Ideal.mul_mem_left P (D^[i+1] f) hg)
  have h₂:=P.sub_mem h₁ (hh.next g)
  rw[sub_sub_cancel] at h₂
  exact(hp.mem_or_mem ((hp.mem_or_mem h₂).resolve_right ht)).resolve_left (hc i hi)
end Still
end
end Dew71
end
end
/- AtlasDewFraction71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open scoped Classical
variable{R E F:Type} [CommRing R][Field E][Field F]
 {φ:R →+* F}{D:Derivation ℤ R R}
def Fractions(φ:R →+* F):Prop:=
 ∀x, ∃a b,φ b≠0∧φ a=x*φ b
def DifferentialAt(φ:R →+* F)(D:Derivation ℤ R R)(x y:F):=
 ∃a b,φ b≠0∧φ a=x*φ b∧φ (D a)=y*φ b+x*φ (D b)
namespace DifferentialAt
variable{x y z w:F}
theorem mapped(φ:R →+* F)(D:Derivation ℤ R R)(a:R):
  DifferentialAt φ D (φ a) (φ (D a)):=
 ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value(h:Fractions φ)(D:Derivation ℤ R R)(x:F):
  ∃y,DifferentialAt φ D x y:=by
 obtain⟨a,b,hb,he⟩:=h x
 refine⟨(φ (D a)-x*φ (D b))/φ b,a,b,hb,he,?_⟩
 rw[div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique(ht:Tangent D (RingHom.ker φ))
  (h:DifferentialAt φ D x y)(h':DifferentialAt φ D x z):y=z:=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 have h₀:a*d-c*b∈RingHom.ker φ:=by
  rw[RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
  ring
 have he:=RingHom.mem_ker.mp (ht _ h₀)
 rw[map_sub,Derivation.leibniz,Derivation.leibniz] at he
 simp only[smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
 apply mul_left_cancel₀ hb
 apply mul_left_cancel₀ hd
 linear_combination he
theorem add(h:DifferentialAt φ D x y)(h':DifferentialAt φ D z w):
  DifferentialAt φ D (x+z) (y+w):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*d+c*b,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
theorem mul(h:DifferentialAt φ D x y)(h':DifferentialAt φ D z w):
  DifferentialAt φ D (x*z) (x*w+z*y):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
end DifferentialAt
theorem Fractions.extend(h:Fractions φ)(ht:Tangent D (RingHom.ker φ)):
  ∃d:Derivation ℤ F F, ∀a,d (φ a)=φ (D a):=by
 choose g hg using DifferentialAt.exists_value h D
 let f:F →+ F:=
  { toFun:=g
    map_zero':=(hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
    map_add':=fun x y=>(hg _).unique ht ((hg x).add (hg y)) }
 let d:Derivation ℤ F F:=Derivation.mk' f.toIntLinearMap (fun x y=>
  (hg _).unique ht ((hg x).mul (hg y)))
 exact⟨d,fun a=>(hg _).unique ht (DifferentialAt.mapped φ D a)⟩
theorem fraction_point(P:Ideal R)(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:R →+* F),P=RingHom.ker φ∧Fractions φ:=by
 let _:=hp
 let A:=R ⧸ P
 let F:=FractionRing A
 let ρ:=algebraMap A F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
 · ext a
   rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
    Ideal.Quotient.eq_zero_iff_mem]
 intro x
 obtain⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (A:=A) x
 obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
 have hv:ρ (Ideal.Quotient.mk P v)≠0:=
  (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
 exact⟨u,v,hv,(div_eq_iff hv).mp he⟩
end Dew71
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
/- AtlasDewSweep71 -/
section
def sweep(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs-derivative'.restrictScalars ℤ
theorem sweep_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (sweep d P).coeff i=d (P.coeff i)-(i+1:E)*P.coeff (i+1):=by
 change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P)-derivative P).coeff i=_
 rw[coeff_sub,coeff_derivative,mul_comm]
 rfl
theorem sweep_C(d:Derivation ℤ E E)(a:E):sweep d (C a)=C (d a):=by
 ext i
 rw[sweep_coeff,coeff_C,coeff_C,coeff_C]
 split_ifs<;>simp_all
theorem sweep_X(d:Derivation ℤ E E):sweep d Polynomial.X= -1:=by
 ext i
 rw[sweep_coeff]
 cases i<;>simp[coeff_X,coeff_one]
 split<;>simp
theorem sweep_degree(d:Derivation ℤ E E)(A:Polynomial E):
  (sweep d A).natDegree≤A.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
  coeff_eq_zero_of_natDegree_lt (show A.natDegree< i+1 by omega),map_zero,mul_zero,sub_zero]
theorem sweep_last(d:Derivation ℤ E E)(A:Polynomial E):
  (sweep d A).coeff A.natDegree=d A.leadingCoeff:=by
 rw[sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
 rfl
def Horizontal(d:Derivation ℤ E E)(n:ℕ)(A:Polynomial E):=
 Polynomial.X^n∣sweep d A
namespace Horizontal
theorem of_zero(h:sweep d A=0):Horizontal d n A:=by rw[Horizontal,h];exact dvd_zero _
theorem mono(h:Horizontal d n A)(hm:m≤n):Horizontal d m A:=
 (pow_dvd_pow _ hm).trans h
theorem add(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A+B):=by
 rw[Horizontal,map_add];exact dvd_add h h'
theorem sub(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A-B):=by
 rw[Horizontal,map_sub];exact dvd_sub h h'
theorem mul(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A*B):=by
 rw[Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop(h:Polynomial.X^(n+1)∣A):Horizontal d n A:=by
 rw[Horizontal,Polynomial.X_pow_dvd_iff]
 rw[Polynomial.X_pow_dvd_iff] at h
 intro i hi
 rw[sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem recurrence:Horizontal d n A↔
  ∀i<n,d (A.coeff i)=(i+1:E)*A.coeff (i+1):=by
 simp only[Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]
theorem extend_order(h:Horizontal d n A)(h₀:A.coeff 0=0)
  (hc:∀i<n,(i+1:E)≠0):Polynomial.X^(n+1)∣A:=by
 apply Polynomial.X_pow_dvd_iff.mpr
 intro i hi
 induction i with
 | zero=>exact h₀
 | succ i ih=>
  exact(mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
   (by rw[ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end Horizontal
end
/- AtlasDewHorizontal71 -/
section
theorem square_primitive(h:Approx V W k b A B)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W):
  ∃x,k≤x∧x<b∧Nonempty (Primitive V W k x (2*x+2)):=by
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩:=coprime_pair hl hm
 obtain⟨_,ha,hb,hc⟩:=h
 rw[natDegree_mul hL hP] at ha
 rw[natDegree_mul hL hQ] at hb
 let x:=max (P.natDegree-k) (Q.natDegree+k)
 have hx:x=max (P.natDegree-k) (Q.natDegree+k):=rfl
 refine⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
 apply order_cancel_degree hL (by omega:L.natDegree+(2*x+2)≤2*b)
 rwa[show L*(V*P+W*Q)=V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable(p:Primitive V W k x (2*x+2))
theorem scalar_sweep(hv:¬ Polynomial.X∣V)
  (h₁:Horizontal d (2*x+1) V)(h₂:Horizontal d (2*x+1) W):
  ∃z:E,sweep d p.A=C z*p.A∧sweep d p.B=C z*p.B:=by
 obtain⟨L,hL,hA,hB⟩:=(p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
  hv (by omega) (by decide)).mp (by
   refine⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
    (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
   have hh:=Horizontal.drop (d:=d) (n:=2*x+1) p.contact
   have hh':=dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
   have ht:=dvd_sub hh hh'
   rw[map_add,Derivation.leibniz,Derivation.leibniz] at ht
   simp only[smul_eq_mul] at ht
   convert ht using 1
   ring)
 have he:=eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)
 exact⟨L.coeff 0,by rw[←he,hA],by rw[←he,hB]⟩
include p in
theorem normalized(hv:¬ Polynomial.X∣V)
  (h₁:Horizontal d (2*x+1) V)(h₂:Horizontal d (2*x+1) W):
  ∃q:Primitive V W k x (2*x+2),sweep d q.A=0∧sweep d q.B=0:=by
 obtain⟨z,hA,hB⟩:=p.scalar_sweep hv h₁ h₂
 let a:=p.A.leadingCoeff
 have ha:a≠0:=leadingCoeff_ne_zero.mpr p.nonzeroA
 have h₀:d a=z*a:=by
  rw[show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
  rfl
 have hi:d a⁻¹+a⁻¹*z=0:=by
  have ht:=d.leibniz a a⁻¹
  rw[mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
  apply mul_left_cancel₀ ha
  rw[mul_zero]
  linear_combination -ht
 have norm {T:Polynomial E} (hT:sweep d T=C z*T):
   sweep d (C a⁻¹*T)=0:=by
  rw[Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
  calc
   _=C (d a⁻¹+a⁻¹*z)*T:=by rw[map_add,map_mul];ring
   _=0:=by rw[hi,map_zero,zero_mul]
 have he:C a⁻¹*C a=1:=by rw[←map_mul,inv_mul_cancel₀ ha,map_one]
 have hu:C a⁻¹≠(0:Polynomial E):=left_ne_zero_of_mul_eq_one he
 have hcop:IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B):=by
  obtain⟨L,M,h⟩:=p.gcd
  refine⟨C a*L,C a*M,?_⟩
  calc
   _=(C a⁻¹*C a)*(L*p.A+M*p.B):=by ring
   _=1:=by rw[he,h,one_mul]
 have hd (T:Polynomial E):(C a⁻¹*T).natDegree=T.natDegree:=
  natDegree_C_mul (inv_ne_zero ha)
 refine⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
  (hd _).trans_le p.capA,by rw[hd];exact p.capB,by rw[hd,hd];exact p.full,?_⟩,
  norm hA,norm hB⟩
 rw[show V*(C a⁻¹*p.A)+W*(C a⁻¹*p.B)=C a⁻¹*(V*p.A+W*p.B) by ring]
 exact dvd_mul_of_dvd_right p.contact _
end Primitive
end
/- AtlasDewCenter71 -/
section
variable{u:E}
def coeffDer(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem coeffDer_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (coeffDer d P).coeff i=d (P.coeff i):=rfl
theorem coeffDer_C(d:Derivation ℤ E E)(a:E):
  coeffDer d (C a)=C (d a):=by
 ext i;rw[coeffDer_coeff,coeff_C,coeff_C];split<;>simp
theorem translate_sweep(hu:d u=1)(P:Polynomial E):
  sweep d (taylor u P)=taylor u (coeffDer d P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add _ p q,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
  | succ n ih=>
   have hX:coeffDer d Polynomial.X=0:=by
    ext i;rw[coeffDer_coeff,coeff_X];split<;>simp
   rw[mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
    taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
    mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem sweep_back(hu:d u=1)(hp:sweep d P=0):
  coeffDer d (taylor (-u) P)=0:=by
 have hh:=translate_sweep hu (taylor (-u) P)
 rw[taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
 have he:=congrArg (taylor (-u)) hh.symm
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero(hu:d u=1)(hp:coeffDer d P=0)
  (hc:∀i<P.natDegree,(i+1:E)≠0)(he:eval u P=0):P=0:=by
 have hh:Horizontal d P.natDegree (taylor u P):=
  Horizontal.of_zero (by rw[translate_sweep hu,hp,map_zero])
 have h0:(taylor u P).coeff 0=0:=by rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
 have hs:(taylor u P).natDegree<P.natDegree+1:=by rw[natDegree_taylor];omega
 have h:=small_power hs (hh.extend_order h0 hc)
 have he:=congrArg (taylor (-u)) h
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem coeffDer_map(φ:F →+* E)(hd:∀x,d (φ x)=0)(p:Polynomial F):
  coeffDer d (p.map φ)=0:=by
 ext i;rw[coeffDer_coeff,coeff_map,hd,coeff_zero]
end
end Dew71
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
/- AtlasDewFreshBase71 -/
section
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def NaturalDeriv(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E):=
 ∀p:Polynomial k,d (algebraMap (Polynomial k) E p)=algebraMap (Polynomial k) E (derivative p)
theorem fractions_field(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Fractions (algebraMap (Polynomial k) E):=by
 intro z
 obtain⟨p,q,hq,h⟩:=IsFractionRing.div_surjective (Polynomial k) z
 have hn:algebraMap (Polynomial k) E q≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 exact⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem natural_exists(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:∃d:Derivation ℤ E E,NaturalDeriv k d:=by
 let D:Derivation ℤ (Polynomial k) (Polynomial k):=derivative'.restrictScalars ℤ
 apply(fractions_field k E).extend (D:=D)
 intro f hf
 have h0:=IsFractionRing.injective (Polynomial k) E
  ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
 rw[h0,map_zero]
 exact zero_mem _
theorem NaturalDeriv.var(h:NaturalDeriv k d):d (ν Polynomial.X)=1:=by
 rw[h,derivative_X,map_one]
theorem NaturalDeriv.constant(h:NaturalDeriv k d)(a:k):
  d (lifted E a)=0:=by
 change d (ν (C a))=0
 rw[h,derivative_C,map_zero]
variable[Algebra k F]
def freshMap(k E F H:Type)[Field k][Field E][Field F][Field H]
  [Algebra k F][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [Algebra (Polynomial F) H][IsFractionRing (Polynomial F) H]:E →+* H:=
 IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
  ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem freshMap_apply(p:Polynomial k):
  freshMap k E F H (ν p)=κ (p.map (algebraMap k F)):=
 IsFractionRing.lift_algebraMap _ p
variable[Algebra E H]
theorem Fresh.deriv(h:Fresh k F E H)
  (he:NaturalDeriv k d)(hf:NaturalDeriv F δ)(a:E):
  δ (algebraMap E H a)=algebraMap E H (d a):=by
 let f:=algebraMap E H
 have hp (p:Polynomial k):δ (f (ν p))=f (d (ν p)):=by
  unfold f
  rw[he,h,h,hf,derivative_map]
 obtain⟨p,q,hq,h'⟩:=fractions_field k E a
 apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
 have hh:=hp p
 rw[h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
  smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
 exact add_left_cancel hh
end
/- AtlasDewSpecial71 -/
section
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def Same(v x:F)(a:H):=
 ∃p q:Polynomial F,eval v q≠0∧eval v p=x*eval v q∧κ p=a*κ q
theorem Same.add(h:Same v x a)(g:Same v y b):Same v (x+y) (a+b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*s+q*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
 · rw[map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem Same.mul(h:Same v x a)(g:Same v y b):Same v (x*y) (a*b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_mul,eval_mul,hp,hr];ring
 · rw[map_mul,map_mul,hp',hr'];ring
theorem Same.zero(h:Same v x a)(ha:a=0):x=0:=by
 subst a
 obtain⟨p,q,hq,hp,hp'⟩:=h
 rw[zero_mul] at hp'
 have he:=(map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
 rw[he,eval_zero] at hp
 exact(mul_eq_zero.mp hp.symm).resolve_right hq
theorem same_map(ρ:E →+* F)[Algebra k F]
  (hc:∀a:k,ρ (lifted E a)=algebraMap k F a)
  (p:Polynomial k):
  eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F))=ρ (ν p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  rw[Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
  rfl
variable[Algebra k F][Algebra E H]
theorem Fresh.same(h:Fresh k F E H)(ρ:E →+* F)
  (hc:∀a:k,ρ (lifted E a)=algebraMap k F a)(w:E):
  Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w):=by
 obtain⟨p,q,hq,he⟩:=fractions_field k E w
 refine⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
 · rw[same_map ρ hc]
   exact(map_ne_zero_iff _ ρ.injective).mpr hq
 · rw[same_map ρ hc,same_map ρ hc,he,map_mul]
 · rw[←h,←h,he,map_mul]
theorem same_polynomial(hc:∀a,Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i)))(p:MvPolynomial σ E):
  Same v (φ p) (ψ p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>exact hc a
 | add _ _ h g=>rw[map_add,map_add];exact h.add g
 | mul_X _ i h=>rw[map_mul,map_mul];exact h.mul (hv i)
theorem same_prime(hc:∀a,Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))):
  RingHom.ker ψ≤RingHom.ker φ:=
 fun p hp=>(same_polynomial hc hv p).zero hp
end
end Dew71
end
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
/- AtlasDewMinor71 -/
section
theorem price_pad{I:Type} [Fintype I][DecidableEq I]
  {M:Matrix I I (MvPolynomial σ E)}{l q:ℕ}
  (u v h:I→ℕ)
  (hh:∀i j,Priced w c (h i) (u i) (v j) (M i j))
  (hu:l+(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q)
  (hD:WeightCap w c D):
  WeightCap w (r*c+q) (D^l*M.det):=by
 rw[det_apply',mul_sum]
 refine WeightCap.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
 refine WeightCap.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he,mul_zero]
   exact WeightCap.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply((hD.pow l).mul (WeightCap.prod (fun i _=>(hc i).2))).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':l+((∑i,(u (π i)-v i))+(∑i,v i))≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
def chooseRows(E:Type)[CommRing E](f:Fin k→ Col a b):=
 (1:Matrix (Col a b) (Col a b) E).submatrix f id
theorem chooseRows_map{R S:Type} [CommRing R][CommRing S]
  (η:R →+* S)(f:Fin k→ Col a b):
  (chooseRows R f).map η=chooseRows S f:=by
 ext i j:1
 simp[chooseRows,Matrix.one_apply]
theorem chooseRows_mul{R:Type} [CommRing R]
  (f:Fin k→ Col a b)(M:Matrix (Col a b) (Fin k) R):
  (chooseRows R f)*M=M.submatrix f id:=by
 ext i j:1
 change ((1:Matrix (Col a b) (Col a b) R)*M) (f i) j=M (f i) j
 exact congrArg (fun N:Matrix (Col a b) (Fin k) R=>N (f i) j) (Matrix.one_mul M)
theorem chooseRows_scale{R:Type} [CommRing R](e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q:Polynomial R)(f:Fin k→ Col a b):
  D^baseWeight a b*stackDet e (tableau P Q a b m) (chooseRows R f) =
  D^(∑i,index (f i))*stackDet e (panel D P Q a b m) (chooseRows R f):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^index (f i))
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,index (f i))= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^baseWeight a b= ∏i,h i:=by
  unfold h baseWeight
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*shiftRow P Q i (e j)=1*(D^index (e j)*shiftRow P Q i (e j))
  rw[one_mul]
 | inr i=>
  change D^index (e j)*chooseRows R f i (e j)=D^index (f i)*chooseRows R f i (e j)
  simp only[chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
  split_ifs with he
  · rw[he]
  · rw[mul_zero,mul_zero]
theorem Budget.minor(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(f:Fin k→ Col a b)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (hf:(∑i,index (f i))≤tailWeight t k):
  WeightCap w (tariff d x k t*c+m*s)
   (D^(tailWeight t k - ∑i,index (f i)) *
    stackDet e (tableau P Q a b m) (chooseRows _ f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>index (f i))
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine price_pad L (fun i=>index (e i)) J ?_ ?_ ?_ hD
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hn) (e j)
   · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
     simp only[chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
     split_ifs with he
     · rw[he]
       exact fun _=>⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
     · exact fun h=>(h rfl).elim
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   change _+(ladder m+(∑i,index (f i)))≤_+baseWeight a b
   have:=price_identity ha hb hm hd t
   omega
 · simp[J,Fintype.sum_sum_type]
end
/- AtlasDewPlate71 -/
section
theorem shift_limit(ha:A.natDegree≤t)(hb:B.natDegree≤t)
  {f:Fin k→ Col a b}(hf:tailWeight t k<(∑i,index (f i))):
  (chooseRows F f*shifts A B a b k).det=0:=by
 rw[chooseRows_mul,det_apply']
 refine sum_eq_zero fun π _=> ?_
 suffices H: ∏i,(shifts A B a b k) (f (π i)) i=0 from (mul_eq_zero_of_right _ H)
 by_contra he
 have hi (i:Fin k):index (f (π i))≤t+i.val:=by
  have hn:=prod_ne_zero_iff.mp he i (mem_univ i)
  by_contra! h
  apply hn
  cases hj:f (π i) with
  | inl j=>
   rw[hj] at h
   change (A*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right ha _).trans_lt h))
  | inr j=>
   rw[hj] at h
   change (B*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right hb _).trans_lt h))
 apply hf.not_ge
 have h:=sum_le_sum (s:=univ) (fun i _=>hi i)
 rw[Equiv.sum_comp π (fun i=>index (f i)),sum_add_distrib] at h
 simpa only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h
def Fits(φ:MvPolynomial σ E →+* F)(w:σ→ℕ)(m:ℕ)(v:F):=
 ∃g,WeightCap w m g∧φ g=v
theorem Fits.zero:Fits φ w m 0:=⟨0,WeightCap.zero,map_zero _⟩
theorem Fits.sum{ι:Type}{S:Finset ι}{v:ι→F}
  (h:∀i∈S,Fits φ w m (v i)):Fits φ w m (∑i∈S,v i):=by
 choose! g hc he using h
 exact⟨_,WeightCap.sum hc,by rw[map_sum];exact sum_congr rfl he⟩
theorem Fits.scal{v:F}(h:Fits φ w m v)(hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (z:E):Fits φ w m (ρ z*v):=by
 obtain⟨g,hg,rfl⟩:=h
 exact⟨_,hg.scal z,by rw[map_mul,hc]⟩
namespace Common
variable(H:Common φ ρ e D P Q A B)
include H
theorem minor(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (f:Fin k→ Col a b):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   (((φ D)^baseWeight a b)⁻¹*((φ D)^tailWeight (x+d) k *
    φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))):=by
 rcases le_or_gt (∑i,index (f i)) (tailWeight (x+d) k) with hf|hf
 · refine⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
   rw[←map_pow,←map_mul,←map_pow,←map_mul]
   apply congrArg φ
   rw[mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
 have hc:=H.mul (chooseRows E f)
 rw[chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
  (by have:=H.capA;omega) (by have:=H.capB;omega) hf,mul_zero] at hc
 rw[hc,mul_zero,mul_zero]
 exact Fits.zero
theorem all(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (N:Matrix (Fin k) (Col a b) E):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   ((((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c) *
    (N.map ρ*shifts A B a b k).det):=by
 rw[mul_assoc,mul_assoc,←H.mul,←Matrix.mul_one (N.map MvPolynomial.C),
  stack_sum,map_sum,mul_sum,mul_sum]
 refine Fits.sum fun f _=> ?_
 have hh:=(H.minor h hD ha hb hm hd hn f).scal H.coeff (∏i,N i (f i))
 rw[map_mul,map_prod]
 simp_rw [Matrix.map_apply,H.coeff]
 rw[map_prod] at hh
 rw[mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
 exact hh
end Common
end
/- AtlasDewVander71 -/
section
def readRow(u:Fin k→E)(y:Fin k→Bool)(a b:ℕ):Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem readRow_mul(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F)(i j:Fin k):
  ((readRow u y a b).map ρ*shifts A B a b k) i j =
   eval (ρ (u i)) (if y i then A else B)*ρ (u i^j.val):=by
 let U:Polynomial F:=if y i then 1 else 0
 let V:Polynomial F:=if y i then 0 else 1
 let L:=fun i:Fin k=>leval (ρ (u i))
 have hrow (l:Col a b):
   (readRow u y a b).map ρ i l=completion U V L a b i l:=by
  change ρ (eval (u i) (pairColumns _ _ l))=eval (ρ (u i)) (pairColumns U V l)
  cases l<;>cases hy:y i<;>simp[pairColumns,U,V,hy]
 rw[Matrix.mul_apply]
 simp_rw [hrow]
 rw[←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
 change eval _ _=_
 cases hy:y i<;>simp[U,V,hy]
theorem readRow_det(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F):
  ((readRow u y a b).map ρ*shifts A B a b k).det =
   (∏i,eval (ρ (u i)) (if y i then A else B))*ρ (vandermonde u).det:=by
 rw[RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact readRow_mul ha hb u y ρ i j
theorem Common.evals(H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:Fin k→E)(hu:Function.Injective u)(y:Fin k→Bool):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   ((((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c) *
    ∏i,eval (ρ (u i)) (if y i then A else B)):=by
 have hh:=(H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
  (vandermonde u).det⁻¹
 rw[readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
  mul_left_comm,inv_mul_cancel₀
   ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
 exact hh
end
/- AtlasDewInterpolate71 -/
section
theorem vander_eval(ρ:E →+* F)(u:Fin k→E)(h:A.natDegree<k):
  (vandermonde u).map ρ *ᵥ toFn k A=fun i=>eval (ρ (u i)) A:=by
 funext i
 have he:=functional_sum (leval (ρ (u i))) 1 (toFn k A)
 rw[ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
 refine Eq.trans ?_ he
 unfold mulVec dotProduct
 refine sum_congr rfl fun j _=> ?_
 change ρ (u i^j.val)*_=eval _ _*_
 rw[one_mul,eval_X_pow,map_pow]
theorem Fits.coeff_of_eval[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (S:Set E)(hS:S.Finite)(v:F)(w:σ→ℕ)(m:ℕ)
  (h:∀z∉S,Fits φ w m (v*eval (ρ z) A))(l:ℕ):
  Fits φ w m (v*A.coeff l):=by
 let k:=A.natDegree+1
 let e:=hS.infinite_compl.natEmbedding _
 let u:=fun i:Fin k=>(e i.val).val
 have hu:Function.Injective u:=
  fun _ _ h=>Fin.ext (e.injective (Subtype.ext h))
 have hv:=nonsing_inv_mul (vandermonde u)
  (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
 have hI:=congrArg (fun M:Matrix (Fin k) (Fin k) E=>M.map ρ) hv
 rw[Matrix.map_mul,Matrix.map_one] at hI<;>try simp
 have he:((vandermonde u)⁻¹).map ρ *ᵥ (fun i=>eval (ρ (u i)) A)=toFn k A:=by
  rw[←vander_eval ρ u (show A.natDegree<k from Nat.lt_succ_self _),
   mulVec_mulVec,hI,one_mulVec]
 by_cases hl:l<k
 · change Fits φ w m (v*toFn k A ⟨l,hl⟩)
   rw[←he,mulVec,dotProduct,mul_sum]
   refine Fits.sum fun i _=> ?_
   rw[Matrix.map_apply,mul_left_comm]
   exact(h (u i) (e i.val).property).scal hc _
 rw[coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
 exact Fits.zero
end
/- AtlasDewBlock71 -/
section
theorem Fits.prod_coeff[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (p:Fin k→ Polynomial F)(v:F)
  (h:∀u:Fin k→E,Function.Injective u →
   Fits φ w m (v * ∏i,eval (ρ (u i)) (p i))) (l:Fin k→ℕ):
  Fits φ w m (v * ∏i,(p i).coeff (l i)):=by
 let g:=fun (s:Finset (Fin k)) (u:Fin k→E) (i:Fin k)=>
  if i∈s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
 have hS (s:Finset (Fin k)) (u:Fin k→E) (hu:∀i∉s, ∀j∉s,u i=u j→i=j):
   Fits φ w m (v * ∏i,g s u i):=by
  induction s using Finset.induction_on generalizing u with
  | empty=>
   simpa[g] using h u (fun i j hh=>hu i (by simp) j (by simp) hh)
  | @insert i s hi ih=>
   rw[←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i=_ from
    if_pos (mem_insert_self i s)]
   refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
   intro z hz
   let u':=Function.update u i z
   have hu':∀a∉s, ∀b∉s,u' a=u' b→a=b:=by
    intro a ha b hb he
    by_cases ha':a=i
    · subst a
      by_contra hb'
      simp only[u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
      exact hz ⟨b,he.symm⟩
    by_cases hb':b=i
    · subst b
      simp only[u',Function.update_self,Function.update_of_ne ha'] at he
      exact(hz ⟨a,he⟩).elim
    apply hu a (by simp[ha,ha']) b (by simp[hb,hb'])
    simpa[u',ha',hb'] using he
   have hv:=ih u' hu'
   have he:(∏j∈univ.erase i,g s u' j) =
     ∏j∈univ.erase i,g (insert i s) u j:=by
    apply prod_congr rfl
    intro j hj
    simp[g,u',(mem_erase.mp hj).1]
   rw[←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
   simpa only[g,u',if_neg hi,Function.update_self] using hv
 simpa[g] using hS univ (fun _=>0) (by simp)
theorem Common.block[Infinite E](H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   Fits φ w (tariff d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then A else B).coeff (l i)):=by
 refine⟨(((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c),
  mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne,fun y l=> ?_⟩
 exact Fits.prod_coeff H.coeff (fun i=>if y i then A else B) _
  (fun u hu=>H.evals h hD ha hb hm hd hn u hu y) l
end
end Dew71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewTransverse71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
 {n p:ℕ}
theorem coeff_mono(hi:I≤P)(hd:dim I≤d):
  coeff B P d≤coeff B I d:=by
 have h:B.pull I≤B.pull P:=Ideal.comap_mono hi
 have h₁:=(B.dimension I).trans_le hd
 exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
  ((natDegree_affineHilbertPolynomial_le_of_le h).trans h₁) h₁
   (eventually_eval_affineHilbertPolynomial_le_of_le h)
theorem Still.coefficient(hp:P.IsPrime)(hg:g∈P)(ht:D g∉P)
  (hc:∀i:ℕ,i<n→(i+1:MvPolynomial σ E)∉P)
  (hd:dim I≤d)(h:I≤Still.ideal D P n):
  n*coeff B P d≤coeff B I d:=by
 induction n generalizing I with
 | zero=>
  rw[Nat.cast_zero,zero_mul]
  exact coeff_nonneg hd
 | succ n ih=>
  have h₁:I⊔Ideal.span {g}≤P:=
   sup_le (fun f hf=>Still.now (mem_ideal.mp (h hf))) ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₂:I.colon {g}≤Still.ideal D P n:=by
   intro f hf
   have hfg:=Submodule.mem_colon_singleton.mp hf
   rw[smul_eq_mul] at hfg
   exact Still.cancel hp hg ht (fun i hi=>hc i (by omega)) (mem_ideal.mp (h hfg))
  have h₃:=ih (fun i hi=>hc i (by omega))
   ((natDegree_affineHilbertPolynomial_le_of_le (I:=I) (show I≤I.colon {g} from Ideal.le_colon)).trans hd) h₂
  have h₄:=coeff_mono (B:=B) h₁ ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hd)
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add h₄ h₃).trans (coeff_step hd g)
omit [Finite σ] in
theorem excludes_cast[CharP E p](hp:P.IsPrime)(hn:n<p):
  ∀i:ℕ,i<n→(i+1:MvPolynomial σ E)∉P:=by
 intro i hi ht
 have hc:(↑(i+1:ℕ):E)≠0:=
  fun h=>Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E p _).mp h)
 have he:=Ideal.mul_mem_left P (C ((↑(i+1:ℕ):E)⁻¹)) ht
 rw[←Nat.cast_add_one,←map_natCast (MvPolynomial.C (σ:=σ) (R:=E)),←map_mul,
  inv_mul_cancel₀ hc,map_one] at he
 exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr he)
theorem Tangent.of_budget[CharP E p](hp:P.IsPrime)
  (hn:n<p)(hd:dim I≤d)(h:I≤Still.ideal D P n)
  (hc:coeff B I d<n*coeff B P d):Tangent D P:=by
 intro g hg
 by_contra ht
 exact hc.not_ge (Still.coefficient hp hg ht (excludes_cast hp hn) hd h)
end Dew71
end
end
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewPreserve71 -/
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Tangent
section
variable{R:Type} [CommRing R]{δ:Derivation ℤ R R}{I J:Ideal R}
theorem multiply(h:Tangent δ I)(h':Tangent δ J):Tangent δ (I*J):=by
 intro x hx
 refine Submodule.mul_induction_on hx (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
 · rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
   exact(I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
 rw[map_add]
 exact(I*J).add_mem ha hb
theorem power(h:Tangent δ I)(n:ℕ):Tangent δ (I^n):=by
 induction n with
 | zero=>intro _ _;simp
 | succ n ih=>rw[pow_succ];exact ih.multiply h
theorem principal{Q:R}(h:δ Q∈Ideal.span {Q}):Tangent δ (Ideal.span {Q}):=by
 intro f hf
 obtain⟨g,rfl⟩:=Ideal.mem_span_singleton.mp hf
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
  (Ideal.mul_mem_left _ _ h)
theorem inside(h:Tangent δ I)(hI:I≤J){f:R}(hf:f∈I)(n:ℕ):
  Still δ J n f:=fun i hi=>hI (h.still hf n i hi)
end
theorem thickened{σ:Type} [Fintype σ]{d:Derivation ℤ E E}
  {x:σ→E}{V:σ→MvPolynomial σ E}{A:MvPolynomial σ E}
  (hv:∀i,eval x (V i)=eval x A*d (x i))(n:ℕ):
  Tangent (dr d A V) (thick x n):=by
 rw[thick_eq_pow]
 apply Tangent.power
 intro Q hQ
 rw[thick_one,aeval_eq_eval] at hQ ⊢
 rw[dr_eval _ _ _ _ hv,hQ,map_zero,mul_zero]
end Tangent
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}  {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
/- AtlasDewDriven71 -/
section
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
def Motion.differential(M:Motion E Coord)(d:Derivation ℤ E E):=dr d M.D M.v
theorem Motion.Small.growth{W:Coord→ℕ}{k:ℕ}(h:M.Small W s)
  (hQ:WeightCap W (k*s) Q):
  WeightCap W ((k+1)*s) (M.differential d Q):=by
 rw[Nat.succ_mul]
 exact dr_cap _ _ _ h.denom h.velocity hQ
theorem freeze_full(x:Coord→E):freeze 2 x=x:=by
 funext k
 rw[freeze,ite_eq_left (by omega)]
def scalarMotion(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):=
 Implicit.motion d (after 2) Q 2 0
theorem scalar_fixed(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (scalarMotion d Q).differential d Q=0:=by
 have h:=Implicit.delta_Q d (after 2) Q 2
 rw[Implicit.delta,dr_apply] at h
 unfold scalarMotion Motion.differential
 rw[dr_apply]
 simp only[Implicit.motion,mul_assoc]
 rw[←mul_sum,←mul_add,h,mul_zero]
theorem Aligned.full_regular(ha:Aligned d x 2)
  (hQ:eval x Q=0)(hA:eval x (pderiv 2 Q)≠0):
  (scalarMotion d Q).Regular d x:=
 by simpa only[freeze_full,scalarMotion] using ha.regular (fun _ _=>by omega) hQ hA
end
/- AtlasDewCheck71 -/
section
variable{M:Motion E Coord}{c:ℚ}
def Motion.check(M:Motion E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem Motion.Small.check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y):=by
 have hh:=(basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem JetData.check(h:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:f.gap=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.check d basis ι u n y∈thick (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.sample_stream hm hc h.constant h.unit h.char z hz
 exact(basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
end
end
end Dew71
end
end
/- AtlasDewOrbit71 -/
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 3)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
structure Orbit(φ:MvPolynomial (Fin 3) E →+* F) (M:Motion E (Fin 3))
  (d:Derivation ℤ E E)(δ:Derivation ℤ F F):Prop where
 coeff:∀P,φ (M.differential d P)=φ M.D*δ (φ P)
 denom:φ M.D≠0
 rate:φ M.R=δ (φ M.D)
namespace Orbit
theorem exists_orbit(h:Fractions φ)(ht:Tangent (M.differential d) (RingHom.ker φ))
  (hu:φ M.D≠0)(hr:φ (M.differential d M.D)=φ M.D*φ M.R):
  ∃δ,Orbit φ M d δ:=by
 obtain⟨D,hD⟩:=h.extend ht
 let δ:Derivation ℤ F F:=(φ M.D)⁻¹•D
 have he (P:MvPolynomial (Fin 3) E):φ (M.differential d P)=φ M.D*δ (φ P):=by
  change _=φ M.D*((φ M.D)⁻¹*D (φ P))
  rw[←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
 exact⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩
theorem base(h:Orbit φ M d δ)(c:E):
  δ (φ (C c))=φ (C (d c)):=by
 apply mul_left_cancel₀ h.denom
 rw[←h.coeff,Motion.differential,dr_C,map_mul]
theorem recurrence_aux(δ:Derivation ℤ F F)(a z y:F)(i:ℕ)
  (ha:a≠0)
  (h:a^(i+1)*y=(i+1:F)⁻¹*(a*δ (a^i*z)-(i:F)*(δ a*(a^i*z))))
  (hi:(i+1:F)≠0):
  δ z=(i+1:F)*y:=by
 have h₀:=advance δ a z (δ z/(i+1:F)) i hi (by rw[mul_div_cancel₀ _ hi])
 rw[mul_assoc (i:F)] at h₀
 have he:=mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
 rw[he,mul_div_cancel₀ _ hi]
theorem horizontal(h:Orbit φ M d δ)(hc:∀i,i+1<n→(i+1:E)≠0):
  Horizontal δ (n-1) (unwind φ M.D (M.flow d) n):=by
 rw[Horizontal.recurrence]
 intro i hi
 have hi':i+1<n:=by omega
 have hi₀:(i+1:F)≠0:=by
  have he:=(map_ne_zero_iff (φ.comp MvPolynomial.C)
   (RingHom.injective _)).mpr (hc i hi')
  simpa using he
 apply recurrence_aux _ (φ M.D) _ _ _ h.denom _ hi₀
 have hh:=unwind_coeff h.denom (M.flow d) _ hi'
 rw[Motion.flow,Motion.step,←Motion.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
  h.rate,unwind_coeff h.denom _ i (by omega:i<n)] at hh
 have he:φ (C (i+1:E)⁻¹)=(i+1:F)⁻¹:=by
  change (φ.comp C) _=_
  rw[map_inv₀,map_add,map_natCast,map_one]
 rw[he] at hh
 simpa only[map_natCast,map_add,map_one] using hh.symm
end Orbit
end Dew71
end
end
/- AtlasDewContinuation71 -/
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
theorem continuation
  (hc:∀i<n,(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:Horizontal d n V)(h₂:Horizontal d n W)
  (hx:k<x)(hn:2*x≤n+1)
  (hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y (n+1),
   sweep d q.A=0∧sweep d q.B=0:=by
 obtain⟨A,B,ha⟩:=approx_of_singular hx hs
 obtain⟨y,hy,hxy,⟨p⟩⟩:=square_primitive ha hv hw
 have hd:2*y+1≤n:=by omega
 obtain⟨q,hA,hB⟩:=p.normalized hv (h₁.mono hd) (h₂.mono hd)
 have H:=(h₁.mul (Horizontal.of_zero hA)).add (h₂.mul (Horizontal.of_zero hB))
 have hcontact:=H.extend_order (X_pow_dvd_iff.mp q.contact 0 (by omega)) hc
 exact⟨y,hy,hxy,⟨q.A,q.B,q.nonzeroA,q.nonzeroB,q.gcd,
  q.capA,q.capB,q.full,hcontact⟩,hA,hB⟩
theorem continue_n(hn:2*x≤n)(hc:∀i,i+1<n→(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:Horizontal d (n-1) V)(h₂:Horizontal d (n-1) W)
  (hx:k<x)(hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y n,
   sweep d q.A=0∧sweep d q.B=0:=by
 have hh:=continuation (n:=n-1) (fun i hi=>hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
 rwa[Nat.sub_add_cancel (by omega:1≤n)] at hh
end Dew71
end
end
/- AtlasDewPair71 -/
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 3)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
def baseMap(φ:MvPolynomial (Fin 3) E →+* F):E →+* F:=
 φ.comp MvPolynomial.C
def row(φ:MvPolynomial (Fin 3) E →+* F)(ι:K →+* E)(u:E)
  (G:Polynomial F)(P Q:Polynomial K):=
 (translate ι u P).map (baseMap φ)-(translate ι u Q).map (baseMap φ)*G
abbrev ProjectivePair(φ:MvPolynomial (Fin 3) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem translate_fixed(hc:∀a,d (ι a)=0)(hu:d u=1)(P:Polynomial K):
  sweep δ ((translate ι u P).map (baseMap φ))=0:=by
 have hρ (a:E):δ (baseMap φ a)=baseMap φ (d a):=h.base a
 ext i
 rw[sweep_coeff,coeff_map,coeff_map,hρ,translated_derivative hc hu,
  map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]
theorem horizontal_row(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)(P Q:Polynomial K):
  Horizontal δ (n-1) (row φ ι u (unwind φ M.D (M.flow d) n) P Q):=
 (Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu P)).sub
  ((Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu Q)).mul (h.horizontal hchar))
theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end Dew71
end
end
/- AtlasDewRecon71 -/
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}  {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
theorem scalar_rate(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (scalarMotion d Q).differential d (scalarMotion d Q).D =
   (scalarMotion d Q).D*(scalarMotion d Q).R:=by
 have he (P:MvPolynomial Coord E):
   (scalarMotion d Q).differential d P =
    pderiv 2 Q*(Implicit.delta d (after 2) Q 2 P):=by
  unfold scalarMotion Motion.differential Implicit.delta
  rw[dr_apply,dr_apply]
  simp only[Implicit.motion,mul_add,mul_sum,mul_assoc]
 rw[he]
 simp only[scalarMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
 ring
structure Reconstruction(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 moving:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:ProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
 left:sweep deriv pair.A=0
 right:sweep deriv pair.B=0
end Dew71
end
namespace Dew71
structure Rate where
 x:ℕ
def Rate.wt(r:Rate)(d:ℕ):=r.x*r.x+2*r.x-d*d
structure Rate.Valid(r:Rate) (d:ℕ):Prop where
 degree:d≤21105
 upper:r.x≤41970
 charges:(r.x+d+2)*1000000+r.wt d≤65000000000
end Dew71
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
/- AtlasDewBack71 -/
section
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def back(ρ:E →+* F)(u:E)(z:F)(A:Polynomial F):=
 C z*taylor (-(ρ u)) A
theorem back_eval(u y:E)(z:F):
  eval (ρ y) (back ρ u z A)=z*eval (ρ (y-u)) A:=by
 rw[back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]
theorem back_degree(ρ:E →+* F)(u:E){z:F}(hz:z≠0)(A:Polynomial F):
  (back ρ u z A).natDegree=A.natDegree:=by
 rw[back,natDegree_C_mul hz,natDegree_taylor]
theorem back_fixed{δ:Derivation ℤ F F}{u:E}
  (hu:δ (ρ u)=1)(hA:sweep δ A=0){z:F}(hz:δ z=0):
  coeffDer δ (back ρ u z A)=0:=by
 rw[back,Derivation.leibniz,sweep_back hu hA,coeffDer_C,hz,map_zero,smul_zero,smul_zero,zero_add]
theorem back_unit(ρ:E →+* F)(u:E)(hA:A≠0):
  (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree=1:=by
 rw[back,coeff_C_mul,coeff_taylor_natDegree,
  inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]
theorem back_scale_fixed{δ:Derivation ℤ F F}{v:F}
  (hv:δ v=1)(hA:sweep δ A=0):δ A.leadingCoeff⁻¹=0:=by
 have h:=congrArg (fun p:Polynomial F=>p.coeff A.natDegree) (sweep_back hv hA)
 rw[coeffDer_coeff,coeff_taylor_natDegree,coeff_zero] at h
 rw[Derivation.leibniz_inv,h]
 simp
theorem Common.back[Infinite E](H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:E){z:F}(hz:z≠0):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   Fits φ w (tariff d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then Dew71.back ρ u z A else Dew71.back ρ u z B).coeff (l i)):=by
 let g:=((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c
 have hg:g≠0:=mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne
 refine⟨g*(z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l=> ?_⟩
 refine Fits.prod_coeff H.coeff
  (fun i=>if y i then Dew71.back ρ u z A else Dew71.back ρ u z B) _ ?_ l
 intro p hp
 have he (i:Fin k):
   eval (ρ (p i)) (if y i then Dew71.back ρ u z A else Dew71.back ρ u z B) =
   z*eval (ρ (p i-u)) (if y i then A else B):=by
  cases hy:y i<;>exact back_eval _ _ _
 simp_rw [he]
 rw[prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
  inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
 exact H.evals h hD ha hb hm hd hn (fun i=>p i-u)
  (fun _ _ h=>hp (sub_left_inj.mp h)) y
end
/- AtlasDewBlockBound71 -/
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 3)}
 {n a k x s:ℕ}{w:Fin 3→ℕ}{r:Rate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
theorem Rate.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  tariff a x k (x+a)*s+(2*x+k)*s≤k*(65000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 have hh:=h.charges
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold Rate.wt at hh
 unfold tariff
 rw[←hk] at hh
 have he:k*65000=65000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)
def A:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (baseMap φ u)=1:=by
 have he:h.deriv (baseMap φ u)=baseMap φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):coeffDer h.deriv h.A=0∧coeffDer h.deriv h.B=0:=
 let hf:=back_scale_fixed (h.center hu) h.left
 ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 back_unit _ _ h.pair.nonzeroA
theorem block_aux [Infinite E] (g : Reconstruction φ b ι u M d n r.x)
    (hr : r.Valid b.d) (hk : k = 1000000)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 2*r.x+k ≤ n) (hs : M.Small w s) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (k*(65000*s)) (v * ∏ i,(if y i then g.A else g.B).coeff (l i)) := by
  have hd := g.lower
  have hx := g.upper
  have hk' : 0 < k := by omega
  have hm : 2*g.size+k ≤ n := by omega
  let e : (Fin (2*g.size+k) ⊕ Fin k) ≃ Col (g.size+b.d+k) (g.size-b.d+k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) g.orbit.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let H := Classical.choice (g.pair.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := H.back hc hs.denom rfl (by omega) rfl hd hm u
    (inv_ne_zero (leadingCoeff_ne_zero.mpr g.pair.nonzeroA))
  refine ⟨v,hv,fun y l => ?_⟩
  obtain ⟨p,hp,he'⟩ := he y l
  exact ⟨p,hp.mono (hr.block hk hd hx _),he'⟩
end Reconstruction
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 3) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 3)}
 {n a k x s:ℕ}{w:Fin 3→ℕ}{r:Rate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
/- AtlasDewOrigin71 -/
section
theorem shifted_value(ρ:E →+* F)(ι:K →+* E)(u:E)(P:Polynomial K):
  eval 0 ((translate ι u P).map ρ)=eval (ρ u) (P.map (ρ.comp ι)):=by
 rw[translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]
theorem back_value(ρ:E →+* F)(u:E)(z:F)(P:Polynomial F):
  eval (ρ u) (back ρ u z P)=z*eval 0 P:=by
 rw[back_eval,sub_self,map_zero]
theorem back_coprime(h:IsCoprime P Q)(ρ:E →+* F)(u:E)(hz:z≠0):
  IsCoprime (back ρ u z P) (back ρ u z Q):=by
 obtain⟨x,y,he⟩:=h.map (taylorAlgHom (-(ρ u))).toRingHom
 change x*taylor _ P+y*taylor _ Q=1 at he
 refine⟨C z⁻¹*x,C z⁻¹*y,?_⟩
 rw[back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
  ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]
theorem back_ne(ρ:E →+* F)(u:E)(hz:z≠0)(hp:P≠0):
  back ρ u z P≠0:=
 mul_ne_zero (C_ne_zero.mpr hz)
  ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)
theorem mix_unit(b:f.Basis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.mixP χ A B)=z*eval v (b.mixQ χ A B)):
  eval v (b.mixQ χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'
end
/- AtlasDewOriginValue71 -/
section
namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)
def num:=b.mixP ((baseMap φ).comp ι) h.A h.B
def den:=b.mixQ ((baseMap φ).comp ι) h.A h.B
theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)
theorem coprime:IsCoprime h.A h.B:=
 back_coprime h.pair.gcd _ _ h.normalizer
theorem neA:h.A≠0:=back_ne _ _ h.normalizer h.pair.nonzeroA
theorem neB:h.B≠0:=back_ne _ _ h.normalizer h.pair.nonzeroB
theorem value(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.num=φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den:=by
 have hh:=b.source_generic ι u hf (φ:=φ)
  (ρ:=baseMap φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[Motion.flow];exact h.moving) hn
 obtain⟨G,hG⟩:=h.pair.contact
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ)))*eval 0 h.pair.B=0 at hc
 simp only[shifted_value] at hc
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.den≠0:=by
 apply mix_unit _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((baseMap φ).injective he)
theorem constMap(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((baseMap φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (baseMap φ (ι a))=baseMap φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  coeffDer h.deriv h.num=0∧coeffDer h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
  coeffDer_map _ (h.constMap hc),smul_zero,zero_add]
end Reconstruction
end
/- AtlasDewPhysical71 -/
section
structure Physical(δ:Derivation ℤ F F) (v z:F) (P Q:Polynomial F):Prop where
 deriv:δ v=1
 left:coeffDer δ P=0
 right:coeffDer δ Q=0
 live:eval v Q≠0
 value:eval v P=z*eval v Q
 num:P.natDegree≤242912
 den:Q.natDegree≤106531
namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)
theorem pair_deg:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩
theorem fit(hx:x≤2*f.gap):Fit (94428+2*f.gap) (178286+f.gap+2*f.gap) h.num h.den:=by
 let g:=b.lift ((baseMap φ).comp ι)
 apply g.fitL.combine g.fitR h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.pair_deg.1]
   have:=b.leftSize
   have:=h.pair.capA
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.pair_deg.2]
   have:=b.rightSize
   have:=h.pair.capB
   have:=h.upper
   omega
theorem physical(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,nodeAt ι u i≠0)(hn:0<n)(hx:x≤2*f.gap):
  Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 have:=f.low
 have:=f.high
 have hh':=(h.fit hx).num
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,by omega,by omega⟩
end Reconstruction
end
/- AtlasDewRawJet71 -/
section
variable{i j:ℕ}
def rawJet(P Q:Polynomial F):ℕ→ Polynomial F
 | 0=>P
 | i+1=>Q*derivative (rawJet P Q i)-C (i+1:F)*derivative Q*rawJet P Q i
theorem const_derivative(h:coeffDer δ P=0):
  coeffDer δ (derivative P)=0:=by
 ext i
 have h':δ (P.coeff (i+1))=0:=by rw[←coeffDer_coeff,h,coeff_zero]
 rw[coeffDer_coeff,coeff_derivative,Derivation.leibniz,h']
 simp
theorem const_eval(hv:δ v=1)(h:coeffDer δ P=0):
  δ (eval v P)=eval v (derivative P):=by
 have hh:=congrArg (fun q:Polynomial F=>q.coeff 0) (translate_sweep hv P)
 rw[sweep_coeff,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
  taylor_coeff_one,h] at hh
 simpa using sub_eq_zero.mp (show δ (eval v P)-eval v (derivative P)=0 by simpa using hh)
theorem rawJet_fixed(hP:coeffDer δ P=0)(hQ:coeffDer δ Q=0)(i:ℕ):
  coeffDer δ (rawJet P Q i)=0:=by
 induction i with
 | zero=>exact hP
 | succ i ih=>
  rw[rawJet,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
   hQ,const_derivative ih,ih,const_derivative hQ,coeffDer_C]
  simp
theorem rawJet_degree(hp:P.natDegree≤242912)(hq:Q.natDegree≤106531)
  (i:ℕ):(rawJet P Q i).natDegree≤136637+(i+1)*106531:=by
 induction i with
 | zero=>exact hp.trans (by decide)
 | succ i ih=>
  rw[rawJet,Nat.succ_mul]
  apply(natDegree_sub_le ..).trans
  have hd:=natDegree_derivative_le (rawJet P Q i)
  have he:=natDegree_derivative_le Q
  apply max_le
  · exact(natDegree_mul_le ..).trans (by omega)
  · exact(natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
     (by omega))
theorem rawJet_value(h:Physical δ v z P Q)(i:ℕ):
  eval v (rawJet P Q i)=(δ^[i] z)*(eval v Q)^(i+1):=by
 induction i with
 | zero=>rw[rawJet,pow_one,Function.iterate_zero_apply,h.value]
 | succ i ih=>
  have he:=congrArg δ ih
  rw[const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
   Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
   smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
  rw[rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
  push_cast
  ring
end
end
end Dew71
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
section
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
/- AtlasDewFreshJet71 -/
section
def newJet(H:Type)[Field H][Algebra (Polynomial F) H]
  (P Q:Polynomial F)(i:ℕ):=
 algebraMap (Polynomial F) H (rawJet P Q i)/algebraMap (Polynomial F) H Q^(i+1)
theorem rawJet_map(ρ:F →+* H)(P Q:Polynomial F)(i:ℕ):
  (rawJet P Q i).map ρ=rawJet (P.map ρ) (Q.map ρ) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  rw[rawJet,rawJet,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
   Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]
theorem fresh_eval(P:Polynomial F):
  eval (κ Polynomial.X) (P.map (lifted H))=κ P:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,eval_add,hp,hq,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
  rfl
theorem Physical.new_live(h:Physical δ₀ v x P Q):κ Q≠0:=
 (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he=>
  h.live (by rw[he,eval_zero])
theorem Physical.fresh_trajectory(h:Physical δ₀ v x P Q)(hd:NaturalDeriv F δ):
  Physical δ (κ Polynomial.X) (κ P/κ Q) (P.map (lifted H)) (Q.map (lifted H)):=by
 refine⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
  ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
 · rw[fresh_eval]
   exact h.new_live
 · rw[fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]
theorem Physical.new_value(h:Physical δ₀ v x P Q)(hd:NaturalDeriv F δ)(i:ℕ):
  newJet H P Q i=δ^[i] (κ P/κ Q):=by
 have hh:=rawJet_value (h.fresh_trajectory hd) i
 rw[←rawJet_map,fresh_eval,fresh_eval] at hh
 exact(div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh
theorem Physical.same_jet(h:Physical δ₀ v x P Q)(i:ℕ):
  Same v (δ₀^[i] x) (newJet H P Q i):=by
 refine⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
 · rw[eval_pow]
   exact pow_ne_zero _ h.live
 · rw[eval_pow]
   exact rawJet_value h i
 · rw[newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]
end
/- AtlasDewClearing71 -/
section
variable{l t:ℕ}
def Cleared(δ₀:Derivation ℤ F F)(v:F)(Q:Polynomial F)(n g:ℕ)
  (x:F)(a:H):=
 ∃R:Polynomial F,coeffDer δ₀ R=0∧R.natDegree≤g+n*106531 ∧
  eval v R=x*(eval v Q)^n∧κ R=a*(κ Q)^n
namespace Cleared
theorem mono(h:Cleared δ₀ v Q n i x a)(hi:i≤j):
  Cleared δ₀ v Q n j x a:=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 exact⟨R,hR,by omega,hx,ha⟩
theorem one:Cleared δ₀ v Q 0 0 1 (1:H):=⟨1,by simp,by simp,by simp,by simp⟩
theorem zero:Cleared δ₀ v Q n i 0 (0:H):=⟨0,by simp,by simp,by simp,by simp⟩
theorem mul(h:Cleared δ₀ v Q n i x a)(g:Cleared δ₀ v Q m j y b):
  Cleared δ₀ v Q (n+m) (i+j) (x*y) (a*b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R*S,by rw[Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
  (natDegree_mul_le ..).trans (by rw[add_mul];omega),?_,?_⟩
 · rw[eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
 · rw[map_mul,ha,hb,pow_add,mul_mul_mul_comm]
theorem add(h:Cleared δ₀ v Q n i x a)(g:Cleared δ₀ v Q n i y b):
  Cleared δ₀ v Q n i (x+y) (a+b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R+S,by rw[map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
 · rw[eval_add,hx,hy,add_mul]
 · rw[map_add,ha,hb,add_mul]
theorem pad(h:Cleared δ₀ v Q n i x a)(hn:n≤ m)
  (hQ:coeffDer δ₀ Q=0)(hd:Q.natDegree≤106531):
  Cleared δ₀ v Q m i x a:=by
 have hu:Cleared δ₀ v Q 1 0 1 (1:H):=⟨Q,hQ,by omega,by simp,by simp⟩
 induction hn with
 | refl=>exact h
 | step _ ih=>simpa using ih.mul hu
theorem pow(h:Cleared δ₀ v Q n i x a)(l:ℕ):
  Cleared δ₀ v Q (l*n) (l*i) (x^l) (a^l):=by
 induction l with
 | zero=>rw[zero_mul,zero_mul,pow_zero,pow_zero];exact one
 | succ l ih=>rw[Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem prod{s:Finset σ}{X₀:σ→F}{X₁:σ→H}{r g:σ→ℕ}
  (h:∀i∈s,Cleared δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)):
  Cleared δ₀ v Q (∑i∈s,r i) (∑i∈s,g i) (∏i∈s,X₀ i) (∏i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
  exact(h _ (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem sum{s:Finset σ}{X₀:σ→F}{X₁:σ→H}
  (h:∀i∈s,Cleared δ₀ v Q n j (X₀ i) (X₁ i)):
  Cleared δ₀ v Q n j (∑i∈s,X₀ i) (∑i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty];exact zero
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h _ (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
end Cleared
end
end
/- AtlasDewClearTerms71 -/
section
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
variable{r:σ→ℕ}{N g:ℕ}
theorem Physical.jet_cleared(h:Physical δ₀ v x P Q)(i:ℕ):
  Cleared δ₀ v Q (i+1) 136637 (δ₀^[i] x) (newJet H P Q i):=
 ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree h.num h.den _,
  rawJet_value h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩
theorem Cleared.continue_value(h:Cleared δ₀ v Q N g x a)
  (hv:δ₀ v=1)(hq:Q≠0)(hn:∀i<g+N*106531,(i+1:F)≠0)
  (hx:x=0):a=0:=by
 obtain⟨R,hR,hd,he,ha⟩:=h
 rw[hx,zero_mul] at he
 rw[const_zero hv hR (fun i hi=>hn i (hi.trans_le hd)) he,map_zero] at ha
 exact(mul_eq_zero.mp ha.symm).resolve_right
  (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))
theorem clear_product[Fintype σ]
  (hc:∀j,Cleared δ₀ v Q (r j+1) 136637
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))(a:σ →₀ ℕ):
  Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (136637*a.degree)
   (φ (∏j,MvPolynomial.X j^a j)) (ψ (∏j,MvPolynomial.X j^a j)):=by
 rw[map_prod,map_prod]
 simp_rw [map_pow]
 have h:=Cleared.prod (s:=univ) (fun j _=>(hc j).pow (a j))
 have he:a.degree= ∑j,a j:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp
 rw[Finsupp.weight_eq_sum,he]
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h
 rw[add_comm,mul_comm 136637]
 exact h
def Height(t g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 ∀a∈R.support,(R.coeff a).natDegree+t*a.degree≤g
def Sheet(r:σ→ℕ)(N g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 Height 136637 g R∧ ∀a∈R.support,a.degree+Finsupp.weight r a≤N
theorem clear_terms[Fintype σ]{R:MvPolynomial σ (Polynomial k)}
  (hc:∀p:Polynomial k,Cleared δ₀ v Q 0 p.natDegree
   (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
  (hv:∀j,Cleared δ₀ v Q (r j+1) 136637
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
  (hQ:coeffDer δ₀ Q=0)(hd:Q.natDegree≤106531)
  (h:Sheet r N g R):
  Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)):=by
 rw[MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
 refine Cleared.sum fun a ha=> ?_
 rw[MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
  map_mul,map_mul]
 have he:=(hc (R.coeff a)).mul (clear_product hv a)
 rw[zero_add] at he
 exact(he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end
/- AtlasDewNewPoint71 -/
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
def newPoint(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>newJet H P Q i)
structure OldPoint(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,baseMap φ (lifted E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
variable[Algebra E H][Algebra k F]
variable(h:OldPoint k φ δ₀ P Q)(hf:Fresh k F E H)
theorem newPoint_var(P Q:Polynomial F)(i:Coord):
  newPoint E H P Q (MvPolynomial.X i)=newJet H P Q i:=by
 rw[newPoint,MvPolynomial.aeval_X]
include h hf in
theorem OldPoint.specialize:
  RingHom.ker (newPoint E H P Q).toRingHom≤RingHom.ker φ:=by
 refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
   rw[show newPoint E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (newPoint E H P Q).commutes _]
   exact hf.same (baseMap φ) h.scale a
 · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
   rw[h.jets i,newPoint_var]
   exact h.old.same_jet i
include h hf in
theorem OldPoint.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:Sheet Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*106531,(i+1:F)≠0):
  newPoint E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.live (by rw[hh,eval_zero])
 refine Cleared.continue_value (clear_terms (φ:=φ)
  (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,same_map (baseMap φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((newPoint E H P Q).commutes _).symm
 · intro j
   change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
   rw[h.jets j,newPoint_var]
   exact h.old.jet_cleared _
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
/- AtlasDewJetOrbit71 -/
section
theorem scalar_next(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (i:Coord)(hi:i<2):
  (scalarMotion d R).v i=(scalarMotion d R).D*MvPolynomial.X ⟨i.val+1,by omega⟩:=by
 simp only[scalarMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
  dite_eq_left hi,mul_assoc]
theorem Orbit.lower(h:Orbit φ (scalarMotion d R) d δ₀):
  ∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0)):=by
 have he (i:Coord) (hi:i<2):
   φ (MvPolynomial.X ⟨i.val+1,by omega⟩)=δ₀ (φ (MvPolynomial.X i)):=by
  have hh:=h.coeff (MvPolynomial.X i)
  rw[Motion.differential,dr_X,scalar_next _ _ i hi,map_mul] at hh
  exact mul_left_cancel₀ h.denom hh
 intro i
 fin_cases i
 · rfl
 · exact he 0 (by decide)
 · exact(he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
theorem last_velocity(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 2)-ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)):=by
   rw[Motion.differential,dr_X]
   by_cases he:i=2
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem orbit_last(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 2 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=last_velocity hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=last_velocity hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]
end
/- AtlasDewNewOrbit71 -/
section
variable[Algebra k F][Algebra E H]
theorem OldPoint.orbit(h:OldPoint k φ δ₀ P Q)
  (hf:Fresh k F E H)(he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hR:newPoint E H P Q R=0)(hs:φ (pderiv 2 R)≠0):
  Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ:=by
 let g:=newPoint E H P Q
 have hp:g (pderiv 2 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (scalarMotion d R).D≠0:=by
  change g (pderiv 2 R*pderiv 2 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((scalarMotion d R).v i)=g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
   rw[scalar_next _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
   exact Function.iterate_succ_apply' _ _ _
theorem Reconstruction.old(h:Reconstruction φ b ι (ν Polynomial.X)
  (scalarMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤2*f.gap):
  OldPoint k φ h.deriv h.num h.den:=by
 refine⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (baseMap φ (lifted E c)) =
   baseMap φ (d (lifted E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
end
end
end Dew71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewStaticPair71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
section
structure FixedPair(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 capA:A.natDegree≤y+b.d
 capB:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:coeffDer δ A=0
 right:coeffDer δ B=0
theorem Reconstruction.mapped_pair(h:Reconstruction φ b ι u M d n s)
  (hd:NaturalDeriv F δ):
  FixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (lifted H)
 have ha:(h.A.map (lifted H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
 have hb:(h.B.map (lifted H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.capA,by rw[hb];exact h.pair.capB,
  by rw[ha,hb];exact h.pair.full,
  coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem FixedPair.candidate(h:FixedPair δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a)
  (hn:0<n)
  (he:eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)):
  ∃p:ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B:=by
 let T:=taylorAlgHom (baseMap ψ u)
 have hd:δ (baseMap ψ u)=1:=by
  have h':δ (baseMap ψ u)=baseMap ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
  by rw[hT];exact h.capB,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:coeffDer δ P=0):
   Horizontal δ (n-1) (T P):=by
  apply Horizontal.of_zero
  change sweep δ (taylor _ P)=0
  rw[translate_sweep hd,hP,map_zero]
 have hh:=((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[Motion.flow];exact hm) hn
 have hc':=hh.extend_order
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (baseMap ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.S
 simp only[ht,Motion.flow,hP,hQ,hR,hS]
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
/- AtlasDewContinued71 -/
section
structure Continued(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 moving:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a
 fresh:∀i,nodeAt ι u i≠0
 pair:∃p:ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B
theorem Continued.block [Infinite E] (g : Continued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(65000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
/- AtlasDewContinueCheck71 -/
section
theorem Primitive.singular{V W:Polynomial H}(p:Primitive V W t y n)
  (hy:y<s)(hn:2*s≤n):
  (square V W (s+t) (s-t)).det=0:=by
 have hb:=p.capB
 let v:=Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
 have ha:leftPoly v=p.A:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (p.capA.trans_lt (Nat.add_lt_add_right hy _))
 have hh:rightPoly v=p.B:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega:p.B.natDegree<s-t)
 refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
 · intro hv
   rw[hv] at ha
   exact p.nonzeroA (by simpa[leftPoly] using ha.symm)
 rw[square_kernel,ha,hh]
 exact dvd_trans (pow_dvd_pow _ (by omega)) p.contact
theorem Continued.singular (g : Continued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
/- AtlasDewTransport71 -/
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem base_is(θ:MvPolynomial Coord E →ₐ[E] H):
  baseMap θ.toRingHom=algebraMap E H:=RingHom.ext fun x=>θ.commutes x
theorem Fresh.const_map(h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀):
  (algebraMap E H).comp ι=(lifted H).comp ((baseMap φ).comp ι):=by
 subst ι
 ext a
 change algebraMap E H (ν (C (κ₀ a)))=lifted H (baseMap φ (lifted E (κ₀ a)))
 rw[hc,h,map_C];rfl
theorem Fresh.mix(h:Fresh k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(lifted H).comp (ρ.comp ι))
  (R S:Polynomial K)(A B:Polynomial F):
  eval (algebraMap E H (ν Polynomial.X))
   (R.map ((algebraMap E H).comp ι)*A.map (lifted H) +
    S.map ((algebraMap E H).comp ι)*B.map (lifted H)) =
   κ (R.map (ρ.comp ι)*A+S.map (ρ.comp ι)*B):=by
 rw[h,map_X,hi]
 conv_rhs=>rw[←fresh_eval]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]
theorem Reconstruction.fresh_value
  (g:Reconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))):=by
 rw[base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem Reconstruction.continued
  (g:Reconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  Continued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠baseMap θ.toRingHom a:=by
  intro hh
  apply g.moving a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
  (g.fresh_value h hc hi hQ hθ)⟩
end
end
end
section
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable(h:Fresh E F L H)
/- AtlasDewStretch71 -/
section
include h in
theorem scalar(a:E):lifted H (algebraMap E F a)=λ₀ (ν (C a)):=by
 rw[h,map_C]
 rfl
include h in
theorem span(s:Set F):
  stretch L H (Submodule.span E s)=Submodule.span L (lifted H '' s):=by
 apply le_antisymm
 · rw[stretch,Submodule.span_le]
   rintro _ ⟨x,hx,rfl⟩
   change x∈Submodule.span E s at hx
   change lifted H x∈Submodule.span L (lifted H '' s)
   induction hx using Submodule.span_induction with
   | mem y hy=>exact Submodule.subset_span ⟨y,hy,rfl⟩
   | zero=>rw[map_zero];exact zero_mem _
   | add _ _ _ _ hu hv=>rw[map_add];exact add_mem hu hv
   | smul r y _ hy=>
    rw[Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy
 · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))
include h in
theorem power(s:Set F)(n:ℕ):
  stretch L H ((Submodule.span E s)^n)=(Submodule.span L (lifted H '' s))^n:=by
 rw[Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]
theorem basis[FiniteDimensional E V]:
  ∃v:Fin (finrank E V)→F,LinearIndependent E v ∧
   Submodule.span E (Set.range v)=V:=by
 let b:=Module.finBasis E V
 refine⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
include h in
theorem rank[FiniteDimensional E V]:
  finrank L (stretch L H V)=finrank E V:=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 conv_lhs=>rw[←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]
include h in
theorem finite[FiniteDimensional E V]:FiniteDimensional L (stretch L H V):=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 rw[←he,h.span]
 exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)
end
/- AtlasDewFreshClear71 -/
section
include h in
theorem clear[Finite I][FiniteDimensional E V]{v:I→H}
  (hv:∀i,v i∈stretch L H V):
  ∃d:L,d≠0∧ ∃p:I→ Polynomial F,
   (∀i l,(p i).coeff l∈V)∧(∀i,κ (p i)=λ₀ d*v i):=by
 obtain⟨w,hw,he⟩:=basis (V:=V)
 have h' (i:I):=(Submodule.mem_span_range_iff_exists_fun L).mp
  (show v i∈Submodule.span L (Set.range (lifted H ∘ w)) by
   rw[Set.range_comp,←h.span,he];exact hv i)
 choose c hc using h'
 obtain⟨d,hd,p,hp⟩:=clear_scalar (E:=E) (Function.uncurry c)
 refine⟨ν d,hd,fun i=> ∑j,(p (i,j)).map (algebraMap E F)*C (w j),
  fun i l=> ?_,fun i=> ?_⟩
 · rw[finsetSum_coeff]
   refine V.sum_mem fun j _=> ?_
   rw[coeff_mul_C,coeff_map,←Algebra.smul_def]
   exact V.smul_mem _ (by rw[←he];exact Submodule.subset_span ⟨_,rfl⟩)
 · rw[map_sum,←hc i,mul_sum]
   refine sum_congr rfl fun j _=> ?_
   rw[map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
   rfl
include h in
theorem polynomial_mem{p:Polynomial F}(hp:∀i,p.coeff i∈V):
  κ p∈stretch L H V:=by
 have hX:κ Polynomial.X=λ₀ (ν Polynomial.X):=by rw[h,map_X]
 rw[p.as_sum_range,map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)
end
/- AtlasDewFiberBound71 -/
section
variable{A B:Polynomial F}{u:H}
theorem table_finite(E:Type)[Field E][Algebra E F]
  (A B:Polynomial F)(n:ℕ):FiniteDimensional E ↥((tableSpace E A B)^n:Submodule E F):=by
 rw[tableSpace,Submodule.span_pow]
 refine FiniteDimensional.span_of_finite E ?_
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (finite_entries A B)
include h in
theorem leading(h1:1∈tableSpace E A B)(hab:IsCoprime A B)(hb:B≠0)
  (hu:κ B*u=κ A):
  ∃l:ℕ, ∀n≥l, ∀m:ℕ, ∀v:ℕ→H,
   (∀i≤ m,v i∈stretch L H ((tableSpace E A B)^(n+1))) →
   (∑i∈range (m+1),v i*u^i)=0 →
   ∃z∈stretch L H ((tableSpace E A B)^n),v m=κ B*z:=by
 obtain⟨l,hl⟩:=fiber_divide h1
 refine⟨l,fun n hn m v hv he=> ?_⟩
 letI:=table_finite E A B (n+1)
 obtain⟨d,hd,p,hp,hp'⟩:=h.clear (v:=fun i:Fin (m+1)=>v i)
  (fun i=>hv i (Nat.lt_succ_iff.mp i.isLt))
 let P:=ofFn (m+1) p
 have hm:P.natDegree< m+1:=ofFn_natDegree_lt (by omega) _
 have hv':P.eval₂ κ u=0:=by
  rw[eval₂_eq_sum_range' _ hm]
  have hs:=congrArg (fun x=>λ₀ d*x) he
  simp only[mul_sum,mul_zero] at hs
  refine Eq.trans (sum_congr rfl fun i hi=> ?_) hs
  rw[show P.coeff i=p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
   hp',mul_assoc]
 have hc (i j:ℕ):(P.coeff i).coeff j∈(tableSpace E A B)^(n+1):=by
  by_cases hi:i< m+1
  · rw[show P.coeff i=p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
    exact hp _ _
  rw[coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
  exact zero_mem _
 obtain⟨Q,hQ⟩:=line_factor hab hb hu hv'
 rw[hQ] at hc hm
 obtain⟨R,hR,hr⟩:=line_lead hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
 rw[←hQ,show P.coeff m=p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
 have hs:κ (p ⟨m,Nat.lt_succ_self m⟩)=λ₀ d*v m:=hp' _
 rw[hr,map_mul] at hs
 refine⟨d⁻¹•κ R,Submodule.smul_mem _ _ (h.polynomial_mem hR),?_⟩
 rw[Algebra.smul_def,map_inv₀,mul_left_comm,hs,
  inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]
end
end Fresh
end
end Dew71
end
end
/- AtlasDewRun71 -/
section
set_option maxRecDepth 1500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
def boost(x:F)(V:Submodule E F):Submodule E F:=
 V.map (LinearMap.mul E F x)
theorem boost_iff:y∈boost x V↔ ∃z∈V,x*z=y:=Iff.rfl
theorem boost_mem(x:F)(hy:y∈V):x*y∈boost x V:=boost_iff.mpr ⟨y,hy,rfl⟩
instance boost_finite [FiniteDimensional E V]:FiniteDimensional E (boost x V):=by
 unfold boost
 infer_instance
theorem boost_rank(hx:x≠0)(V:Submodule E F):
  finrank E (boost x V)=finrank E V:=by
 exact(Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem boost_le[FiniteDimensional E V](x:F):
  finrank E (boost x V)≤finrank E V:=by
 by_cases hx:x=0
 · have hb:boost x V= ⊥ := by simp[boost,hx]
   rw[hb,finrank_bot]
   exact Nat.zero_le _
 exact le_of_eq (boost_rank hx V)
def runSpace(u:F)(V:Submodule E F):ℕ→ Submodule E F
 | 0=> ⊥
 | n+1=>runSpace u V n⊔boost (u^n) V
instance runSpace_finite [FiniteDimensional E V]:FiniteDimensional E (runSpace u V n):=by
 induction n with
 | zero=>rw[runSpace];infer_instance
 | succ n ih=>rw[runSpace];infer_instance
theorem runSpace_mono(u:F)(V:Submodule E F):Monotone (runSpace u V):=
 monotone_nat_of_le_succ fun i=>by rw[runSpace];exact le_sup_left
theorem runSpace_term(hy:y∈V)(hi:i<n):u^i*y∈runSpace u V n:=
 runSpace_mono u V hi (show u^i*y∈runSpace u V (i+1) by
  rw[runSpace];exact Submodule.mem_sup_right (boost_mem _ hy))
theorem runSpace_base(u:F)(hy:y∈V)(hn:0<n):y∈runSpace u V n:=by
 simpa using runSpace_term (u:=u) hy hn
theorem runSpace_sum(hx:x∈runSpace u V n):
  ∃v:ℕ→F,(∀i,v i∈V)∧ ∑i∈range n,v i*u^i=x:=by
 induction n generalizing x with
 | zero=>
  rw[runSpace,Submodule.mem_bot] at hx
  exact⟨fun _=>0,fun _=>zero_mem _,by simp[hx]⟩
 | succ n ih=>
  rw[runSpace] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  obtain⟨c,hc,rfl⟩:=boost_iff.mp hb
  obtain⟨v,hv,he⟩:=ih ha
  refine⟨fun i=>if i=n then c else v i,fun i=>by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
  dsimp only
  rw[sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
  congr 1
  exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne]
end Dew71
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
section
open Polynomial Finset Module
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
/- AtlasDewRamp71 -/
section
variable{b:F}
def Leading(u b:F)(V W:Submodule E F):=
 ∀m:ℕ, ∀v:ℕ→F,(∀i≤ m,v i∈V) →
  (∑i∈range (m+1),v i*u^i)=0→ ∃z∈W,v m=b*z
theorem Leading.inter(h:Leading u b V W)(n:ℕ):
  runSpace u V n⊓boost (u^n) V≤boost (u^n*b) W:=by
 intro x hx
 obtain⟨v,hv,he⟩:=runSpace_sum hx.1
 obtain⟨y,hy,rfl⟩:=boost_iff.mp hx.2
 have hzero:(∑i∈range (n+1),(if i=n then y else -v i)*u^i)=0:=by
  rw[sum_range_succ,ite_eq_left rfl,mul_comm y]
  have hh:(∑i∈range n,(if i=n then y else -v i)*u^i) =
    -∑i∈range n,v i*u^i:=by
   rw[←sum_neg_distrib]
   exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne,neg_mul]
  rw[hh,he,neg_add_cancel]
 obtain⟨z,hz,hz'⟩:=h n (fun i=>if i=n then y else -v i) (fun i _=>by split_ifs;exact hy;exact neg_mem (hv _)) hzero
 rw[ite_eq_left rfl] at hz'
 exact boost_iff.mpr ⟨z,hz,by rw[hz',mul_assoc]⟩
theorem Leading.rank[FiniteDimensional E V][FiniteDimensional E W]
  (h:Leading u b V W)(hu:u≠0)(n:ℕ):
  n*finrank E V≤finrank E (runSpace u V n)+n*finrank E W:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have hr:=Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V n) (boost (u^n) V)
  have hi:=(Submodule.finrank_mono (h.inter n)).trans (boost_le _)
  rw[boost_rank (pow_ne_zero _ hu)] at hr
  rw[runSpace,Nat.succ_mul,Nat.succ_mul]
  omega
end
/- AtlasDewRunUpper71 -/
section
theorem runSpace_le(h:∀i<n, ∀x∈V,u^i*x∈W):
  runSpace u V n≤W:=by
 induction n with
 | zero=>rw[runSpace];exact bot_le
 | succ n ih=>
  rw[runSpace]
  refine sup_le (ih (fun i hi=>h i (by omega))) ?_
  intro a ha
  obtain⟨x,hx,rfl⟩:=boost_iff.mp ha
  exact h n (by omega) x hx
theorem runSpace_add(u:F)(V:Submodule E F)(m n:ℕ):
  runSpace u V (m+n)≤runSpace u V m⊔boost (u^m) (runSpace u V n):=by
 apply runSpace_le
 intro i hi z hz
 by_cases h:i< m
 · exact Submodule.mem_sup_left (runSpace_term hz h)
 rw[←Nat.add_sub_of_le (not_lt.mp h),pow_add,mul_assoc]
 exact Submodule.mem_sup_right (boost_mem _ (runSpace_term hz (by omega)))
theorem runSpace_bound(u:F)(V:Submodule E F)
  [FiniteDimensional E V](m n:ℕ):
  finrank E (runSpace u V (m+n))≤finrank E (runSpace u V m)+finrank E (runSpace u V n):=by
 have h:=Submodule.finrank_mono (runSpace_add u V m n)
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V m)
  (boost (u^m) (runSpace u V n))
 have hi:=boost_le (V:=runSpace u V n) (u^m)
 omega
theorem runSpace_mult(u:F)(V:Submodule E F)[FiniteDimensional E V](m n:ℕ):
  finrank E (runSpace u V (m*n))≤ m*finrank E (runSpace u V n):=by
 induction m with
 | zero=>rw[zero_mul,runSpace,finrank_bot,zero_mul]
 | succ m ih=>
  rw[Nat.succ_mul,Nat.succ_mul]
  exact(runSpace_bound u V _ _).trans (Nat.add_le_add_right ih _)
theorem runSpace_next(hx:x∈runSpace u V n):u*x∈runSpace u V (n+1):=by
 obtain⟨v,hv,rfl⟩:=runSpace_sum hx
 rw[mul_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 rw[mul_comm (v i),←mul_assoc,←pow_succ']
 exact runSpace_term (hv _) (Nat.succ_lt_succ (mem_range.mp hi))
def Aff(E:Type)[Field E][Algebra E F](u a:F):=
 ∃c d:E,a=algebraMap E F c+algebraMap E F d*u
theorem Aff.step{a:F}(h:Aff E u a)(hx:x∈runSpace u V n):
  a*x∈runSpace u V (n+1):=by
 obtain⟨c,d,rfl⟩:=h
 rw[add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
 exact add_mem (Submodule.smul_mem _ _ (runSpace_mono u V (Nat.le_succ _) hx))
  (Submodule.smul_mem _ _ (runSpace_next hx))
theorem Aff.pow_step{a:F}(h:Aff E u a)(hx:x∈runSpace u V n)(m:ℕ):
  a^m*x∈runSpace u V (n+m):=by
 induction m with
 | zero=>simpa using hx
 | succ m ih=>
  rw[pow_succ',mul_assoc]
  exact h.step ih
end
/- AtlasDewRunCompare71 -/
section
variable{a b z:F}{D:Submodule E F}
theorem runSpace_boost(h:Aff E y a)(h':Aff E y b)(hu:b*u=a)
  (hv:∀w∈V,z*w∈runSpace y W m)(n:ℕ):
  boost (b^n*z) (runSpace u V n)≤runSpace y W (m+n):=by
 let P:=(runSpace y W (m+n)).comap (LinearMap.mul E F (b^n*z))
 suffices hle:runSpace u V n≤P from Submodule.map_le_iff_le_comap.mpr hle
 apply runSpace_le
 intro i hi w hw
 change b^n*z*(u^i*w)∈runSpace y W (m+n)
 have h1:=h'.pow_step (h.pow_step (hv w hw) i) (n-i)
 rw[show m+i+(n-i)=m+n by omega,←hu,mul_pow] at h1
 rw[show b^n*z*(u^i*w)=b^(n-i)*(b^i*u^i*(z*w)) by
  rw[←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
  ring]
 exact h1
theorem natural_scale{d a b c:ℕ}(h:(c+1)*a≤c+(c+1)*b+(c+1)*d):
  a≤b+d:=by
 by_contra! ha
 have hi:=Nat.mul_le_mul_left (c+1) ha
 rw[Nat.mul_succ,mul_add] at hi
 omega
theorem Leading.compare[FiniteDimensional E V][FiniteDimensional E W]
  [FiniteDimensional E D]{g:F}(hp:Leading u g V D)(hu:u≠0)
  (h:Aff E y a)(h':Aff E y b)(hbu:b*u=a)(hb:b≠0)
  (hz:z≠0)(hv:∀w∈V,z*w∈runSpace y W m)(q:ℕ):
  q*finrank E V≤finrank E (runSpace y W q)+q*finrank E D:=by
 let c:=finrank E (runSpace y W m)
 let n:=(c+1)*q
 have hl:=hp.rank hu n
 have hi:=Submodule.finrank_mono (runSpace_boost h h' hbu hv n)
 rw[boost_rank (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
 have hh:=(runSpace_bound y W m n).trans (Nat.add_le_add_left (runSpace_mult y W (c+1) q) c)
 apply natural_scale (c:=c)
 rw[←mul_assoc,←mul_assoc (c+1) q]
 exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)
end
end
/- AtlasDewFree71 -/
section
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable(h:Fresh E F L H)
variable{A B:Polynomial F}{u a b y:H}
include h in
theorem compare(h1:1∈tableSpace E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L y a)(h₂:Aff L y b)(he:b*u=a)(hb':b≠0):
  ∃l:ℕ, ∀n≥l, ∀W:Submodule L H,[FiniteDimensional L W] →
   ∀(m q:ℕ) (z:H),z≠0 →
   (∀w∈(Submodule.span L (lifted H '' entries A B))^(n+1),z*w∈runSpace y W m) →
   q*finrank E ↥((tableSpace E A B)^(n+1):Submodule E F)≤finrank L (runSpace y W q) +
   q*finrank E ↥((tableSpace E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.leading h1 hab hb hu
 refine⟨l,?_⟩
 intro n hn W _ m q z hz hv
 have hu':u≠0:=by
  intro h'
  rw[h',mul_zero] at hu
  exact(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
 letI:=table_finite E A B n
 letI:=table_finite E A B (n+1)
 letI:=h.finite (V:=((tableSpace E A B)^n:Submodule E F))
 letI:=h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
 have hp:Leading u (κ B) (stretch L H ((tableSpace E A B)^(n+1)))
   (stretch L H ((tableSpace E A B)^n)):=hl n hn
 rw[←h.power] at hv
 have hh:=hp.compare hu' h₁ h₂ he hb' hz hv q
 rw[h.rank,h.rank] at hh
 exact hh
end Fresh
end
end
section
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}
/- AtlasDewImageSpace71 -/
section
theorem total_of_cap{b:ℕ}{σ:Type}{H:MvPolynomial σ E}
  (h:WeightCap (fun _=>1) b H):H.totalDegree≤b:=by
 apply Finset.sup_le
 intro a ha
 change Finsupp.degree a≤_
 rw[Finsupp.degree_eq_weight_one]
 exact h a ha
def imageSpace(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ)(m:ℕ):Submodule E F where
 carrier:={x | Fits φ.toRingHom w m x}
 zero_mem':=Fits.zero
 add_mem':=by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact⟨_,hp.add hq,map_add _ _ _⟩
 smul_mem':=by
  rintro c _ ⟨p,hp,rfl⟩
  exact⟨MvPolynomial.C c*p,hp.scal c,by
   rw[map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩
theorem imageSpace_iff:x∈imageSpace φ w n↔Fits φ.toRingHom w n x:=Iff.rfl
theorem imageSpace_mul(hx:x∈imageSpace φ w m)(hy:y∈imageSpace φ w n):
  x*y∈imageSpace φ w (m+n):=by
 obtain⟨p,hp,rfl⟩:=hx
 obtain⟨q,hq,rfl⟩:=hy
 exact⟨_,hp.mul hq,map_mul _ _ _⟩
theorem imageSpace_mono(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ):
  Monotone (imageSpace φ w):=by
 rintro m n h _ ⟨p,hp,rfl⟩
 exact⟨p,hp.mono h,rfl⟩
def ordinaryMap(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F:=
 (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h=>h)).toLinearMap.domRestrict _
theorem ordinary_range(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  imageSpace φ (fun _=>1) m=LinearMap.range (ordinaryMap φ m):=by
 ext x
 constructor
 · rintro ⟨p,hp,rfl⟩
   exact⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (total_of_cap hp)⟩,rfl⟩
 · rintro ⟨⟨v,hv⟩,rfl⟩
   obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hv
   exact⟨p,WeightCap.of_total hp,rfl⟩
instance ordinary_finite [Finite σ]:
  FiniteDimensional E (imageSpace φ (fun _=>1) m):=by
 rw[ordinary_range]
 infer_instance
theorem ordinary_rank[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  finrank E (imageSpace φ (fun _=>1) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) m:=by
 rw[ordinary_range]
 exact LinearMap.finrank_range_le _
end
/- AtlasDewMultiply71 -/
section
theorem product_tuple{s:Set F}(hx:x∈s^k):
  ∃y:Fin k→F,(∀i,y i∈s)∧ ∏i,y i=x:=by
 induction k generalizing x with
 | zero=>
  rw[pow_zero] at hx
  exact⟨fun _=>1,fun i=>Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
 | succ k ih=>
  rw[pow_succ'] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=hx
  obtain⟨v,hv,rfl⟩:=ih hb
  refine⟨Fin.cons a v,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero=>simpa using ha
    | succ i=>simpa using hv i
  · rw[Fin.prod_univ_succ]
    simp
theorem block_span{s:Set F}{z:F}
  (h:∀y:Fin k→F,(∀i,y i∈s)→z * ∏i,y i∈imageSpace φ w q):
  ∀x∈(Submodule.span E s)^k,z*x∈imageSpace φ w q:=by
 rw[Submodule.span_pow]
 intro x hx
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain⟨v,hv,rfl⟩:=product_tuple hx
  exact h _ hv
 | zero=>rw[mul_zero];exact zero_mem _
 | add _ _ _ _ ha hb=>rw[mul_add];exact add_mem ha hb
 | smul c _ _ ha=>
  rw[mul_smul_comm]
  exact Submodule.smul_mem _ _ ha
theorem block_iterate{V:Submodule E F}{z:F}
  (h:∀x∈V,z*x∈imageSpace φ w q)(n:ℕ):
  ∀x∈V^n,z^n*x∈imageSpace φ w (n*q):=by
 induction n with
 | zero=>
  intro x hx
  rw[pow_zero,one_mul,zero_mul]
  rw[pow_zero] at hx
  obtain⟨c,rfl⟩:=Submodule.mem_one.mp hx
  exact⟨_,WeightCap.const c,φ.commutes c⟩
 | succ n ih=>
  intro x hx
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on
   (C:=fun x=>z^(n+1)*x∈imageSpace φ w ((n+1)*q)) hx ?_ ?_
  · intro a ha b hb
    rw[Nat.succ_mul,pow_succ,mul_mul_mul_comm]
    exact imageSpace_mul (ih _ ha) (h _ hb)
  · intro a b ha hb;rw[mul_add];exact add_mem ha hb
theorem block_pad{V:Submodule E F}{z:F}(h1:1∈V)(hk:0<k)
  (h:∀x∈V^k,z*x∈imageSpace φ w (k*q))(hz:z≠0)(n:ℕ):
  ∃v:F,v≠0∧ ∀x∈V^n,v*x∈imageSpace φ w ((n+k)*q):=by
 let j:=n/k+1
 have hlo:n≤k*j:=by
  have h':=Nat.mod_add_div n k
  have hm:=Nat.mod_lt n hk
  rw[show j=n/k+1 from rfl,Nat.mul_succ]
  omega
 have hhi:j*k≤n+k:=by
  unfold j
  rw[Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
 refine⟨z^j,pow_ne_zero _ hz,fun x hx=> ?_⟩
 have hb:=block_iterate h j
 rw[←pow_mul,←mul_assoc] at hb
 exact imageSpace_mono _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (power_mono h1 hlo hx))
end
/- AtlasDewJetRun71 -/
section
theorem reduced_degree[Fintype σ](hw:∀j,j≠i→1≤w j)(a:σ →₀ ℕ):
  (a.erase i).degree≤Finsupp.weight w a:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 refine sum_le_sum fun j _=> ?_
 by_cases h:j=i
 · simp[h]
 rw[Finsupp.erase_ne h]
 exact Nat.mul_le_mul_left _ (hw _ h)
theorem run_monomial[Fintype σ](hw:∀j,j≠i→1≤w j)
  (a:σ →₀ ℕ)(c:E)(ha:Finsupp.weight w a≤q)(hi:a i< m):
  φ (monomial a c)∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
 have h:φ (monomial (a.erase i) c)∈imageSpace φ (fun _=>1) q:=by
  exact⟨_,WeightCap.of_total ((totalDegree_monomial_le _ _).trans
   ((reduced_degree hw a).trans ha)),rfl⟩
 have hs:=runSpace_term (u:=φ (MvPolynomial.X i)) h hi
 rwa[←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
  Finsupp.single_add_erase] at hs
theorem run_weighted[Fintype σ](hw:∀j,j≠i→1≤w j)
  (hx:x∈imageSpace φ w q):
  ∃m,x∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
 obtain⟨p,hp,rfl⟩:=hx
 refine⟨(p.support.sup (fun a=>a i))+1,?_⟩
 change φ p∈_
 conv_rhs=>rw[as_sum p,map_sum]
 refine Submodule.sum_mem _ fun a ha=>run_monomial hw a _ (hp a ha) ?_
 exact Nat.lt_succ_of_le (le_sup (f:=fun a=>a i) ha)
theorem runSpace_common{V W:Submodule E F} [FiniteDimensional E V]{u:F}
  (h:∀y∈V, ∃m,y∈runSpace u W m):
  ∃m,V≤runSpace u W m:=by
 obtain⟨v,hv,he⟩:=Fresh.basis (V:=V)
 choose m hm using fun j=>h (v j) (by rw[←he];exact Submodule.subset_span ⟨j,rfl⟩)
 refine⟨univ.sup m,?_⟩
 conv_lhs=>rw[←he]
 rw[Submodule.span_le]
 rintro _ ⟨j,rfl⟩
 exact runSpace_mono _ _ (le_sup (f:=m) (mem_univ j)) (hm j)
theorem run_weighted_uniform[Fintype σ](hw:∀j,j≠i→1≤w j)
  {V:Submodule E F} [FiniteDimensional E V]
  (h:∀y∈V,x*y∈imageSpace φ w q):
  ∃m, ∀y∈V,x*y∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
 have hc (z:F) (hz:z∈boost x V):
   ∃m,z∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
  obtain⟨y,hy,rfl⟩:=boost_iff.mp hz
  exact run_weighted hw (h _ hy)
 obtain⟨m,hm⟩:=runSpace_common hc
 exact⟨m,fun _ hy=>hm (boost_mem _ hy)⟩
theorem ordinary_run[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(i:σ)(q m:ℕ):
  finrank E (runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q):=by
 refine(Submodule.finrank_mono ?_).trans (ordinary_rank φ _)
 refine runSpace_le fun j hj x hx=> ?_
 have hx':φ (MvPolynomial.X i)^j∈imageSpace φ (fun _=>1) j:=by
  rw[←map_pow]
  exact⟨_,((WeightCap.var _).pow j).mono (by simp),rfl⟩
 exact imageSpace_mono _ _ (Nat.add_le_add_right hj.le _) (imageSpace_mul hx' hx)
end
end
/- AtlasDewFreeRank71 -/
section
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable(h:Fresh E F L H)
variable{A B:Polynomial F}{u a b:H}
 {σ:Type} [Fintype σ]{i:σ}{w:σ→ℕ}
 {φ:MvPolynomial σ L →ₐ[L] H}{k D:ℕ}
include h in
theorem upper(h1:1∈tableSpace E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L (φ (MvPolynomial.X i)) a)(h₂:Aff L (φ (MvPolynomial.X i)) b)
  (he:b*u=a)(hb':b≠0)
  (hw:∀j,j≠i→1≤w j)(hk:0<k)
  (hblock:∃z:H,z≠0∧ ∀(y:Fin k→Bool)(l:Fin k→ℕ),
   Fits φ.toRingHom w (k*D)
    (z * ∏i,(if y i then A.map (lifted H) else B.map (lifted H)).coeff (l i))):
  ∃l:ℕ, ∀n≥l,
   let q:=(n+1+k)*D
   q*finrank E ↥((tableSpace E A B)^(n+1):Submodule E F) ≤
   MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
   q*finrank E ↥((tableSpace E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.compare h1 hab ha hb hu h₁ h₂ he hb'
 let V:=Submodule.span L (lifted H '' entries A B)
 have heV:V=stretch L H (tableSpace E A B):=(h.span _).symm
 have h1':1∈V:=by
  rw[heV]
  exact Submodule.subset_span ⟨1,h1,map_one _⟩
 obtain⟨z,hz,hz'⟩:=hblock
 have hh:∀x∈V^k,z*x∈imageSpace φ w (k*D):=by
  apply block_span
  intro y hy
  have hi (i:Fin k):∃t:Bool, ∃j:ℕ,
    y i=(if t then A.map (lifted H) else B.map (lifted H)).coeff j:=by
   obtain⟨x,hx,he⟩:=hy i
   rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
   · exact⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
   · exact⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
  choose t j hej using hi
  simp_rw [hej]
  exact hz' t j
 refine⟨l,fun n hn=> ?_⟩
 let q:=(n+1+k)*D
 have hfin:=table_finite E A B (n+1)
 have hfin':FiniteDimensional L ↥(V^(n+1):Submodule L H):=by
  unfold V
  rw[←h.power]
  exact h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
 obtain⟨r,hr,hr'⟩:=block_pad h1' hk hh hz (n+1)
 obtain⟨m,hm⟩:=run_weighted_uniform hw hr'
 exact(hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (ordinary_run _ _ _ _) _)
end Fresh
end
end Dew71
end
end
/- AtlasDewIncrement71 -/
section
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}
variable{k D:ℕ}{b e:ℚ}
theorem cap_shift_monomial(d k:ℕ)(b:ℚ):
  ∃P:ℚ[X],P.natDegree≤d∧P.coeff d≤b ∧
   ∀n:ℕ,P.eval (n:ℚ)=b*((n:ℚ)+(k:ℚ))^d:=by
 let P:=taylor (k:ℚ) (monomial d b)
 refine⟨P,?_,?_,fun n=> ?_⟩
 · unfold P
   rw[natDegree_taylor,natDegree_monomial]
   split<;>omega
 · by_cases hb:b=0
   · simp[P,hb]
   have he:=coeff_taylor_natDegree (k:ℚ) (monomial d b)
   rw[natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
   exact he.le
 · unfold P
   rw[taylor_eval,eval_monomial]
theorem cap_from_increment(hD:0<D)
  (h:∃l:ℕ,∀n≥l,let m:=(n+1+k)*D
    m*V (n+1)≤F (m+m)+m*V n)
  (hf:Cap F (d+1) c)(he:c<e)
  (hb:e*2^(d+1)*(D:ℚ)^d≤((d+1:ℕ):ℚ)*b):
  Cap V (d+1) b:=by
 let U:=fun n=>V n-V (n-1)
 refine Dew71.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
  (fun n=>by unfold U;rw[Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
 obtain⟨P,hP,hP',hp⟩:=cap_shift_monomial d k (e*2^(d+1)*(D:ℚ)^d)
 refine⟨P,hP,hP',?_⟩
 obtain⟨l,hl⟩:=h
 obtain⟨a,ha⟩:=eventually_atTop.mp (hf.strict he)
 filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
 let m:=(n+k)*D
 have hm:n≤ m:=(show n≤n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
 have hm':0< m:=by omega
 have hc:m*U n≤F (m+m):=by
  have hh:=hl (n-1) (by omega)
  rw[Nat.sub_add_cancel (by omega:1≤n)] at hh
  change m*V n≤F (m+m)+m*V (n-1) at hh
  rw[show U n=V n-V (n-1) from rfl,Nat.mul_sub]
  omega
 rw[hp]
 apply le_of_mul_le_mul_left _ (show(0:ℚ)< m from by positivity)
 apply le_trans (show(m:ℚ)*U n≤F (m+m) from by exact_mod_cast hc)
 refine(ha _ (by omega:a≤ m+m)).le.trans (le_of_eq ?_)
 unfold m
 push_cast
 rw[show(n+k:ℚ)*D+(n+k)*D=2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
 ring
end Dew71
end
end
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
/- AtlasDewRatio71 -/
section
local notation "β₀" => algebraMap E H
theorem Fresh.lift_entry(h:Fresh k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(lifted H).comp (ρ.comp ι))
  (R:Polynomial K):
  κ (R.map (ρ.comp ι))=β₀ (eval 0 (translate ι (ν Polynomial.X) R)):=by
 have he:=shifted_value β₀ ι (ν Polynomial.X) R
 rw[h,map_X,hi,←Polynomial.map_map,fresh_eval] at he
 rw[←he]
 simpa only[map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0
theorem aff_ratio(p q r t:E)(a b z:H)
  (hm:∀c,z≠β₀ c)(hp:p*q-r*t≠0)(hb:b≠0)
  (he:β₀ p*a+β₀ t*b=z*(β₀ r*a+β₀ q*b)):
  ∃x y:H,Aff E z x∧Aff E z y∧y*(a/b)=x∧y≠0:=by
 refine⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
 · rw[map_neg];ring
 · rw[map_neg];ring
 · rw[←mul_div_assoc,div_eq_iff hb]
   linear_combination he
 · intro hy
   by_cases hr:r=0
   · rw[hr,map_zero,mul_zero,sub_zero] at hy
     have h:=(map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
     exact hp (by rw[h,hr,zero_mul,zero_mul,sub_zero])
   apply hm (p/r)
   rw[map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
   exact(sub_eq_zero.mp hy).symm
theorem Reconstruction.ratio(g:Reconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:Continued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.moving
 rw[base_is] at hm
 unfold num den Duo.mixP Duo.mixQ at hh
 simp only[map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
 exact aff_ratio _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
/- AtlasDewCoeffRank71 -/
section
def coeffRank(k:Type)[Field k][Algebra k F](A B:Polynomial F)(n:ℕ):=
 Module.finrank k ↥((tableSpace k A B)^n:Submodule k F)
variable{e a:ℚ}
theorem Reconstruction.rank[Infinite E](g:Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:Continued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((65000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈tableSpace k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact cap_from_increment (k:=l) (D:=65000*s) (by positivity) hi' hh he ha
end
end
/- AtlasDewFreshPrime71 -/
section
open MvPolynomial
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
theorem prime_antichain(hg:G.IsPrime)(hp:G≤D)(hd:0<dim D)
  (h:dim G≤dim D):G=D:=by
 refine le_antisymm hp ?_
 intro a ha
 by_contra hn
 have h':G⊔Ideal.span {a}≤D:=
  sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
 have hd':dim D≤dim G-1:=
  (natDegree_affineHilbertPolynomial_le_of_le h').trans (cut_drop hg hn)
 omega
theorem prime_first(hg:G.IsPrime)(hr:R≠0)(hR:R∈G):dim G≤2:=by
 have he:dim (⊥ : Ideal (MvPolynomial Coord E))=3:=by
  rw[dim,natDegree_affineHilbertPolynomial_bot];simp
 have hp:(⊥ : Ideal (MvPolynomial Coord E)).IsPrime:=Ideal.isPrime_bot
 have hh:(⊥ : Ideal (MvPolynomial Coord E))⊔Ideal.span {R}≤G:=
  sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
 have hd:dim G≤dim (⊥ : Ideal (MvPolynomial Coord E))-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hr)
 omega
theorem prime_second(hr:Prime R)(hR:R∈G)
  (hs:S∉Ideal.span {R})(hS:S∈G):dim G≤1:=by
 have hp:=Ideal.isPrime_span_singleton_of_prime hr
 have hh:Ideal.span {R}⊔Ideal.span {S}≤G:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
   ((Ideal.span_singleton_le_iff_mem _).mpr hS)
 have hd:dim G≤dim (Ideal.span {R})-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hs)
 have he:=prime_first hp hr.ne_zero (Ideal.mem_span_singleton_self R)
 omega
end
end Dew71
end
end
end
end
end
section
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor
namespace Settlement.Frame
variable{d:Frame}{cost:ℕ}
theorem start_pos:0<Settlement.last:=by norm_num[Settlement.last]
theorem mid_pos:Settlement.last<Settlement.mid:=by norm_num[Settlement.last,Settlement.mid]
theorem scale_pos:0<Settlement.scale:=by norm_num[Settlement.scale]
theorem house_pos:0<Settlement.H:=by norm_num[Settlement.H,Settlement.A,Settlement.B,Settlement.V]
theorem ordered(s:d.safe cost):
  Settlement.last<d.cut∧d.cut<d.gate∧d.stop<d.gate∧0<d.stop∧0<d.gate:=by
 obtain⟨_,_,hm,hs,_⟩:=s
 unfold cut at *
 exact⟨mid_pos.trans (hm.trans hs),by linarith,by linarith,start_pos.trans (mid_pos.trans hm),
  by linarith only[hm,hs,start_pos,mid_pos]⟩
theorem points_allow(s:d.safe cost):
  H*d.slope^3/(Settlement.last*Settlement.start*Settlement.mid*d.gate)≤d.j*scale:=by
 obtain⟨h₁,h₂,_,_,_⟩:=ordered s
 have hc:=start_pos.trans h₁
 have he:=s.1
 have hh:=house_pos
 have ht:0<Settlement.last*Settlement.start*Settlement.mid:=
  by norm_num[Settlement.last,Settlement.start,Settlement.mid]
 have hm:=mul_le_mul_of_nonneg_right (le_max_left d.points (2*d.curves)) scale_pos.le
 rw[points,div_mul_cancel₀ _ scale_pos.ne'] at hm
 exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
  (mul_le_mul_of_nonneg_left h₂.le ht.le)) hm
theorem curves_allow(s:d.safe cost):
  2*(H*d.slope^2*710000000/(d.gate-Settlement.last))≤d.j*scale:=by
 obtain⟨h₁,h₂,_,_,_⟩:=ordered s
 have hh:=house_pos
 have hm:=mul_le_mul_of_nonneg_right (le_max_right d.points (2*d.curves)) scale_pos.le
 rw[curves,mul_assoc,div_mul_cancel₀ _ scale_pos.ne'] at hm
 exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
  (sub_pos.mpr h₁) (by linarith only[h₂])) (by norm_num)) hm
theorem reserve_allow(s:d.safe cost):
  0≤d.reserve ∧
  371882391*(H*d.slope)≤d.reserve*scale*(d.gate-d.stop) ∧
  6700000*(H*d.slope^2)≤d.reserve*scale*(d.gate-d.stop):=by
 have hg:=sub_pos.mpr (ordered s).2.2.1
 have he:=s.1
 have hs:=scale_pos
 have hh:=house_pos
 have hu:d.coeff*H*d.slope/scale/(d.gate-d.stop)≤d.reserve:=le_max_left _ _
 have hc:371882391≤d.coeff:=le_max_left _ _
 have hc':6700000*d.slope≤d.coeff:=le_max_right _ _
 have hv:0<d.coeff:=by linarith only[hc]
 refine⟨le_trans (by positivity) hu,?_⟩
 have hw:=(div_le_iff₀ hs).mp ((div_le_iff₀ hg).mp hu)
 constructor
 · linarith only[hw,mul_le_mul_of_nonneg_right hc (mul_pos hh he).le]
 linarith only[hw,mul_le_mul_of_nonneg_right hc' (mul_pos hh he).le]
theorem blend_first(s:d.safe cost):
  d.j*scale*(1673/10000)≤d.j*d.blend 0*scale*(d.mass-d.gate+1673/10000*d.gate):=by
 have hm:=sub_pos.mpr s.2.2.2.2.1
 have hg:=(ordered s).2.2.2.2
 have hb:0<d.mass-d.gate+1673/10000*d.gate:=by positivity
 unfold blend frac
 rw[sub_zero]
 exact le_of_eq (by field_simp)
theorem blend_second(s:d.safe cost):
  d.reserve*(1673/10000)≤d.reserve*d.blend d.stop*
   (d.mass-d.gate+1673/10000*(d.gate-d.stop)):=by
 have hm:=sub_pos.mpr s.2.2.2.2.1
 have hg:=sub_pos.mpr (ordered s).2.2.1
 have hb:0<d.mass-d.gate+1673/10000*(d.gate-d.stop):=by positivity
 unfold blend frac
 exact le_of_eq (by rw[mul_assoc,div_mul_cancel₀ _ hb.ne'])
theorem mass_upper{M E:ℕ}{i j:Bin}(s:(mkFrame M E i j).safe cost):
  (mkFrame M E i j).mass<value M:=by
 have h:=(ordered s).2.2.2.2.trans s.2.2.2.2.1
 cases M with
 | zero=>norm_num[mkFrame,value,rat] at h
 | succ m=>norm_num[mkFrame,value,rat];linarith
end Settlement.Frame
end Iris71.Certificate.Corridor
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShort71 -/
noncomputable section
namespace Dew71
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 3
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
section
def ShortEq(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  Sheet Fin.val N g S∧g+N*106531<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S
def ChartBound(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,ShortEq k S→ S∈G)→R∈G→dim G≤ m+1
theorem chart_three(h:R∈D)(hR:ShortEq k R)(hr:R≠0):
  ChartBound k D S 1:=fun _ hg _ h' _=>prime_first hg hr (h' _ h hR)
theorem chart_two{T:MvPolynomial Coord E}(h:R∈D)
  (hR:ShortEq k R)(hr:Prime R)(hs:S∉Ideal.span {R})(hS:S∈D)
  (h':ShortEq k S∨S=T):
  ChartBound k D T 0:=by
 intro G _ _ hh ht
 refine prime_second hr (hh _ h hR) hs ?_
 rcases h' with h'|rfl
 · exact hh _ hS h'
 · exact ht
variable[Algebra k F][Algebra E H]
theorem OldPoint.extend(h:OldPoint k φ δ₀ P Q)(hf:Fresh k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:ShortEq k R):
  R∈RingHom.ker (newPoint E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end
/- AtlasDewScalarRank71 -/
section
variable[Algebra k F][Infinite E]
theorem Reconstruction.scalar_rank
  (g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hgap:r.x≤2*f.gap)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((65000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hgap
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
end
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E][Finite σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
/- AtlasDewLength71 -/
section
def slot(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I⊔thick x (n+1))).toLinearMap
def jetLength(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 Module.finrank E (slot I J x n)
theorem slot_mem(g:MvPolynomial σ E)(hg:g∈J):
  Ideal.Quotient.mk (I⊔thick x (n+1)) g∈slot I J x n:=
 Submodule.mem_map.mpr ⟨g,hg,rfl⟩
theorem split_jet(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  localSize I x n=localSize (I⊔J) x n+jetLength I J x n:=by
 let h:I⊔thick x (n+1)≤I⊔J⊔thick x (n+1):=
  sup_le_sup_right le_sup_left _
 let f:=(Ideal.Quotient.factorₐ E h).toLinearMap
 have he:LinearMap.ker f=slot I J x n:=by
  ext y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mk (I⊔J⊔thick x (n+1)) p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
  constructor
  · intro hp
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
    exact slot_mem _ hb
  · intro hp
    obtain⟨a,ha,he⟩:=Submodule.mem_map.mp hp
    change Ideal.Quotient.mk _ a=Ideal.Quotient.mk _ p at he
    have hh:=Ideal.Quotient.eq.mp he.symm
    exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
 have hr:=f.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
 exact hr.symm
theorem jet_le(h:I≤A)(hh:A≤I⊔J):
  localSize I x n=localSize A x n+jetLength I J x n-jetLength A J x n:=by
 have hi:A⊔J=I⊔J:=
  le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
 have h1:=split_jet I J x n
 have h2:=split_jet A J x n
 rw[hi] at h2
 omega
end
/- AtlasDewSlot71 -/
section
theorem jet_mul(I J:Ideal (MvPolynomial σ E))(hg:g∈thick x q)(n:ℕ):
  jetLength I (Ideal.span {g}*J) x (n+q)≤jetLength I J x n:=by
 let L:=I⊔thick x (n+q+1)
 let B:=I⊔thick x (n+1)
 let f:(MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L):=
  Submodule.liftQ B
   ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
    (LinearMap.mulLeft (MvPolynomial σ E) g))
   (by
    intro p hp
    rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
     AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[mul_add]
    refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
     (Ideal.mem_sup_right ?_)
    rw[show n+q+1=q+(n+1) by omega]
    exact thick_mul hg hb)
 let v:=(f.restrictScalars E).domRestrict (slot I J x n)
 have he:slot I (Ideal.span {g}*J) x (n+q)≤LinearMap.range v:=by
  intro y hy
  obtain⟨p,hp,rfl⟩:=Submodule.mem_map.mp hy
  obtain⟨a,ha,rfl⟩:=Ideal.mem_span_singleton_mul.mp hp
  exact⟨⟨_,slot_mem _ ha⟩,rfl⟩
 exact(Submodule.finrank_mono he).trans v.finrank_range_le
theorem jet_step(I J:Ideal (MvPolynomial σ E))(hg:g∈thick x q)(n:ℕ):
  jetLength I J x (n+q) ≤
  jetLength (I⊔Ideal.span {g}*J) J x (n+q)+jetLength I J x n:=by
 have he:I⊔Ideal.span {g}*J⊔J=I⊔J:=by
  rw[sup_assoc,sup_eq_right.mpr (show Ideal.span {g}*J≤J from Ideal.mul_le_right)]
 have h1:=split_jet I J x (n+q)
 have h2:=split_jet I (Ideal.span {g}*J) x (n+q)
 have h3:=split_jet (I⊔Ideal.span {g}*J) J x (n+q)
 rw[he] at h3
 have h4:=jet_mul I J hg n
 omega
end
/- AtlasDewParameters71 -/
section
def cutList:List (MvPolynomial σ E)→Ideal (MvPolynomial σ E)
 | []=> ⊥
 | g::L=>Ideal.span {g}⊔cutList L
theorem jet_parameters(hq:0<q)(L:List (MvPolynomial σ E))
  (hg:∀g∈L,g∈thick x q)
  (h:Cap (jetLength (I⊔cutList L*J) J x) 0 a):
  Cap (jetLength I J x) L.length
   (a/(q^L.length*(Nat.factorial L.length:ℚ))):=by
 induction L generalizing I with
 | nil=>
  simpa[cutList] using h
 | cons g L ih=>
  rw[cutList,Ideal.sup_mul,←sup_assoc] at h
  have hh:=ih (fun f hf=>hg f (List.mem_cons_of_mem _ hf)) h
  rw[List.length_cons]
  apply accumulate (jet_step I J (hg g (by simp))) _ hq (Nat.succ_pos _)
   (c:=a/(q^L.length*(Nat.factorial L.length:ℚ)))
  · rw[pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hp:(q:ℚ)≠0:=by positivity
    have hL:(L.length+1:ℕ)≠0:=Nat.succ_ne_zero _
    have hL':((L.length+1:ℕ):ℚ)≠0:=by exact_mod_cast hL
    have hv:(Nat.factorial L.length:ℚ)≠0:=by positivity
    apply le_of_eq
    field_simp
  · exact hh
theorem jet_parameters_full(hp:P.IsPrime)(hd:dim P=d)(hJ:¬ J≤P)(hd':0<d)
  (hq:0<q)(L:List (MvPolynomial σ E))(hl:L.length=d)
  (hg:∀g∈L,g∈thick x q)
  (h:Cap (jetLength (P⊔cutList L*J) J x) 0 a):
  Cap (localSize P x) d (a/(q^d*(Nat.factorial d:ℚ))):=by
 obtain⟨g,hgJ,hgP⟩:=Set.not_subset.mp hJ
 have h':dim (P⊔J)<d:=by
  have ht:P⊔Ideal.span {g}≤P⊔J:=
   sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
  have hc:dim (P⊔J)≤dim P-1:=
   (natDegree_affineHilbertPolynomial_le_of_le ht).trans (cut_drop hp hgP)
  omega
 have hi:=jet_parameters hq L hg h
 rw[hl] at hi
 refine Cap.plus (c:=0) (F:=localSize (P⊔J) x) (G:=jetLength P J x)
  (fun n=>(split_jet P J x n).le) ?_ hi (by simp)
 refine cap_raise (c:=(affineHilbertPolynomial (P⊔J)).leadingCoeff) ?_ h' (le_refl 0)
 refine⟨affineHilbertPolynomial (P⊔J),le_rfl,le_rfl,?_⟩
 filter_upwards [eventually_eval_affineHilbertPolynomial (P⊔J)] with n hn
 rw[hn]
 exact_mod_cast local_hilbert (P⊔J) x n
end
section
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
/- AtlasDewSpot71 -/
section
def lands(P J:Ideal (MvPolynomial σ E))(x:σ→E)(t:ℕ):=
 P⊔thick x t*J
def spot(P J:Ideal (MvPolynomial σ E))(V:Submodule E (MvPolynomial σ E))
  (x:σ→E)(t:ℕ):=
 (Ideal.Quotient.mkₐ E (lands P J x t)).toLinearMap.domRestrict V
def spotRank(P J:Ideal (MvPolynomial σ E))(V:Submodule E (MvPolynomial σ E))
  (x:σ→E)(t:ℕ):=
 Module.finrank E (LinearMap.range (spot P J V x t))
structure Separates(P J:Ideal (MvPolynomial σ E))
  (V:Submodule E (MvPolynomial σ E))(T:Finset ι)(u:ι→σ→E)(t:ℕ):Prop where
 included:V≤J.restrictScalars E
 split:∀z∈T,∀p∈J,∃v∈V,p-v∈lands P J (u z) t ∧
  ∀y∈T,y≠z→v∈lands P J (u y) t
variable[FiniteDimensional E V]
theorem Separates.total(h:Separates P J V T u t):
  (∑z∈T,spotRank P J V (u z) t)≤Module.finrank E V:=by
 let f (z:T):=spot P J V (u z) t
 let F:=LinearMap.pi fun z=>(f z).rangeRestrict
 have hs:Function.Surjective F:=by
  intro a
  have he (z:T):∃v:V,(f z).rangeRestrict v=a z ∧
    ∀y:T,y≠z→(f y).rangeRestrict v=0:=by
   obtain⟨p,hp'⟩:=(a z).property
   have hp:(f z).rangeRestrict p=a z:=Subtype.ext hp'
   obtain⟨v,hv,hz,hy⟩:=h.split z z.property p (h.included p.property)
   refine⟨⟨v,hv⟩,?_,?_⟩
   · rw[←hp]
     exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
   · intro y hn
     exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hy y y.property (fun hh=>hn (Subtype.ext hh))))
  choose v hv hw using he
  refine⟨∑z:T,v z,?_⟩
  funext z
  change (f z).rangeRestrict _=_
  rw[map_sum,sum_eq_single z]
  · exact hv _
  · exact fun y _ hn=>hw _ _ (Ne.symm hn)
  · simp
 let _:∀z:T,Module.Free E (LinearMap.range (f z)):=fun z=>inferInstance
 let _:∀z:T,Module.Finite E (LinearMap.range (f z)):=fun z=>inferInstance
 have hh:=LinearMap.finrank_le_finrank_of_surjective hs
 rw[Module.finrank_pi_fintype] at hh
 rw[←sum_coe_sort]
 exact hh
theorem Separates.one(h:Separates P J V T u t){z:ι}(hz:z∈T)
  (hi:lands P J (u z) t≤I⊔thick (u z) (n+1)):
  jetLength I J (u z) n≤ spotRank P J V (u z) t:=by
 let A:=spot P J V (u z) t
 let B:=(Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
 have he:slot I J (u z) n≤LinearMap.range B:=by
  intro y hy
  obtain⟨p,hp,rfl⟩:=Submodule.mem_map.mp hy
  obtain⟨v,hv,he,_⟩:=h.split z hz p hp
  exact⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
 exact(Submodule.finrank_mono he).trans B.finrank_range_le
end
/- AtlasDewSpotCost71 -/
section
def Sourced(P:Ideal (MvPolynomial σ E))(x:σ→E)(d q t:ℕ):Prop:=
 ∃L:List (MvPolynomial σ E),L.length=d ∧
  (∀g∈L,g∈thick x q)∧ ∀n,thick x t≤P⊔cutList L⊔thick x (n+1)
theorem cap_load{a:ι→ℚ}(h:∀z∈T,Cap (localSize P (u z)) d (a z)):
  Cap (load P T u (fun _=>1)) d (∑z∈T,a z):=by
 induction T using Finset.induction_on with
 | empty=>
  refine⟨0,by simp,by simp,?_⟩
  simp[load]
 | @insert z T hz ih=>
  rw[sum_insert hz]
  exact Cap.plus (fun n=>by simp[load,hz]) (h z (mem_insert_self ..))
   (ih fun y hy=>h y (mem_insert_of_mem hy)) le_rfl
variable[FiniteDimensional E V]
theorem Separates.cost(h:Separates P J V T u t)
  (hp:P.IsPrime)(hd:dim P=d)(hd':0<d)(hJ:¬ J≤P)(hq:0<q)
  (hs:∀z∈T,Sourced P (u z) d q t):
  Cap (load P T u (fun _=>1)) d
   (Module.finrank E V/((q:ℚ)^d*(Nat.factorial d:ℚ))):=by
 let c (z:ι):=(spotRank P J V (u z) t:ℚ)/(q^d*(Nat.factorial d:ℚ))
 have hb:(∑z∈T,c z) ≤
   Module.finrank E V/((q:ℚ)^d*(Nat.factorial d:ℚ)):=by
  unfold c
  rw[←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.total
 refine cap_mono (cap_load ?_) (fun _=>le_rfl) hb
 intro z hz
 obtain⟨L,hl,hg,he⟩:=hs z hz
 apply jet_parameters_full hp hd hJ hd' hq L hl hg
 refine⟨Polynomial.C (spotRank P J V (u z) t:ℚ),by simp,by simp,?_⟩
 filter_upwards with n
 rw[Polynomial.eval_C]
 apply Nat.cast_le.mpr
 apply h.one hz
 refine sup_le (le_sup_left.trans le_sup_left) ?_
 have hh:=Ideal.mul_mono (he n) (le_refl J)
 rw[Ideal.sup_mul,Ideal.sup_mul] at hh
 exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)
end
end
/- AtlasDewReduced71 -/
section
theorem cutList_power{L:List (MvPolynomial σ E)}(h:0<L.length)(q:ℕ):
  cutList L^(L.length*q)≤cutList (L.map (fun g=>g^q)):=by
 induction L with
 | nil=>simp at h
 | cons g L ih=>
  rw[List.map_cons,List.length_cons,Nat.succ_mul,add_comm,cutList,cutList]
  by_cases h':L.length=0
  · have hL:=List.length_eq_zero_iff.mp h'
    subst L
    simp[cutList,Ideal.span_singleton_pow]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
  rw[Ideal.span_singleton_pow]
theorem reduced_once(hA:A≤D)(h:D^(t+1)≤P⊔A*D^t⊔D^(t+2))(i:ℕ):
  D^(t+i)≤P⊔A^i⊔D^(t+i+1):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  have he:D^(t+i.succ)=D^(t+1)*D^i:=by rw[←pow_add];congr 1;omega
  rw[he]
  have hh:=Ideal.mul_mono h (le_refl (D^i))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) ?_)
  · have hu:=Ideal.mul_mono (le_refl A) ih
    rw[Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
    refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
     (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
    exact(Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
     rw[←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
  · rw[show t+2+i=t+i.succ+1 by omega];exact le_sup_right
theorem thicken_lift(h:D^t≤A⊔D^(t+1))(i:ℕ):D^t≤A⊔D^i:=by
 by_cases hi:i≤t
 · exact(Ideal.pow_le_pow_right hi).trans le_sup_right
 suffices ∀j,D^t≤A⊔D^(t+j) from by simpa[Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  have hh:=Ideal.mul_mono h (le_refl (D^j))
  rw[Ideal.sup_mul,←pow_add,←pow_add] at hh
  refine ih.trans (sup_le le_sup_left (hh.trans ?_))
  rw[show t+1+j=t+j.succ by omega]
  exact sup_le_sup Ideal.mul_le_left le_rfl
end
/- AtlasDewReducedBy71 -/
section
def ReducedBy(P:Ideal (MvPolynomial σ E))(x:σ→E)(d t:ℕ):Prop:=
 ∃L:List (MvPolynomial σ E),L.length=d∧cutList L≤thick x 1 ∧
  (thick x 1)^(t+1)≤P⊔cutList L*(thick x 1)^t⊔(thick x 1)^(t+2)
theorem cutList_sub{L:List (MvPolynomial σ E)}(h:cutList L≤A)
  {g:MvPolynomial σ E}(hg:g∈L):g∈A:=by
 induction L with
 | nil=>simp at hg
 | cons g' L ih=>
  rw[cutList,sup_le_iff] at h
  rcases List.mem_cons.mp hg with he|hh
  · subst g'
    exact h.1 (Ideal.mem_span_singleton_self _)
  · exact ih h.2 hh
theorem ReducedBy.sourced(h:ReducedBy P x d t)(hd:0<d)
  (q:ℕ){m:ℕ}(hm:t+d*q≤ m):Sourced P x d q m:=by
 obtain⟨L,rfl,hl,hred⟩:=h
 refine⟨L.map (fun g=>g^q),List.length_map _,?_,?_⟩
 · intro g hg
   obtain⟨f,hf,rfl⟩:=List.mem_map.mp hg
   exact thick_pow x q (Ideal.pow_mem_pow (cutList_sub hl hf) _)
 intro n
 have hh:=reduced_once hl hred (L.length*q)
 rw[thick_eq_pow x m,thick_eq_pow x (n+1)]
 exact(Ideal.pow_le_pow_right hm).trans ((thicken_lift hh (n+1)).trans
  (sup_le_sup (sup_le_sup le_rfl (cutList_power hd q)) le_rfl))
end
section
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
/- AtlasDewSmaller71 -/
section
variable{F:Type} [AddCommGroup F][Module E F]{U:Submodule E F}
 [FiniteDimensional E U]{π:MvPolynomial σ E →ₗ[E] F}
theorem Separates.smaller(h:Separates P J V T u t)
  (hπ:LinearMap.ker π≤P.restrictScalars E)
  (hv:∀p∈V,π p∈U):
  ∃W:Submodule E (MvPolynomial σ E),FiniteDimensional E W ∧
   Module.finrank E W≤Module.finrank E U∧Separates P J W T u t:=by
 let f:=π.domRestrict V
 let hU:LinearMap.range f≤U:=by
  rintro _ ⟨p,rfl⟩
  exact hv p p.property
 let _:=Submodule.finiteDimensional_of_le hU
 obtain⟨g,hg⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
 let w:=V.subtype.comp g
 refine⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
  (Submodule.finrank_mono hU),?_,?_⟩
 · rintro _ ⟨p,rfl⟩
   exact h.included (g p).property
 intro z hz p hp
 obtain⟨v,hv,hz',hy⟩:=h.split z hz p hp
 let y:=f.rangeRestrict ⟨v,hv⟩
 have hw:v-w y∈P:=by
  apply hπ
  rw[LinearMap.mem_ker,map_sub,sub_eq_zero]
  have he:f.rangeRestrict (g y)=y:=DFunLike.congr_fun hg y
  exact congrArg Subtype.val he.symm
 refine⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
 · have hh:=Ideal.add_mem (lands P J (u z) t) hz' (Ideal.mem_sup_left hw)
   rwa[sub_add_sub_cancel] at hh
 · intro z' hz' hn
   have hh:=Ideal.sub_mem (lands P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
   rwa[sub_sub_cancel] at hh
end
/- AtlasDewDensity71 -/
section
def Covered(P:Ideal (MvPolynomial σ E))(T:Finset ι)(u:ι→σ→E)
  (F:ℕ→ℕ):Prop:=
 ∃l:ℕ,∀t n:ℕ,10*t+l≤n →
  ∃(J:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E)),
   ¬ J≤P∧FiniteDimensional E V∧Module.finrank E V≤F n∧Separates P J V T u t
theorem Covered.mass{F:ℕ→ℕ}(h:Covered P T u F)
  (hp:P.IsPrime)(hd:dim P=d)(hd':0<d)
  (hs:∀z∈T,∃t,ReducedBy P (u z) d t)
  (hF:Cap F d a)(hb:a*((10*d+1:ℕ):ℚ)^d<b*(d.factorial:ℚ)):
  Cap (load P T u (fun _=>1)) d b:=by
 obtain⟨l,hl⟩:=h
 let r:=10*d+1
 let c:ℚ:=b*(d.factorial:ℚ)/(r:ℚ)^d
 have hr:0<r:=Nat.succ_pos _
 have hc:a<c:=(lt_div_iff₀ (by positivity:0<(r:ℚ)^d)).mpr hb
 obtain⟨N,hN⟩:=eventually_atTop.mp (hF.strict hc)
 choose! m hm using hs
 let L:=T.sup m
 let q:=10*L+l+N+1
 have hq:0<q:=Nat.succ_pos _
 have hq':N≤r*q:=(show N≤q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
 have hq'':10*(L+d*q)+l≤r*q:=by
  unfold r
  rw[add_mul,one_mul,mul_add,mul_assoc]
  unfold q
  omega
 obtain⟨J,V,hJ,hV,hw,hsep⟩:=hl _ _ hq''
 have hrank:=(hsep.cost hp hd hd' hJ hq (fun z hz=>
  (hm z hz).sourced hd' q (Nat.add_le_add_right (le_sup hz) _)))
 refine cap_mono hrank (fun _=>le_rfl) ?_
 rw[div_le_iff₀ (by positivity:0<(q:ℚ)^d*d.factorial)]
 refine(show(Module.finrank E V:ℚ)≤F (r*q) by exact_mod_cast hw).trans
  ((hN _ hq').le.trans (le_of_eq ?_))
 rw[Nat.cast_mul,mul_pow]
 unfold c
 have hR:(r:ℚ)^d≠0:=by positivity
 field_simp
end
end
/- AtlasDewCoordinates71 -/
section
def offset (x : σ → E) (i : σ) := MvPolynomial.X i - C (x i)
theorem offset_mem(x:σ→E)(i:σ):offset x i∈thick x 1:=by
 rw[thick_one]
 simp[offset]
theorem point_le(h:∀i,offset x i∈A):thick x 1≤A:=by
 have he (p:MvPolynomial σ E):p-C (eval x p)∈A:=by
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>
   rw[map_add,map_add,add_sub_add_comm]
   exact Ideal.add_mem _ hp hq
  | mul_X p i hp=>
   rw[map_mul,eval_X,map_mul,show p*MvPolynomial.X i-C (eval x p)*C (x i) =
    (p-C (eval x p))*MvPolynomial.X i+C (eval x p)*offset x i by unfold offset;ring]
   exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))
 intro p hp
 rw[thick_one,aeval_eq_eval] at hp
 simpa[hp] using he p
theorem linear_point(j:σ)(h:∀i,i≠j→ offset x i∈A)
  (h₂:(thick x 1)^2≤A)(p:MvPolynomial σ E):
  p-C (eval x p)-C (eval x (pderiv j p))*offset x j∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>
  rw[map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
   add_sub_add_comm]
  exact Ideal.add_mem _ hp hq
 | mul_X p i hp=>
  have hx:offset x j*offset x i∈A:=by
   apply h₂
   rw[sq]
   exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
  have h':(p-C (eval x p))*MvPolynomial.X i -
    C (eval x (pderiv j p))*C (x i)*offset x j∈A:=by
   have hh:=Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X i) _ hp)
    (Ideal.mul_mem_left _ (C (eval x (pderiv j p))) hx)
   convert hh using 1
   unfold offset
   ring
  rw[map_mul,eval_X,map_mul,pderiv_mul]
  by_cases hi:i=j
  · subst i
    simpa only[pderiv_X_self,mul_one,map_add,map_mul,eval_X,
     add_mul,sub_mul] using (show
     p*MvPolynomial.X j-C (eval x p)*C (x j)-
      (C (eval x (pderiv j p))*C (x j)+C (eval x p))*offset x j∈A by
      convert h' using 1;unfold offset;ring)
  · rw[pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
    convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x p)) (h i hi)) using 1
    unfold offset
    ring
end
end
section
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
/- AtlasDewForms71 -/
section
def forms(V:Submodule E (MvPolynomial σ E)):=Ideal.span (↑V:Set (MvPolynomial σ E))
theorem forms_mem(h:g∈V):g∈forms V:=Ideal.subset_span h
theorem forms_le:forms V≤J↔V≤J.restrictScalars E:=
 Ideal.span_le
theorem forms_mono(h:V≤W):forms V≤forms W:=
 forms_le.mpr fun _ hv=>forms_mem (h hv)
theorem forms_mul(V W:Submodule E (MvPolynomial σ E)):
  forms (V*W)=forms V*forms W:=by
 refine le_antisymm (forms_le.mpr ?_) ?_
 · intro p hp
   change p∈forms V*forms W
   exact Submodule.mul_induction_on hp
    (fun a ha b hb=>Ideal.mul_mem_mul (forms_mem ha) (forms_mem hb))
    (fun a b ha hb=>Ideal.add_mem _ ha hb)
 · change Submodule.span (MvPolynomial σ E) (↑V:Set (MvPolynomial σ E)) *
    Submodule.span (MvPolynomial σ E) (↑W:Set (MvPolynomial σ E))≤_
   rw[Submodule.span_mul_span]
   apply Submodule.span_le.mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   exact forms_mem (Submodule.mul_mem_mul ha hb)
theorem forms_pow(V:Submodule E (MvPolynomial σ E))(n:ℕ):
  forms (V^n)=forms V^n:=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero,Ideal.one_eq_top]
  exact(Ideal.eq_top_iff_one _).mpr (forms_mem (Submodule.one_le.mp le_rfl))
 | succ n ih=>rw[pow_succ,pow_succ,forms_mul,ih]
theorem forms_lift(x:σ→E)(h:g∈forms V):
  ∃v∈V,g-v∈thick x 1*forms V:=by
 induction h using Submodule.span_induction with
 | mem p hp=>exact⟨p,hp,by simp⟩
 | zero=>exact⟨0,zero_mem _,by simp⟩
 | add p q _ _ hp hq=>
  obtain⟨a,ha,hpa⟩:=hp
  obtain⟨b,hb,hqb⟩:=hq
  exact⟨a+b,add_mem ha hb,by rw[add_sub_add_comm];exact add_mem hpa hqb⟩
 | smul r p hp ih=>
  obtain⟨a,ha,he⟩:=ih
  refine⟨eval x r•a,V.smul_mem _ ha,?_⟩
  have hr:r-C (eval x r)∈thick x 1:=by rw[thick_one,aeval_eq_eval];simp
  rw[smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
   show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)
end
/- AtlasDewApprox71 -/
section
variable{A' B' C':Ideal (MvPolynomial σ E)}
structure LocalGen(P D A J:Ideal (MvPolynomial σ E)):Prop where
 first:A≤P⊔J⊔D*A
 sub:J≤P⊔A
theorem below_mul(h:J≤P⊔A)(D:Ideal (MvPolynomial σ E)):
  D*J≤P⊔D*A:=by
 have hh:=Ideal.mul_mono (le_refl D) h
 rw[Ideal.mul_sup] at hh
 exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)
theorem LocalGen.refl(P D A:Ideal (MvPolynomial σ E)):LocalGen P D A A:=
 ⟨le_sup_right.trans le_sup_left,le_sup_right⟩
theorem LocalGen.trans(h:LocalGen P D A' B')(g:LocalGen P D B' C'):
  LocalGen P D A' C':=by
 refine⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
  (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
  g.sub.trans (sup_le le_sup_left h.sub)⟩
 exact(below_mul h.sub D).trans (sup_le_sup le_sup_left le_rfl)
theorem LocalGen.left(h:LocalGen P D A' B')(I:Ideal (MvPolynomial σ E)):
  LocalGen P D (I*A') (I*B'):=by
 have hh:=Ideal.mul_mono (le_refl I) h.first
 rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
 exact⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
  below_mul h.sub I⟩
theorem LocalGen.right(h:LocalGen P D A' B')(I:Ideal (MvPolynomial σ E)):
  LocalGen P D (A'*I) (B'*I):=by
 rw[mul_comm _ I,mul_comm _ I]
 exact h.left I
theorem LocalGen.mul(h:LocalGen P D A' B')(g:LocalGen P D I J):
  LocalGen P D (A'*I) (B'*J):=
 (h.right _).trans (g.left _)
theorem LocalGen.pow(h:LocalGen P D A' B')(r:ℕ):
  LocalGen P D (A'^r) (B'^r):=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact LocalGen.refl ..
 | succ r ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem LocalGen.layer(h:LocalGen P D (D*J^(l+1)) (A*J^l))
  (hn:l≤n)(r:ℕ):
  LocalGen P D (D^r*J^(n+r)) (A^r*J^n):=by
 induction r with
 | zero=>simp;exact LocalGen.refl ..
 | succ r ih=>
  have hr:=h.right (D^r*J^(n+r-l))
  have e₁:D*J^(l+1)*(D^r*J^(n+r-l))=D^(r+1)*J^(n+r.succ):=by
   rw[mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
  have e₂:A*J^l*(D^r*J^(n+r-l))=A*(D^r*J^(n+r)):=by
   rw[mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
  rw[e₁,e₂] at hr
  rw[pow_succ' A,mul_assoc A]
  exact hr.trans (ih.left A)
theorem LocalGen.lift(h:LocalGen P (thick x 1) A (forms W))(hg:g∈A):
  ∃v∈W,g-v∈P⊔thick x 1*A:=by
 obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp (h.first hg)
 obtain⟨p,hp,u,hu,rfl⟩:=Submodule.mem_sup.mp ha
 obtain⟨v,hv,he⟩:=forms_lift x hu
 refine⟨v,hv,?_⟩
 rw[show p+u+b-v=p+(u-v)+b by ring]
 exact add_mem (add_mem (Ideal.mem_sup_left hp) (below_mul h.sub _ he))
  (Ideal.mem_sup_right hb)
end
section
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
/- AtlasDewLayer71 -/
section
theorem below_product(h:I≤P⊔A')(h':J≤P⊔B'):
  I*J≤P⊔A'*B':=by
 refine(below_mul h' _).trans (sup_le le_sup_left ?_)
 rw[mul_comm I,mul_comm A']
 exact below_mul h _
theorem below_power(h:I≤P⊔A')(r:ℕ):I^r≤P⊔A'^r:=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact le_sup_right
 | succ r ih=>rw[pow_succ,pow_succ];exact below_product ih h
structure Layered(P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset ι)(u:ι→σ→E)(z:ι)(l:ℕ)
  (U B:Submodule E (MvPolynomial σ E)):Prop where
 small:U≤V
 large:B≤V^155610
 point:LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
 block:LocalGen P (thick (u z) 1) (forms V^155610) (forms B)
 rest:∀y∈T,y≠z→forms B≤lands P (forms V^155610) (u y) 17290
variable(h:Layered P V T u z l U B)
include h
theorem Layered.approx(hn:l+i+155610*k≤n):
  LocalGen P (thick (u z) 1) (thick (u z) 1^i*forms V^n)
   (forms (U^i*V^(n-i-155610*k)*B^k)):=by
 have hh:=(h.point.layer (n:=n-i-155610*k) (by omega) i).mul (h.block.pow k)
 rw[←pow_mul,mul_assoc,←pow_add,show n-i-155610*k+i+155610*k=n by omega] at hh
 rw[forms_mul,forms_mul,forms_pow,forms_pow,forms_pow]
 exact hh
theorem Layered.sub(hn:l+i+155610*k≤n):
  U^i*V^(n-i-155610*k)*B^k≤V^n:=by
 have hh:=mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-155610*k)))) (pow_le_pow_left' h.large k)
 rwa[←pow_mul,←pow_add,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
theorem Layered.other(hn:l+i+155610*k≤n)(ht:t≤17290*k)
  (y:ι)(hy:y∈T)(h':y≠z):
  forms (U^i*V^(n-i-155610*k)*B^k)≤lands P (forms V^n) (u y) t:=by
 have hb:=below_power (h.rest y hy h') k
 rw[mul_pow,←pow_mul,thick_eq_pow (u y),←pow_mul,←thick_eq_pow] at hb
 have hs:=forms_mono (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-155610*k))))
 rw[←pow_add,forms_pow] at hs
 rw[forms_mul,forms_pow B]
 have hh:=below_product (hs.trans (le_sup_right (a:=P))) hb
 rw[mul_left_comm,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
 exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (thick_anti _ ht) le_rfl))
end
/- AtlasDewSeparation71 -/
section
theorem Layered.lift(h:Layered P V T u z l U B)
  (hn:l+t+155610*k≤n)(ht:t≤17290*k)
  (j:ℕ)(hi:i+j=t)
  (hg:g∈thick (u z) 1^i*forms V^n):
  ∃p∈V^n,g-p∈lands P (forms V^n) (u z) t ∧
   ∀y∈T,y≠z→p∈lands P (forms V^n) (u y) t:=by
 induction j generalizing i g with
 | zero=>
  have he:i=t:=by omega
  rw[he,←thick_eq_pow] at hg
  exact⟨0,zero_mem _,by rw[sub_zero];exact Ideal.mem_sup_right hg,
   fun _ _ _=>zero_mem _⟩
 | succ j ih=>
  have hl:l+i+155610*k≤n:=by omega
  obtain⟨p,hp,he⟩:=(h.approx hl).lift hg
  rw[←mul_assoc,←pow_succ'] at he
  obtain⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp he
  obtain⟨w,hw,he',hy⟩:=ih (i:=i+1) (by omega) hb
  refine⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
  · rw[←sub_sub,←hab,add_sub_assoc]
    exact add_mem (Ideal.mem_sup_left ha) he'
  · intro y hyt hyz
    exact add_mem (h.other hl ht y hyt hyz (forms_mem hp)) (hy y hyt hyz)
theorem Layered.separate(h:∀z∈T,∃l U B,Layered P V T u z l U B):
  ∃L:ℕ,∀t n:ℕ,10*t+L≤n→ Separates P (forms V^n) (V^n) T u t:=by
 choose! l U B h' using h
 let a:=T.sup l
 refine⟨a+155610,fun t n hn=>⟨forms_le.mp (forms_pow V n).le,?_⟩⟩
 intro z hz p hp
 let k:=t/17290+1
 have ht:t≤17290*k:=by unfold k;omega
 have hl:l z≤a:=le_sup hz
 have hk:l z+t+155610*k≤n:=by
  have hv:155610*k≤9*t+155610:=by
   unfold k
   rw[mul_add,mul_one]
   exact Nat.add_le_add_right ((show 155610*(t/17290)=9*(17290*(t/17290))
    by rw[←mul_assoc,show 9*17290=155610 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
  generalize (155610*k)=b at hv ⊢
  generalize (155610:ℕ)=c at hv hn
  omega
 have hh:p∈thick (u z) 1^0*forms V^n:=by simpa using hp
 exact(h' z hz).lift hk ht t (zero_add _) hh
end
section
variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}
/- AtlasDewPicks71 -/
section
theorem forms_span(f:Set (MvPolynomial σ E)):
  forms (Submodule.span E f)=Ideal.span f:=by
 exact le_antisymm (forms_le.mpr (Submodule.span_le.mpr Ideal.subset_span))
  (Ideal.span_le.mpr fun _ hp=>forms_mem (Submodule.subset_span hp))
def picked(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 {p | ∃b⊆s,b.card=n∧(∏i∈b,F i)=p}
def picks(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 Submodule.span E (picked F s n)
theorem picks_sub(hF:∀i,F i∈V)(s:Finset κ)(n:ℕ):
  picks F s n≤V^n:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨b,hb,rfl,rfl⟩
 clear hb
 induction b using Finset.induction_on with
 | empty=>simp[Submodule.one_le.mp (le_refl (1:Submodule E (MvPolynomial σ E)))]
 | @insert i b hi ih=>
  rw[prod_insert hi,card_insert_of_notMem hi,pow_succ']
  exact Submodule.mul_mem_mul (hF _) ih
theorem picks_insert(he:e∈s)(n:ℕ):
  Ideal.span {F e}*forms (picks F (s.erase e) n)≤forms (picks F s (n+1)):=by
 rw[picks,forms_span,picks,forms_span]
 change Submodule.span (MvPolynomial σ E) {F e} *
  Submodule.span (MvPolynomial σ E) _≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
 obtain rfl:=Set.mem_singleton_iff.mp ha
 have hn:e∉b:=fun h=>notMem_erase _ _ (hb h)
 exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
  card_insert_of_notMem hn,prod_insert hn⟩
theorem pick_unit(F:κ→MvPolynomial σ E)(s:Finset κ):
  forms (picks F s 0)= ⊤ := by
 apply(Ideal.eq_top_iff_one _).mpr
 exact forms_mem (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)
end
/- AtlasDewPickGen71 -/
section
def siteIdeal(F:κ→MvPolynomial σ E)(s:Finset κ):=Ideal.span (F '' (s:Set κ))
theorem siteIdeal_mul(h:∀e∈s,Ideal.span {F e}*J≤A):
  siteIdeal F s*J≤A:=by
 apply Ideal.mul_le.mpr
 intro a ha b hb
 induction ha using Submodule.span_induction with
 | mem p hp=>
  obtain⟨i,hi,rfl⟩:=hp
  exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
 | zero=>simp
 | add p q _ _ hp hq=>rw[add_mul];exact add_mem hp hq
 | smul r p _ hp=>rw[smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp
theorem picks_generate(hF:∀i,F i∈V)
  (h:∀c⊆s,s.card<c.card+n→forms V≤P⊔siteIdeal F c⊔D*forms V):
  LocalGen P D (forms V^n) (forms (picks F s n)):=by
 refine⟨?_,((forms_mono (picks_sub hF _ _)).trans (forms_pow V n).le).trans le_sup_right⟩
 induction n generalizing s with
 | zero=>rw[pick_unit];simp
 | succ n ih=>
  have hh:=Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (forms V^n))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
  apply siteIdeal_mul
  intro i hi
  have hs:∀c⊆s.erase i,(s.erase i).card<c.card+n →
    forms V≤P⊔siteIdeal F c⊔D*forms V:=by
   intro c hc hn
   rw[card_erase_of_mem hi] at hn
   exact h c (hc.trans (erase_subset ..)) (by omega)
  have hm:=Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
  refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (picks_insert hi n)) ?_)
  rw[pow_succ']
  exact Ideal.mul_mono le_rfl (Ideal.mul_mono
   ((Ideal.span_singleton_le_iff_mem _).mpr (forms_mem (hF i))) le_rfl)
end
/- AtlasDewPickVanish71 -/
section
theorem product_vanish(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*forms V)
  (b:Finset κ):
  Ideal.span {∏i∈b,F i}≤P⊔D^(b ∩ c).card*forms V^b.card:=by
 induction b using Finset.induction_on with
 | empty=>simp
 | @insert i b hi ih=>
  rw[prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
  by_cases hic:i∈c
  · have hn:i∉b ∩ c:=fun h=>hi (mem_inter.mp h).1
    rw[insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (forms V),
     mul_mul_mul_comm]
    exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
  · rw[insert_inter_of_notMem hic,pow_succ',mul_left_comm]
    exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr
     (Ideal.mem_sup_right (forms_mem (hF _)))) ih
theorem picks_vanish(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*forms V)
  (hb:∀b⊆s,b.card=n→t≤(b ∩ c).card):
  forms (picks F s n)≤P⊔D^t*forms V^n:=by
 rw[picks,forms_span,Ideal.span_le]
 rintro _ ⟨b,hs,rfl,rfl⟩
 apply(Ideal.span_singleton_le_iff_mem _).mp
 exact(product_vanish hF h b).trans (sup_le_sup le_rfl
  (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))
theorem siteIdeal_union(F:κ→MvPolynomial σ E)(s c:Finset κ):
  siteIdeal F (s ∪ c)=siteIdeal F s⊔siteIdeal F c:=by
 rw[siteIdeal,siteIdeal,siteIdeal,coe_union,Set.image_union,Ideal.span_union]
theorem omit_sites(h:forms V≤P⊔siteIdeal F (s ∪ c)⊔D*forms V)
  (hc:∀i∈c,F i∈P⊔D*forms V):
  forms V≤P⊔siteIdeal F s⊔D*forms V:=by
 have hh:siteIdeal F c≤P⊔D*forms V:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hc _ hi
 rw[siteIdeal_union,←sup_assoc] at h
 exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
  le_sup_right)
end
end
end
end
end
/- AtlasDewSites71 -/
section
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
structure Sites(f:Family) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 labels:T⊆f.labels
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,106532≤c.card →
  forms V≤P⊔siteIdeal F c⊔thick (u z) 1*forms V
 dead:∀z∈T,∀i∈f.misses z,F i∈P⊔thick (u z) 1*forms V
 point:∀z∈T,∃l U,U≤V ∧
  LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
theorem Family.many_misses(hz:z∈f.labels)(hy:y∈f.labels)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.hits z)(he:b.card=155610):
  17290≤(b ∩ f.misses y).card:=by
 have hu:b ∩ f.hits y⊆f.hits z ∩ f.hits y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.pair_hits hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.hits y)
 rw[Family.misses,←sdiff_eq_inter_compl]
 omega
theorem Family.large_set(f:Family)(z:K)(c:Finset I)(hc:c⊆f.hits z)
  (hs:(f.hits z).card<c.card+155610):106532≤(c ∪ f.misses z).card:=by
 have hd:Disjoint c (f.hits z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega
theorem Sites.separate(h:Sites f P V T u F):
  ∃L:ℕ,∀t n:ℕ,10*t+L≤n→ Separates P (forms V^n) (V^n) T u t:=by
 apply Layered.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=155610:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=17290:=⟨_,rfl⟩
 refine⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact picks_sub h.entry (f.hits z) n
 · rw[←hn]
   exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs=>
    omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa[←hn]))) (h.dead z hz)
 · intro y hy h'
   rw[←hn,←ht,lands,thick_eq_pow]
   exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
    (fun b hb he=>by
     rw[ht]
     exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))
end
section
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]
 {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
/- AtlasDewKnock71 -/
section
def Kills (J C A «Z» : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*«Z» ≤ C*J^r
theorem Kills.mono (h : Kills J C A «Z») (hF : F ≤ «Z») : Kills J C A F := by
 obtain⟨r,hr⟩:=h
 exact⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩
theorem knock (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
  (hF:A^(n+1)*F≤C*J^n)(m:ℕ):
  A^(n+1+m)*«Z» ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*«Z») := by
 induction m with
 | zero=>simp
 | succ m ih=>
  have hv : A^(n+1+m.succ)*«Z» = (A^(n+1+m))*(A*«Z») := by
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
theorem Kills.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
  (hF : Kills J C A F) (hb : Kills J C B «Z») : Kills J C A «Z» := by
 obtain⟨n,hn⟩:=hF
 obtain⟨m,hm⟩:=hb
 refine⟨n+(m+1),?_⟩
 rw[show n+(m+1)+1=n+1+(m+1) by omega]
 refine(knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
 have hh:=Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
 rw [mul_assoc,mul_comm «Z»,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
 exact hh
end
/- AtlasDewFoldKills71 -/
section
theorem Kills.zero(J C A:Ideal R):Kills J C A ⊥ :=
 ⟨0,by simp⟩
theorem Kills.bot (J C «Z» : Ideal R) : Kills J C ⊥ «Z» :=
 ⟨0,by simp⟩
theorem Kills.row (hA : A ≤ J) (h : A*«Z» ≤ C ⊔ J*F) (hF : Kills J C A F) :
  Kills J C A «Z» :=
 Kills.add hA (bot_le:(⊥ : Ideal R)≤J) (by simpa using h) hF (Kills.bot ..)
theorem Kills.of_linear(hA:A≤J)(hB:B≤J)
  (h : A*«Z» ≤ C ⊔ B*«Z») (hb : Kills J C B «Z») : Kills J C A «Z» :=
 Kills.add hA hB (by simpa using h) (Kills.zero ..) hb
theorem Kills.fold(hA:A≤J)(hB:B≤J)
  (h : Kills J (C ⊔ B*«Z») A «Z») (hb : Kills J C B «Z») : Kills J C A «Z» := by
 obtain⟨r,hr⟩:=h
 have hA':A^(r+1)≤J^(r+1):=Ideal.pow_right_mono hA _
 have hB':B*J^r≤J^(r+1):=by rw[pow_succ'];exact Ideal.mul_mono hB le_rfl
 have hb' : Kills (J^(r+1)) (C*J^r) (B*J^r) «Z» := by
  obtain⟨n,hn⟩:=hb
  refine⟨n,?_⟩
  rw[mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
  have hh:=Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
  rw[mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
   simp[mul_add,add_mul,add_comm,add_left_comm]] at hh
  exact hh
 rw[Ideal.sup_mul,mul_right_comm B] at hr
 obtain⟨n,hn⟩:=Kills.of_linear hA' hB' hr hb'
 rw[←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
 refine⟨r+(r+1)*n,?_⟩
 rw[show r+(r+1)*n+1=(r+1)*(n+1) by rw[mul_add,mul_one];omega]
 exact hn
end
end
end Dew71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewConvolution71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
section
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
section
def rows (q : ℕ → R) (n : ℕ) := Ideal.span (q '' (Set.Iio n))
theorem row_mem (q : ℕ → R) (hi : i < n) : q i ∈ rows q n :=
  Ideal.subset_span ⟨i,hi,rfl⟩
theorem rows_le (hh : ∀ i,h i ∈ D) (n : ℕ) : rows h n ≤ D := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact hh i
theorem rows_zero (q : ℕ → R) : rows q 0 = ⊥ := by
  simp [rows]
def convolution (q h : ℕ → R) (n : ℕ) := ∑ i ∈ range (n+1),q i*h (n-i)
theorem edge (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    q i*h j ∈ C ⊔ rows q i * D ⊔ J * rows h j := by
  let A := C ⊔ rows q i * D ⊔ J * rows h j
  have hs : ∑ a ∈ (range (i+j+1)).erase i,q a*h (i+j-a) ∈ A := by
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hm := mem_range.mp ha
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
        (row_mem q hl) (hh _)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  have hu : convolution q h (i+j) ∈ A := Ideal.mem_sup_left (Ideal.mem_sup_left hc)
  rw [convolution,←sum_erase_add _ _ (show i ∈ range (i+j+1) from mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left] at hu
  exact (add_mem_cancel_left hs).mp hu
theorem row_product (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    rows q (i+1)*rows h (j+1) ≤ C ⊔ rows q i * D ⊔ J * rows h j := by
  change Submodule.span R (q '' (Set.Iio _)) * Submodule.span R (h '' (Set.Iio _)) ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change a < i+1 at ha
  change b < j+1 at hb
  by_cases h1 : a = i
  · subst a
    by_cases h2 : b = j
    · subst b
      exact edge hq hh hc
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right
      (Ideal.mul_mem_mul (row_mem q (by omega)) (hh _)))
end

/- AtlasDewRowKill71 -/
section
theorem Kills.extend (hA : A ≤ J) (hD : D ≤ «Z» ⊔ F) (hF : J*F ≤ C)
    (h : Kills J C A «Z») : Kills J C A D := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
  rw [Ideal.mul_sup]
  refine sup_le hr ?_
  have hh := Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
  rw [pow_succ' J,mul_right_comm J] at hh
  exact hh.trans (Ideal.mul_mono hF le_rfl)
theorem rows_kill (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hd : D ≤ rows h m ⊔ F) (hf : J*F ≤ C)
    (hc : ∀ i<n,∀ j<m,convolution q h (i+j) ∈ C) :
    Kills J C (rows q n) D := by
  induction n with
  | zero => rw [rows_zero];exact Kills.bot ..
  | succ n ih =>
    have hN := ih (fun i hi => hc i (by omega))
    apply Kills.fold (rows_le hq _) (rows_le hq _) _ hN
    apply Kills.extend (rows_le hq _) hd (hf.trans le_sup_left)
    suffices ∀ j ≤ m,Kills J (C ⊔ rows q n*D) (rows q (n+1)) (rows h j)
        from this m le_rfl
    intro j hj
    induction j with
    | zero => rw [rows_zero];exact Kills.zero ..
    | succ j ih =>
      exact Kills.row (rows_le hq _) (row_product hq hh (hc _ (by omega) _ hj))
        (ih (by omega))
end
end

/- AtlasDewContactPoint71 -/
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {Q H : ℕ → MvPolynomial σ E}
theorem contact_point (hq : ∀ i,Q i ∈ J) (hh : ∀ i,H i ∈ D)
    (hd : D ≤ rows H 4 ⊔ (P ⊔ D^2)) (hj : J ≤ P ⊔ rows Q n ⊔ D*J)
    (hi : I ≤ P ⊔ D*J)
    (hc : ∀ i<n,∀ j<4,convolution Q H (i+j) ∈ P ⊔ I ⊔ D^2*J) :
    ∃ l : ℕ, LocalGen P D (D*J^(l+1)) (I*J^l) := by
  have hf : J*(P ⊔ D^2) ≤ P ⊔ I ⊔ D^2*J := by
    rw [Ideal.mul_sup,mul_comm J (D^2)]
    exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
  obtain ⟨l,hl⟩ := rows_kill hq hh hd hf hc
  have hgen : LocalGen P D J (rows Q n) :=
    ⟨hj,(rows_le hq _).trans le_sup_right⟩
  have he := (hgen.pow (l+1)).left D
  rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
    mul_assoc D,mul_comm _ D] at hl
  refine ⟨l,?_,?_⟩
  · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
    exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
  · have hv := below_mul hi (J^l)
    rw [mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
    exact hv
end
section
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
section
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}

/- AtlasDewEvalCoeff71 -/
section
theorem eval_in_space (h : ∀ i,p.coeff i ∈ V) (c : E) :
    eval (MvPolynomial.C c) p ∈ V := by
  rw [eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact V.smul_mem _ (h _)
theorem eval_in_ideal (h : ∀ i,p.coeff i ∈ J) (c : E) :
    eval (MvPolynomial.C c) p ∈ J := by
  rw [eval_eq_sum_range]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h _)
theorem eval_generates {κ : Type} {a : κ → E} {s : Finset κ}
    (ha : Function.Injective a) (hs : p.natDegree < s.card) (i : ℕ) :
    p.coeff i ∈ siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s := by
  let W := (siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s).restrictScalars E
  change p.coeff i ∈ W
  by_contra hi
  obtain ⟨L,hL,hL'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  let Q := ofFn s.card (fun j => L (p.coeff j))
  have hQ : Q.natDegree < s.card := ofFn_natDegree_lt (by omega) _
  have hco (j : ℕ) (hj : j < s.card) : Q.coeff j = L (p.coeff j) :=
    ofFn_coeff_eq_val_of_lt _ hj
  have hv (j : κ) (hj : j ∈ s) : eval (a j) Q = 0 := by
    have hx : eval (MvPolynomial.C (a j)) p ∈ W := Ideal.subset_span ⟨j,hj,rfl⟩
    have he : L (eval (MvPolynomial.C (a j)) p) = 0 := by
      rw [←Submodule.mem_bot (R:=E),←hL']
      exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
    rw [eval_eq_sum_range' hs,map_sum] at he
    rw [eval_eq_sum_range' hQ,←he]
    apply sum_congr rfl
    intro l hl
    rw [hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
      ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have hne : Q ≠ 0 := by
    intro he
    apply hL
    have hi' : i < s.card := by
      by_contra! h
      exact hL (by rw [coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
    rw [←hco i hi',he,coeff_zero]
  exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)
theorem convolution_coeff {R : Type} [CommRing R] (P Q : Polynomial R) (i : ℕ) :
    (P*Q).coeff i = convolution P.coeff Q.coeff i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl
end

/- AtlasDewPalette71 -/
section
def pool (p q : Polynomial (MvPolynomial σ E)) :=
  Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)
def wrong (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  p-q*w.map MvPolynomial.C
def palette (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  Submodule.span E (Set.range (wrong p q w).coeff)
theorem pool_left (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    p.coeff i ∈ pool p q := Submodule.subset_span (Or.inl ⟨i,rfl⟩)
theorem pool_right (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    q.coeff i ∈ pool p q := Submodule.subset_span (Or.inr ⟨i,rfl⟩)
theorem wrong_mem (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) (i : ℕ) :
    (wrong p q w).coeff i ∈ pool p q := by
  rw [wrong,coeff_sub,coeff_mul]
  apply sub_mem (pool_left _ _ _)
  apply Submodule.sum_mem
  intro a _
  rw [coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact (pool p q).smul_mem _ (pool_right _ _ _)
theorem wrong_sub (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :
    palette p q w ≤ pool p q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact wrong_mem p q w i
theorem palette_le {w : Polynomial E} :
    forms (palette p q w) ≤ J ↔ ∀ i,(wrong p q w).coeff i ∈ J := by
  rw [palette,forms_span,Ideal.span_le,Set.range_subset_iff]
  rfl
theorem pool_generate (hp : ∀ i,(wrong p q w).coeff i ∈ J)
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ J ⊔ A := by
  rw [pool,forms_span,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
  refine ⟨fun i => ?_,fun i => Ideal.mem_sup_right (hq i)⟩
  refine Submodule.mem_sup.mpr ⟨_,hp i, (q*w.map MvPolynomial.C).coeff i,?_,?_⟩
  · rw [coeff_mul]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hq _)
  · rw [wrong,coeff_sub,sub_add_cancel]
theorem pool_residue (hp : ∀ i,(wrong p q w).coeff i ∈ P ⊔ D*forms (pool p q))
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ P ⊔ A ⊔ D*forms (pool p q) := by
  rw [sup_right_comm]
  exact pool_generate hp hq
end

/- AtlasDewLocalData71 -/
section
variable {L : MvPolynomial σ E} {H : ℕ → MvPolynomial σ E}
structure LocalData (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E)
    (L : MvPolynomial σ E) (H : ℕ → MvPolynomial σ E) (n : ℕ) : Prop where
  small : q.natDegree ≤ 106531
  bound : (wrong p q w).natDegree < n
  long : 106535 ≤ n
  live : MvPolynomial.eval x L ≠ 0
  vanish : ∀ i,H i ∈ thick x 1
  cover : thick x 1 ≤ rows H 4 ⊔ (P ⊔ (thick x 1)^2)
  clear : ∀ i<n,L*(wrong p q w).coeff i - convolution q.coeff H i ∈ P
theorem cancel_at (hL : MvPolynomial.eval x L ≠ 0)
    (hg : g ∈ J) (he : L*g ∈ P ⊔ thick x 1 * J) :
    g ∈ P ⊔ thick x 1 * J := by
  let c : MvPolynomial σ E := MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
  have hc : 1-c*L ∈ thick x 1 := by
    rw [thick_one,MvPolynomial.aeval_eq_eval]
    simp [c,hL]
  have hh := add_mem (Ideal.mul_mem_left _ c he)
    (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
  rwa [sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh
section
variable (h : LocalData P x p q w L H n)
include h
theorem LocalData.inside (i : ℕ) :
    (wrong p q w).coeff i ∈ P ⊔ thick x 1 * forms (pool p q) := by
  by_cases hi : i<n
  · apply cancel_at h.live (forms_mem (wrong_mem p q w i))
    have hc : convolution q.coeff H i ∈ thick x 1 * forms (pool p q) := by
      rw [mul_comm]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul
        (forms_mem (pool_right p q j)) (h.vanish _)
    exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
  rw [coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
  exact zero_mem _
theorem LocalData.point :
    ∃ l U,U ≤ pool p q ∧ LocalGen P (thick x 1)
      (thick x 1*forms (pool p q)^(l+1)) (forms U*forms (pool p q)^l) := by
  have hr (i : ℕ) : q.coeff i ∈ rows q.coeff 106532 := by
    by_cases hi : i < 106532
    · exact row_mem _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by have := h.small;omega)]
    exact zero_mem _
  have hh := pool_residue h.inside hr
  obtain ⟨l,hl⟩ := contact_point (fun i => forms_mem (pool_right p q i))
    h.vanish h.cover hh (palette_le.mpr h.inside)
    (fun i hi j hj => by
      have ht : i+j<n := by have := h.long;omega
      apply Ideal.mem_sup_left
      have hm : (wrong p q w).coeff (i+j) ∈ forms (palette p q w) :=
        forms_mem (Submodule.subset_span ⟨_,rfl⟩)
      have he : L*(wrong p q w).coeff (i+j) - (L*(wrong p q w).coeff (i+j)-convolution q.coeff H (i+j)) ∈ P ⊔ forms (palette p q w) := sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
        (Ideal.mem_sup_left (h.clear _ ht))
      rwa [sub_sub_cancel] at he)
  exact ⟨l,_,wrong_sub p q w,hl⟩
end
variable {ρ : K →+* E} {v : E}
def gridValue (ρ : K →+* E) (v : E) (q : Polynomial (MvPolynomial σ E)) (i : I) :=
  eval (MvPolynomial.C (nodeAt ρ v i)) q
theorem local_dead
    (h : LocalData P x p q (translate ρ v (f.g z)) L H n)
    (i : I) (hi : i ∈ f.misses z)
    (hc : gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    gridValue ρ v q i ∈ P ⊔ thick x 1*forms (pool p q) := by
  let a := ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
  have ha : a ≠ 0 := sub_ne_zero.mpr fun h' =>
    f.mem_misses.mp hi (ρ.injective h'.symm)
  have he := eval_in_ideal h.inside (nodeAt ρ v i)
  rw [wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
  have hh : gridValue ρ v q i * MvPolynomial.C a ∈ P ⊔ thick x 1*forms (pool p q) := by
    have ht := sub_mem he (Ideal.mem_sup_left hc)
    simp only [gridValue,nodeAt] at ht ⊢
    unfold a
    rw [map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
    rwa [sub_sub_sub_cancel_left] at ht
  have hu := Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem local_sites (ht : T ⊆ f.labels)
    (hh : ∀ z ∈ T,∃ L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
    (hc : ∀ i,gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    Sites f P (pool p q) T u (gridValue ρ v q) := by
  refine ⟨ht,fun i => eval_in_space (pool_right p q) _,?_,?_,?_⟩
  · intro z hz c hc
    obtain ⟨L,H,h⟩ := hh z hz
    have hd : q.natDegree < c.card := lt_of_le_of_lt h.small hc
    exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
  · intro z hz i hi
    obtain ⟨L,H,h⟩ := hh z hz
    exact local_dead h i hi (hc i)
  · intro z hz
    obtain ⟨L,H,h⟩ := hh z hz
    exact h.point
variable [Fintype σ] {G : Type} [Field G] {π : MvPolynomial σ E →+* G}
  {M : Motion E σ} {d : Derivation ℤ E E}
def rawError (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E)
    (n i : ℕ) : MvPolynomial σ E :=
  if i < n then M.D^(n-i) * M.flow d i - M.D^n * MvPolynomial.C (w.coeff i) else 0
theorem rawError_zero (hw : ∀ i<n,
    MvPolynomial.eval x (M.flow d i) = (MvPolynomial.eval x M.D)^i * w.coeff i)
    (i : ℕ) : rawError M d w n i ∈ thick x 1 := by
  unfold rawError
  split_ifs with hi
  · rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
      MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
  · exact zero_mem _
theorem rawError_image (hd : π M.D ≠ 0) (w : Polynomial E)
    (i : ℕ) (hi : i < n) :
    π (rawError M d w n i) = (π M.D)^n *
      ((unwind π M.D (M.flow d) n).coeff i - π (MvPolynomial.C (w.coeff i))) := by
  rw [rawError,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
    unwind_coeff hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]
theorem cleared_convolution (hd : π M.D ≠ 0) (w : Polynomial E) (i : ℕ) (hi : i < n)
    (h : π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i) :
    M.D^n * (wrong p q w).coeff i -
      convolution q.coeff (rawError M d w n) i ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,wrong,coeff_sub,map_sub,h,
    convolution_coeff,convolution_coeff,convolution,convolution,convolution,map_sum,map_sum,
    ←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_mul,map_mul,rawError_image hd w _ (by omega : i-j<n),coeff_map,coeff_map]
  ring
structure CoveredRows (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E) (n : ℕ) : Prop where
  enough : thick x 1 ≤ rows (rawError M d w n) 4 ⊔ (P ⊔ (thick x 1)^2)
theorem at_regular (hM : M.Regular d x) (hd : π M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i * w.coeff i)
    (hc : CoveredRows (RingHom.ker π) x M d w n)
    (h : ∀ i<n,π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i)
    (hp : p.natDegree ≤ 242912) (hq : q.natDegree ≤ 106531) (hw' : w.natDegree ≤ 136637)
    (hn : 243168 < n) :
    LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n := by
  refine ⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi =>
    cleared_convolution hd w i hi (h i hi)⟩
  · have h' : (w.map (MvPolynomial.C (σ:=σ))).natDegree ≤ 136637 := (natDegree_map_le ..).trans hw'
    exact (natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
      ((natDegree_mul_le ..).trans_lt (by omega)))
  · rw [map_pow]
    exact pow_ne_zero _ hM.unit
end
end
section
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

/- AtlasDewObserve71 -/
section
variable {δ : Derivation ℤ G G} {a₀ : Fin 3}
theorem Orbit.recovers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (i : ℕ) (hi : i<n) :
    δ^[i] (π (MvPolynomial.X M.value)) =
      (i.factorial:G)*(unwind π M.D (M.flow d) n).coeff i := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,coeff_zero_eq_eval_zero,unwind_value _ _ _ hi,
      Motion.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ i ih =>
    have hh := Horizontal.recurrence.mp (h.horizontal hc) i (by omega)
    rw [Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
      Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
    ring
theorem Orbit.observed (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hi : a₀.val < n)
    (ho : π (MvPolynomial.X a₀) = δ^[a₀.val] (π (MvPolynomial.X M.value)))
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i) :
    offset x a₀ ∈ rows (rawError M d w n) 4 ⊔ (RingHom.ker π ⊔ (thick x 1)^2) := by
  let c := MvPolynomial.C (σ:=Fin 3) (a₀.val.factorial:E)
  let p := M.D^n * MvPolynomial.X a₀ - c*(M.D^(n-a₀.val)*M.flow d a₀.val)
  have hp : p ∈ RingHom.ker π := by
    have he : π c = (a₀.val.factorial:G) := by
      unfold c
      rw [map_natCast,map_natCast]
    rw [RingHom.mem_ker]
    unfold p
    rw [map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
      unwind_coeff h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,ho,h.recovers hc _ hi,sub_eq_zero]
    ring
  have hv : MvPolynomial.eval x p = 0 := by
    rw [←MvPolynomial.aeval_eq_eval];exact hx p hp
  have he : x a₀ = (a₀.val.factorial:E)*w.coeff a₀.val := by
    unfold p c at hv
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
      MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
    exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
  rw [←sup_assoc,sq]
  apply cancel_at (L:=M.D^n) (by rw [map_pow];exact pow_ne_zero _ hu) (offset_mem _ _)
  apply Ideal.mem_sup_left
  rw [show M.D^n * offset x a₀ = c*rawError M d w n a₀.val+p by
    unfold offset p c; rw [rawError,ite_eq_left hi,he,map_mul];ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (row_mem _ (lt_trans a₀.isLt (by decide : 3<4)))))
    (Ideal.mem_sup_right hp)
def Sees (π : MvPolynomial (Fin 3) E →+* G) (M : Motion E (Fin 3))
    (δ : Derivation ℤ G G) (x : Fin 3 → E) : Prop :=
  ∀ A : Ideal (MvPolynomial (Fin 3) E), RingHom.ker π ≤ A → (thick x 1)^2 ≤ A →
    (∀ i : Fin 3,π (MvPolynomial.X i) = δ^[i.val] (π (MvPolynomial.X M.value)) →
      offset x i ∈ A) → thick x 1 ≤ A
theorem Orbit.covers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hn : 4 ≤ n)
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i)
    (hs : Sees π M δ x) : CoveredRows (RingHom.ker π) x M d w n :=
  ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
    (fun i hi => h.observed hc (i.isLt.trans_le (by omega)) hi hx hu hw)⟩
end
section
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

/- AtlasDewLiftPair71 -/
section
theorem Fractions.finite_set (h : Fractions π) (s : Finset G) :
    ∃ c : G,c ≠ 0 ∧ ∀ a ∈ s,∃ p,π p=c*a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,hs⟩ := ih
    obtain ⟨p,q,hq,hp⟩ := h a
    obtain ⟨e,b,hb,he⟩ := h c
    refine ⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨e*p,by rw [map_mul,he,hp];ring⟩
    obtain ⟨r,hr⟩ := hs x hx
    exact ⟨b*r*q,by rw [map_mul,map_mul,hr];ring⟩
theorem lift_poly (h : ∀ a ∈ A₀.support.image A₀.coeff, ∃ p, π p = c₀*a) :
    ∃ p : Polynomial (MvPolynomial (Fin 3) E), p.natDegree ≤ A₀.natDegree ∧
      p.map π = C c₀*A₀ := by
  choose! q hq using h
  let p := ∑ i ∈ A₀.support, monomial i (q (A₀.coeff i))
  refine ⟨p,?_,?_⟩
  · unfold p
    apply natDegree_sum_le_of_forall_le
    exact fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
  ext i
  rw [coeff_map,coeff_C_mul]
  unfold p
  rw [finsetSum_coeff]
  by_cases hi : i ∈ A₀.support
  · rw [sum_eq_single_of_mem i hi]
    · rw [coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
    · exact fun j _ hj => by rw [coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
  · rw [sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
    intro j hj
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he : j = i => hi (he ▸ hj))]
structure LiftsPair (π : MvPolynomial (Fin 3) E →+* G)
    (p q : Polynomial (MvPolynomial (Fin 3) E)) (A B : Polynomial G) (c : G) : Prop where
  unit : c ≠ 0
  left : p.map π = C c * A
  right : q.map π = C c * B
  psize : p.natDegree ≤ A.natDegree
  qsize : q.natDegree ≤ B.natDegree
theorem Fractions.lifts_pair (h : Fractions π) (A B : Polynomial G) :
    ∃ p q c,LiftsPair π p q A B c := by
  obtain ⟨c,hc,he⟩ := h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
  obtain ⟨p,hp,hp'⟩ := lift_poly (A₀:=A) (fun _ hx => he _ (mem_union_left _ hx))
  obtain ⟨q,hq,hq'⟩ := lift_poly (A₀:=B) (fun _ hx => he _ (mem_union_right _ hx))
  exact ⟨p,q,c,hc,hp',hq',hp,hq⟩
namespace Reconstruction
variable (r : Reconstruction π b ρ v M d n s)
def tp := taylor (baseMap π v) r.num
def tq := taylor (baseMap π v) r.den
theorem shifted_contact :
    Polynomial.X^n ∣ r.tp - r.tq * unwind π M.D (M.flow d) n := by
  let U := unwind π M.D (M.flow d) n
  have hh : r.tp - r.tq * U = C r.pair.A.leadingCoeff⁻¹ *
      (row π ρ v U b.P b.Q*r.pair.A + row π ρ v U b.R b.S*r.pair.B) := by
    simp only [tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
      map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
      Polynomial.map_map]
    ring
  exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _
theorem shifted_grid (i : I) :
    eval (baseMap π (nodeAt ρ v i)) r.tp =
      eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) := by
  simp only [tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
  change eval (((baseMap π).comp ρ) (P1.node i)) _ =
    eval (((baseMap π).comp ρ) (P1.node i)) _ * ((baseMap π).comp ρ) (f.r i)
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
    b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
  ring
theorem lifted_contact (h : LiftsPair π p q r.tp r.tq c₀) (i : ℕ) (hi : i < n) :
    π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i := by
  have he := Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
  rw [coeff_sub,sub_eq_zero] at he
  rw [←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid (h : LiftsPair π p q r.tp r.tq c₀) (i : I) :
    gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
    h.left,h.right,eval_mul,eval_mul,eval_C]
  change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
    c₀*eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) = 0
  rw [r.shifted_grid,mul_assoc,sub_self]
theorem sites {a₀ : Fin 3} (h : LiftsPair π p q r.tp r.tq c₀)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 2*f.gap) (hn : 243168 < n) :
    Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q) := by
  have hphy := r.physical hjet.constant hjet.unit hjet.fresh (by omega : 0<n) hs
  have hp : p.natDegree ≤ 242912 := h.psize.trans (by rw [tp,natDegree_taylor];exact hphy.num)
  have hq : q.natDegree ≤ 106531 := h.qsize.trans (by rw [tq,natDegree_taylor];exact hphy.den)
  apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
  intro z hz
  have hw := (hreg z hz).run (fun i => (translate ρ v (f.g z)).coeff i)
    (by rw [hval];exact hjet.init _ hz)
    (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
  have ho := r.orbit.covers hjet.char (by omega : 4 ≤ n) (hx _ hz)
    (hreg z hz).unit hw (hsee _ hz)
  have hw' : (translate ρ v (f.g z)).natDegree ≤ 136637 := by
    rw [translate,natDegree_taylor]
    exact (natDegree_map_le ..).trans (f.tight (hjet.inside hz))
  exact ⟨_,_,at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end Reconstruction
end

/- AtlasDewWidth71 -/
section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {W : Submodule E G}
theorem coeff_rank_tower (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra k G] [Algebra E G] [IsScalarTower k E G] (A B : Polynomial G) (n : ℕ) :
    Module.finrank E ↥(tableSpace E A B ^ n : Submodule E G) ≤ coeffRank k A B n := by
  rw [coeffRank,tableSpace,tableSpace,Submodule.span_pow,Submodule.span_pow]
  apply Submodule.finrank_span_le_finrank_span
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)
theorem powered_image
    (θ : MvPolynomial (Fin 3) E →ₐ[E] G) (c : G)
    (h : ∀ p ∈ V,c*θ p ∈ W) (n : ℕ) :
    ∀ p ∈ V^n,c^n*θ p ∈ W^n := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hp
    rw [pow_zero,pow_zero,one_mul,θ.commutes]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
    · rw [map_add,mul_add];exact add_mem ha hb
theorem holds_mix (h : ∀ i,A₀.coeff i ∈ W)
    (v : Polynomial E) (i : ℕ) :
    ((v.map (algebraMap E G))*A₀).coeff i ∈ W := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro j _
  rw [coeff_map,←Algebra.smul_def]
  exact W.smul_mem _ (h _)
theorem holds_taylor (h : ∀ i,A₀.coeff i ∈ W) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v) A₀).coeff i ∈ W := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
  apply W.smul_mem
  rw [←map_natCast (algebraMap E G),←Algebra.smul_def]
  exact W.smul_mem _ (h _)
theorem mix_in_table (A B : Polynomial G) (p q : Polynomial K)
    (ρ : K →+* E) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v)
      (p.map ((algebraMap E G).comp ρ)*A + q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
      tableSpace E A B := by
  apply holds_taylor
  intro j
  rw [coeff_add,←Polynomial.map_map,←Polynomial.map_map]
  exact add_mem (holds_mix (fun l => Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
    (holds_mix (fun l => Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)
end

/- AtlasDewCover71 -/
section
section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {θ : MvPolynomial (Fin 3) E →ₐ[E] G}
  {a₀ : Fin 3}
theorem Sites.cover (h : Sites f (RingHom.ker θ.toRingHom) V T u F)
    (h0 : ∃ p ∈ V,θ p ≠ 0)
    (hc : c₀ ≠ 0) (hw : ∀ p ∈ V,c₀*θ p ∈ tableSpace E A₀ B₀) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀) := by
  obtain ⟨l,hl⟩ := h.separate
  refine ⟨l,fun t n hn => ?_⟩
  let L := (LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
  have hk : LinearMap.ker L ≤ (RingHom.ker θ.toRingHom).restrictScalars E := by
    intro p hp
    change c₀^n * θ p = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
  have hr : FiniteDimensional E ↥(tableSpace E A₀ B₀ ^ n : Submodule E G) :=
    Fresh.table_finite _ _ _ _
  obtain ⟨W,hW,hb,hh⟩ := (hl t n hn).smaller hk (powered_image θ c₀ hw n)
  refine ⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
  obtain ⟨p,hp,he⟩ := h0
  intro h'
  exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
    (h' (Ideal.pow_mem_pow (forms_mem hp) _)))
namespace Reconstruction
variable (r : Reconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span (h : LiftsPair θ.toRingHom p q r.tp r.tq c₀) :
    ∀ g ∈ pool p q,c₀⁻¹*θ g ∈ tableSpace E r.A r.B := by
  let L := (LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
  change pool p q ≤ (tableSpace E r.A r.B).comap L
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · change c₀⁻¹*θ.toRingHom (p.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tp,num,Duo.mixP,base_is]
    exact mix_in_table _ _ _ _ _ _ _
  · change c₀⁻¹*θ.toRingHom (q.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tq,den,Duo.mixQ,base_is]
    exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees θ.toRingHom M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
    (hs : s ≤ 2*f.gap) (hn : 243168 < n) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B) := by
  obtain ⟨p,q,c,h⟩ := r.clear.lifts_pair r.tp r.tq
  apply (r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
  refine ⟨q.coeff 0,pool_right p q 0,?_⟩
  change θ.toRingHom (q.coeff 0) ≠ 0
  rw [←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
  exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end Reconstruction
end
section
variable {a₀ : Fin 3}
variable {k₀ : Type} [Field k₀] [Algebra k₀ G]
theorem Reconstruction.covered (r : Reconstruction π b ρ v M d n s)
    (κ : k₀ →+* E)
    (hκ : ∀ c : k₀,baseMap π (κ c) = algebraMap k₀ G c)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 2*f.gap) (hn : 243168 < n) :
    Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B) := by
  letI := κ.toAlgebra
  letI := (baseMap π).toAlgebra
  letI : IsScalarTower k₀ E G := IsScalarTower.of_algebraMap_eq fun a => (hκ a).symm
  let θ₀ : MvPolynomial (Fin 3) E →ₐ[E] G := {π with commutes' := fun _ => rfl}
  exact Reconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
end
end
end Dew71
end
end

/- AtlasDewHeavy71 -/
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Fintype σ] {s v l k n p t : ℕ}
  {P : Ideal (MvPolynomial σ E)} {H F g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {B : Box σ} {c : ℚ} {r : ℕ}
  {D : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
structure Tariff (B : Box σ) (s v : ℕ) (g : MvPolynomial σ E) (k : ℕ) : Prop where
  first : WeightCap B.S (k*s) g
  second : WeightCap B.T (k*v) g
omit [Fintype σ] in
theorem Tariff.mono (h : Tariff B s v g k) (hn : k ≤ n) : Tariff B s v g n :=
  ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩
theorem Tariff.allowed (h : Tariff B s v g k) (hl : 0 < l)
    (ha : l*s ≤ B.a) (hb : l*v ≤ B.b) :
    Allowed (B.chart E) g ((k:ℚ)/l) :=
  ⟨l,k,hl,B.power h.first h.second ha hb,by rw [mul_div_cancel₀ _ (by positivity)]⟩
theorem weight_ordinary {W : σ → ℕ} (hw : ∀ i, W i ≤ k) (g : MvPolynomial σ E) :
    WeightCap W (g.totalDegree*k) g := by
  have he := (WeightCap.of_total (le_refl g.totalDegree)).scale k
  rw [mul_comm]
  exact he.decrease W (by simpa using hw)
structure Heavy (B : Box σ) (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (s v l : ℕ) (c : ℚ) (r : ℕ) : Prop where
  prime : P.IsPrime
  dim_eq : dim P = 2
  sites : ∀ z ∈ T, u z ∈ zeroLocus E P
  scale : 0 < l
  left : l*s ≤ B.a
  right : l*v ≤ B.b
  pos : 0 ≤ c
  curves : RateCap (B.chart E) P T u (fun _ => 1) 1 c
  excess : ¬ Cap (load P T u (fun _ => 1)) 2
    (c*((r:ℚ)/l)*coeff (B.chart E) P 2)
namespace Heavy
variable (h : Heavy B P T u s v l c r)
include h
theorem contains (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t) :
    g ∈ P := by
  by_contra hm
  apply h.excess
  refine h.curves.uniform (d:=2) h.pos (by decide) le_rfl h.prime h.dim_eq hm
    (hg.allowed h.scale h.left h.right) (fun z hz => Ideal.mem_sup_right (hv z hz)) ht ?_
  rw [mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
    (by positivity)) h.pos
theorem still (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k+n ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t)
    (hd : ∀ z ∈ T, Tangent D (thick (u z) t))
    (hstep : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)) :
    Still D P n g := by
  intro i hi
  have hi' : Tariff B s v (D^[i] g) (k+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih => rw [Function.iterate_succ_apply'];exact hstep ih
  exact h.contains hi' ht (by omega) (fun z hz => (hd z hz).still (hv z hz) n i hi)
end Heavy
end Dew71
end
end

/- AtlasDewGrow71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Fintype σ] [Nonempty σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {B : Box σ}
theorem Box.grow_rank (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (n : ℕ) (P : Ideal (MvPolynomial σ E)) :
    affineHilbertFunction P (n*q) ≤ affineHilbertFunction ((B.chart E).pull P) n := by
  let L := ((B.chart E).factor P).toLinearMap.domRestrict
    (quotientDegreeLE ((B.chart E).pull P) n)
  have he : quotientDegreeLE P (n*q) ≤ LinearMap.range L := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hp
    have hw (W : σ → ℕ) (c : ℕ) (h : ∀ i,q*W i ≤ c) :
        WeightCap W (c*n) g := by
      let m := univ.sup W
      apply (weight_ordinary (k:=m) (fun i => le_sup (f:=W) (mem_univ i)) g).mono
      have hm : q*m ≤ c := by
        obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup univ univ_nonempty W
        unfold m
        rw [hj]
        exact h j
      exact (Nat.mul_le_mul_right m hg).trans (by
        rw [mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
    obtain ⟨Q,hQ,hh⟩ := B.lift (hw _ _ hq) (hw _ _ hv)
    exact ⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
      change Ideal.Quotient.mk P ((B.chart E).tile Q) = _
      rw [hh]⟩
  exact (Submodule.finrank_mono he).trans L.finrank_range_le
theorem Box.grow_coeff (hp : 0 < q) (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (hd : dim P = d) :
    (affineHilbertPolynomial P).leadingCoeff * (q:ℚ)^d ≤ coeff (B.chart E) P d := by
  by_contra! ht
  obtain ⟨c,hc,hc'⟩ := exists_between ht
  have hl : c/(q:ℚ)^d < (affineHilbertPolynomial P).coeff d := by
    rw [div_lt_iff₀ (by positivity)]
    rwa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = d from hd] at hc'
  let U := (B.chart E).pull P
  have hh : Cap (affineHilbertFunction U) d (coeff (B.chart E) P d) :=
    ⟨_,((B.chart E).dimension P).trans_le hd.le,le_rfl,
      (eventually_eval_affineHilbertPolynomial U).mono fun _ h => h.ge⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower_eventual hd hl)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hh.strict hc)).exists
  have h' := hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
  have hs : (affineHilbertFunction P (n*q):ℚ) ≤ affineHilbertFunction U n := by
    exact_mod_cast Box.grow_rank hq hv n P
  exact h'.not_ge (hs.trans he.le)
end Dew71
end
end
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}

/- AtlasDewRegular71 -/
section
theorem regular_point (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) (hp : P ≤ A) (h₂ : (thick x 1)^2 ≤ A)
    (ha : ∀ i : Fin 2,offset x i.castSucc ∈ A) : thick x 1 ≤ A := by
  have hv : eval x H = 0 := by rw [←aeval_eq_eval];exact hx H hH
  have he (i : Fin 3) (hi : i ≠ 2) : offset x i ∈ A := by
    have hi' : i.val < 2 := by omega
    exact ha ⟨i.val,hi'⟩
  apply point_le
  intro i
  by_cases hi : i = 2
  · subst i
    have hl := linear_point 2 he h₂ H
    rw [hv,map_zero,sub_zero] at hl
    have hh := Ideal.sub_mem _ (hp hH) hl
    rw [sub_sub_cancel] at hh
    have hd := Ideal.mul_mem_left _ (C ((eval x (pderiv 2 H))⁻¹)) hh
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
  · exact he i hi
theorem regular_surface (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) : ReducedBy P x 2 0 := by
  let L := [offset x 0,offset x 1]
  have hg : ∀ i : Fin 2,offset x i.castSucc ∈ cutList L := by
    intro i
    apply cutList_sub le_rfl
    fin_cases i <;> simp [L,Fin.castSucc]
  refine ⟨L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨offset_mem _ _,offset_mem _ _,bot_le⟩
  rw [pow_zero,mul_one,pow_one]
  exact regular_point hx hH hs (le_sup_left.trans le_sup_left) le_sup_right
    (fun i => Ideal.mem_sup_left (Ideal.mem_sup_right (hg i)))
def lowShift (x : Fin 3 → E) : MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 3) E :=
  aeval (fun i : Fin 2 => offset x i.castSucc)
theorem lowShift_X (x : Fin 3 → E) (i : Fin 2) :
    lowShift x (MvPolynomial.X i) = offset x i.castSucc := by simp [lowShift]
theorem low_nonzero (hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) :
    ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ p.coeff 0 = 0 ∧ lowShift x p ∈ P := by
  have he := Atlas71.Multi.dim_pullback (lowShift x) hp
  have hn : ¬ P.comap (lowShift x) ≤ ⊥ := by
    intro h
    rw [bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
    simp [hd] at he
  have hb : ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ lowShift x p ∈ P := by
    by_contra! h
    apply hn
    intro p hm
    rw [Ideal.mem_bot]
    exact by_contra fun hn' => h p hn' hm
  obtain ⟨p,hp',hm⟩ := hb
  refine ⟨p,hp',?_,hm⟩
  have hh : (aeval x).comp (lowShift x) = aeval (0 : Fin 2 → E) := by
    ext i
    simp [lowShift,offset]
  rw [←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
  exact hx _ hm
end

/- AtlasDewCurve71 -/
section
theorem regular_curve [Infinite E] (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) : ∃ e,ReducedBy P x 1 e := by
  obtain ⟨p,hp',h0,hm⟩ := low_nonzero hp hd hx
  obtain ⟨e,v,hv,hv',hl,hr⟩ := Aster71.initial_form hp' h0 1
  let D := thick x 1
  let z := offset x 1 * C ((v 1)⁻¹)
  have hz : z ∈ D := Ideal.mul_mem_right _ _ (offset_mem _ _)
  let w (i : Fin 2) := offset x i.castSucc - z*C (v i)
  let L := [w 0]
  let B := cutList L
  have hw (i : Fin 2) : w i ∈ B := by
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have hh : w 1 = 0 := by
        change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1) = 0
        rw [mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
      change w 1 ∈ B
      rw [hh];exact Ideal.zero_mem _
  have hd' (i : Fin 2) : w i ∈ D := Ideal.sub_mem _ (offset_mem _ _)
    (Ideal.mul_mem_right _ _ hz)
  refine ⟨e,L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hd' _,bot_le⟩
  refine Aster71.remove_direction hz ?_ (Aster71.direction_force (fun i => by
    rw [lowShift_X];exact offset_mem _ _) hm hz (fun i => by
    rw [lowShift_X];exact hw i) hv' hl hr)
  apply regular_point hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
  intro i
  have hu : offset x i.castSucc ∈ B ⊔ Ideal.span {z} := by
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,
      Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
  exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right : B ≤ P ⊔ B) le_rfl) hu)
theorem regular_component [Infinite E] (hp : P.IsPrime) (hd : dim P = m+1) (hm : m ≤ 1)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P) (hs : eval x (pderiv 2 H) ≠ 0) :
    ∃ e, ReducedBy P x (m+1) e := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · exact regular_curve hp hd hx hH hs
  exact ⟨0,regular_surface hx hH hs⟩
end

/- AtlasDewActive71 -/
section
structure Active (P : Ideal (MvPolynomial (Fin 3) E)) (T : Finset K)
    (j : K → Fin 3 → E) (m : ℕ) : Prop where
  prime : P.IsPrime
  dimension : dim P = m+1
  range : m ≤ 1
  data : ∀ z ∈ T, j z ∈ zeroLocus E P
  two : 1 < T.card
theorem Active.moving (h : Active (RingHom.ker φ) T j m)
    (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.data z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  exact h.two.not_ge (card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm))
theorem Active.reconstruct (h : Active P T j m)
    (hj : JetData f ι u d j T 2 n)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j z))
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hs : (scalarMotion d R).check d basis ι u n r.x ∈ P)
    (hx : basis.d < r.x) (hn : 2*r.x ≤ n) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial (Fin 3) E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d R) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h.two)
    intro he
    apply (hreg z hz).unit
    rw [←aeval_eq_eval]
    exact h.data z hz _ (RingHom.mem_ker.mpr he)
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh ht hD (by rw [Dew71.scalar_rate,map_mul])
  have hm := h.moving hj.values
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) hj.constant hj.unit
    hj.char hj.fresh hm hx hn (RingHom.mem_ker.mp hs)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end

/- AtlasDewThinRank71 -/
section
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
def closedScale (m v : ℕ) : ℚ := if m = 0 then 45 else 120000000*(v:ℚ)
theorem Active.closed (h : Active P T j m)
    (hj : JetData f ι (ν Polynomial.X) d j T 2 n)
    (hreg : ∀ z ∈ T,(scalarMotion d R).Regular d (j z))
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hs : (scalarMotion d R).check d basis ι (ν Polynomial.X) n r.x ∈ P)
    (hx : basis.d < r.x)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid basis.d) (hgap : r.x ≤ 2*f.gap) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v) (hW : (scalarMotion d R).Small Fin.val (2*v))
    (hR : R ∈ P) (hR' : ShortEq k R)
    (hcut : ChartBound k P ((scalarMotion d R).check d basis ι (ν Polynomial.X) n r.x) m) :
    Cap (load P T j (fun _ => 1)) (m+1)
      (closedScale m v * (MvPolynomial.affineHilbertPolynomial P).leadingCoeff) := by
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hj hreg ht hs hx (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hsee : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hj rfl hreg hsee h.data hgap (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) (m+1) (4*L*(130000*v:ℚ)^m) := by
    refine g.scalar_rank hbase hι hd hj.fresh hchar hr hgap hn hn' hW
      (fun i hi' => by omega) (by omega) hR hR' hcut h.dimension
      (e:=2*L) (by change L<2*L;linarith) ?_
    rcases (show m = 0 ∨ m = 1 by have := h.range;omega) with rfl|rfl <;>
      push_cast <;> apply le_of_eq <;> ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j z) (m+1) t := by
    apply regular_component h.prime h.dimension h.range (h.data z hz) hR
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j z) (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  refine hg.mass h.prime h.dimension (by omega) he hu ?_
  change _ < closedScale m v * L * _
  rcases (show m = 0 ∨ m = 1 by have := h.range;omega) with rfl|rfl
  · norm_num [closedScale,Nat.factorial]; linarith only [hp]
  norm_num [closedScale,Nat.factorial]
  linarith only [show 0 < (v:ℚ)*L by positivity]
end
end Dew71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPass71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:Rate}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
theorem curve_forced{τ:Type} [Finite τ]{L:Embedding E (Fin 3) τ}
  (hp:P.IsPrime)(hd:dim P=1)(hi:Set.InjOn j (T:Set K))
  (h:¬ Cap (load P T j (fun _=>1)) 1 (a*coeff L P 1))
  (he:L.lifts G s)(hl:s<a*l)(hv:∀z∈T,G∈thick (j z) l):
  G∈P:=by
 by_contra hn
 have heq:volume (L.pull P) (T.image (L.image ∘ j))=load P T j (fun _=>1):=by
  rw[load_one hi,←Finset.image_image,L.volume_eq]
  congr 2
  exact Subsingleton.elim _ _
 obtain⟨n,hn'⟩:=Aster71.not_linear_bound h l
 have hdim:=(L.dimension P).trans hd
 have hinj:Set.InjOn (L.image ∘ j) (T:Set K):=
  fun _ hz _ hy he=>hi hz hy (L.image_inj he)
 have hh:Aster71.CurveLevel (L.pull P) T (L.image ∘ j) 1 a l n:=by
  refine⟨hp.comap L.tile,hdim,hinj,by decide,?_⟩
  rw[heq,Aster71.curveRate,Polynomial.leadingCoeff,show
   (affineHilbertPolynomial (L.pull P)).natDegree=1 from hdim]
  simpa[coeff] using hn'
 obtain⟨U,hU,hU'⟩:=he
 have hx:U∉L.pull P:=by
  rw[Embedding.pull,Ideal.mem_comap,hU'];exact hn
 have hu (z:K) (hz:z∈T):U∈L.pull P⊔thick ((L.image ∘ j) z) (l*1):=by
  rw[mul_one,Function.comp_apply,L.pull_local,Embedding.pull,Ideal.mem_comap,hU']
  exact Ideal.mem_sup_right (hv z hz)
 have hc:=hh.normalized (ord:=fun _=>l) hx hu (fun _ _=>le_rfl) hU
 rw[←Finset.sum_mul,hh.total,one_mul] at hc
 exact(not_le_of_gt hl) (by exact_mod_cast hc)
theorem Tariff.lifts(h:Tariff B B.a B.b G s):(B.chart E).lifts G s:=
 B.lift (by rw[mul_comm];exact h.first) (by rw[mul_comm];exact h.second)
end
section
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
/- AtlasDewExpand71 -/
section
theorem stable_constants(f:L →ₐ[E] E)[Module.Finite E A][Module.Finite E B]
  (ha:1∈A)(h:∀x∈A, ∀y∈B,x*y∈A):
  finrank E B≤1:=by
 have hg:Function.Injective (f.toLinearMap.domRestrict B):=by
  apply(injective_iff_map_eq_zero _).mpr
  rintro ⟨x,hx⟩ hx₀
  change f x=0 at hx₀
  apply Subtype.ext
  change x=0
  by_contra hn
  let g:=LinearMap.mulLeft E x
  have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hn he
  have hl:A.map g≤A:=by
   rintro _ ⟨z,hz,rfl⟩
   change x*z∈A
   rw[mul_comm];exact h z hz x hx
  have he:=Submodule.eq_of_le_of_finrank_le hl
   (Submodule.equivMapOfInjective g hi A).finrank_eq.le
  obtain⟨u,_,hu⟩:=show(1:L)∈A.map g from he.symm ▸ ha
  change x*u=1 at hu
  have hh:=congrArg f hu
  rw[map_mul,hx₀,zero_mul,map_one] at hh
  exact zero_ne_one hh
 simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem rank_exchange(z:L)(hz:z≠0)[Module.Finite E A][Module.Finite E B]:
  finrank E ↥(A⊔B.map (LinearMap.mulLeft E z)) +
    finrank E ↥(B⊓A.comap (LinearMap.mulLeft E z))=finrank E A+finrank E B:=by
 let g:=LinearMap.mulLeft E z
 have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hz he
 have he:(B⊓A.comap g).map g=A⊓B.map g:=by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact⟨hy',_,hy,rfl⟩
  rintro ⟨hx,y,hy,rfl⟩
  exact⟨y,⟨hy,hx⟩,rfl⟩
 rw[(Submodule.equivMapOfInjective g hi (B⊓A.comap g)).finrank_eq,he,
  Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end
/- AtlasDewKemperman71 -/
section
theorem point_product(f:L →ₐ[E] E)[Module.Finite E D]
  [Module.Finite E A][Module.Finite E B](ha:(1:L)∈A)(hb:(1:L)∈B)
  (h:∀x∈A, ∀y∈B,x*y∈D):
  finrank E A+finrank E B≤finrank E D+1:=by
 generalize hn:finrank E B=n
 induction n using Nat.strong_induction_on generalizing A B with
 | ind n ih=>
  have ht:A≤D:=fun x hx=>by simpa only[mul_one] using h x hx 1 hb
  by_cases he:∀x∈A, ∀y∈B,x*y∈A
  · rw[←hn]
    exact Nat.add_le_add (Submodule.finrank_mono ht) (stable_constants f ha he)
  push Not at he
  obtain⟨z,hz,b,hb',hzb⟩:=he
  have hz':z≠0:=by rintro rfl;simp at hzb
  let g:=LinearMap.mulLeft E z
  let U:=A⊔B.map g
  let V:=B⊓A.comap g
  have hv:V≤B:=inf_le_left
  have hs:finrank E V<n:=by
   rw[←hn]
   by_contra! hh
   have hx:b∈V:=(Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
   exact hzb hx.2
  have hw:(1:L)∈U:=(show A≤U from le_sup_left) ha
  have hw':(1:L)∈V:=⟨hb,by change z*1∈A;simpa using hz⟩
  have hh (x) (hx:x∈U) (y) (hy:y∈V):x*y∈D:=by
   obtain⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
   change (p+z*q)*y∈D
   rw[add_mul,mul_right_comm z q y]
   exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
  have h₁:=ih _ hs hw hw' hh rfl
  have h₂:finrank E U+finrank E V=finrank E A+finrank E B:=rank_exchange z hz'
  omega
open MvPolynomial Koala73.Geometry Filter
variable{σ:Type} [Finite σ]{P:Ideal (MvPolynomial σ E)}{x:σ→E}
theorem curve_section(hp:P.IsPrime)(hx:x∈zeroLocus E P)(n m:ℕ):
  affineHilbertFunction P n+affineHilbertFunction P m≤affineHilbertFunction P (n+m)+1:=by
 let f:=Ideal.Quotient.liftₐ P (aeval x) (fun _ h=>hx _ h)
 have hu (q:ℕ):(1:MvPolynomial σ E ⧸ P)∈quotientDegreeLE P q:=
  mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
 change finrank E (quotientDegreeLE P n)+finrank E (quotientDegreeLE P m) ≤
  finrank E (quotientDegreeLE P (n+m))+1
 apply point_product f (hu n) (hu m)
 intro a ha b hb
 obtain⟨a,ha',rfl⟩:=mem_quotientDegreeLE.mp ha
 obtain⟨b,hb',rfl⟩:=mem_quotientDegreeLE.mp hb
 rw[←map_mul]
 exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem curve_section_bound(hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P)(n:ℕ):
  (affineHilbertFunction P n:ℚ)≤n*(affineHilbertPolynomial P).leadingCoeff+1:=by
 obtain⟨q,hq⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
 have h:(affineHilbertFunction P n:ℚ)+affineHilbertFunction P q ≤
   affineHilbertFunction P (n+q)+1:=by exact_mod_cast curve_section hp hx n q
 have hd':(affineHilbertPolynomial P).natDegree=1:=hd
 have he (m:ℕ) (hm:q≤ m):
   (affineHilbertFunction P m:ℚ) =
    (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0:=by
  rw[←hq m hm,Polynomial.leadingCoeff,hd']
  conv_lhs=>rhs;rw[Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
 rw[he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
 linarith only[h]
end
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:Rate}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
/- AtlasDewSections71 -/
section
open Module
theorem shrink_section(h:I≤P)
  (hc:affineHilbertFunction P n<affineHilbertFunction I n):
  ∃g:MvPolynomial (Fin 3) E,g∈P∧g∉I∧g.totalDegree≤n:=by
 let f:=((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
  (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
 exact fun hm=>hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem choose3(m:ℕ):
  (((m+3).choose 3:ℕ):ℚ)=((m:ℚ)+1)*(m+2)*(m+3)/6:=by
 have h:=congrArg (fun n:ℕ=>(n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
 norm_num[Nat.descFactorial,Nat.factorial] at h
 linarith only[h]
theorem section_low(hr:R≠0)(hb:R.totalDegree≤n):
  R.totalDegree*((n:ℚ)-R.totalDegree)^2/2≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 rw[affineHilbertFunction_span_singleton hr hb,Nat.card_fin,choose3,choose3,Nat.cast_sub hb]
 have hd:=Nat.cast_nonneg (α:=ℚ) R.totalDegree
 have hh:0≤(n:ℚ)-R.totalDegree:=sub_nonneg.mpr (by exact_mod_cast hb)
 linarith only[hd,mul_nonneg hd hh,mul_nonneg (sq_nonneg (R.totalDegree:ℚ)) hh,
  sq_nonneg (R.totalDegree:ℚ),pow_nonneg hd 3]
theorem auxiliary_section(hp:P.IsPrime)(hd:dim P=1)
  (hx:x∈zeroLocus E P)(hr:R≠0)(hm:R∈P)
  (hb:R.totalDegree≤n)
  (hn:(n:ℚ)*(affineHilbertPolynomial P).leadingCoeff+1 <
   R.totalDegree*((n:ℚ)-R.totalDegree)^2/2):
  ∃g:MvPolynomial (Fin 3) E,g∈P∧g∉Ideal.span {R}∧g.totalDegree≤n:=by
 apply shrink_section ((Ideal.span_singleton_le_iff_mem _).mpr hm)
 exact_mod_cast (curve_section_bound hp hd hx n).trans_lt (hn.trans_le (section_low hr hb))
end
/- AtlasDewWindow71 -/
section
structure SliceWindow(b v:ℕ) (e:ℚ) (n l s:ℕ):Prop where
 degree:b≤n
 room:(n:ℚ)*e+1<b*((n:ℚ)-b)^2/2
 order:(n:ℚ)*b<l*e
 cost:n≤ s*v
 budget:s+l≤75184
theorem section_window{e:ℚ}(hb:1≤b)(hb':b≤204)(hv:1≤v)(hv':v≤40)
  (he:1≤e)(he':e≤33000*v*b):
  ∃n l s:ℕ,SliceWindow b v e n l s:=by
 have hb₀:(1:ℚ)≤b:=by exact_mod_cast hb
 have hb₁:(b:ℚ)≤204:=by exact_mod_cast hb'
 have hv₀:(1:ℚ)≤v:=by exact_mod_cast hv
 have hv₁:(v:ℚ)≤40:=by exact_mod_cast hv'
 have hb₂:=Nat.cast_nonneg (α:=ℚ) b
 by_cases h:e≤10*b
 · refine⟨300,62000,300,⟨by omega,?_,?_,by omega,by decide⟩⟩<;>push_cast
   · have hh:96^2≤((300:ℚ)-b)^2:=sq_le_sq' (by linarith) (by linarith)
     linarith only[h,hb₀,mul_le_mul_of_nonneg_left hh hb₂]
   linarith only[he,hb₁]
 by_cases h':e≤500*b
 · refine⟨6800,681,6800,⟨by omega,?_,?_,by omega,by decide⟩⟩<;>push_cast
   · have hh:6500^2≤((6800:ℚ)-b)^2:=sq_le_sq' (by linarith) (by linarith)
     linarith only[h',hb₀,mul_le_mul_of_nonneg_left hh hb₂]
   linarith only[h,hb₀]
 refine⟨68000*v,5500,68000,⟨by omega,?_,?_,le_rfl,by decide⟩⟩<;>push_cast
 · have hh:(67700*(v:ℚ))^2≤(68000*(v:ℚ)-b)^2:=sq_le_sq' (by linarith) (by linarith)
   have hl:=one_le_mul_of_one_le_of_one_le hb₀ (one_le_pow₀ hv₀ (n:=2))
   linarith only[hl,mul_le_mul_of_nonneg_left hh hb₂,
    mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℚ) v)]
 linarith only[h',hb₀,mul_le_mul_of_nonneg_right hv₁ hb₂]
theorem curve_one[Infinite E](hp:P.IsPrime)(hd:dim P=1):
  1≤(affineHilbertPolynomial P).leadingCoeff:=by
 have h:=Atlas71.Multi.ordinary_deg (K:=E) P
 have h₀:=affineDegree_pos hp.ne_top
 rw[←h,Atlas71.Multi.deg,Atlas71.Multi.mixed] at h₀
 have h₁:(1:ℚ)≤affineDegree P:=by
  rw[←h,Atlas71.Multi.deg,Atlas71.Multi.mixed]
  have hh:(0:ℤ)<Atlas71.Multi.symbol P (List.replicate (dim P) (Atlas71.Multi.standard Coord E)):=
   by exact_mod_cast h₀
  exact_mod_cast (show(1:ℤ)≤Atlas71.Multi.symbol P (List.replicate (dim P) (Atlas71.Multi.standard Coord E)) by omega)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from hd] at h₁
 simpa using h₁
end
/- AtlasDewOrder71a -/
section
def plain(E:Type)[Field E]:Embedding E (Fin 3) (Fin 3):=
 ⟨AlgHom.id E _,id,fun _=>rfl⟩
theorem plain_coeff(hd:dim P=m):
  coeff (plain E) P m=(affineHilbertPolynomial P).leadingCoeff:=by
 have hh:(plain E).pull P=P:=by ext;rfl
 rw[coeff,hh,Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=m from hd]
theorem tangent_by_cut[CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=1)(hm:R∈P)
  (hr:Prime R)(hs:dim (Ideal.span {R})=2)
  (hg:G∉Ideal.span {R})(he:G.totalDegree≤n)
  (ho:(n:ℚ)*R.totalDegree<l*(affineHilbertPolynomial P).leadingCoeff)
  (hl:l<2130706433)
  (ht:Still ((scalarMotion d R).differential d) P l G):
  Tangent ((scalarMotion d R).differential d) P:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have h₁:Tangent ((scalarMotion d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _)
 have h₂:(Ideal.span {R}⊔Ideal.span {G}) ≤
   Still.ideal ((scalarMotion d R).differential d) P l:=
  sup_le (fun _ hx=>h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr hm) hx l)
   ((Ideal.span_singleton_le_iff_mem _).mpr ht)
 have h₃:dim (Ideal.span {R}⊔Ideal.span {G})≤1:=
  (cut_drop hi hg).trans_eq (by rw[hs])
 apply Tangent.of_budget (B:=plain E) hp hl h₃ h₂
 have ha:(plain E).lifts G n:=⟨G,he,rfl⟩
 refine(coeff_allowed hi hs hg (lift_allowed ha)).trans_lt ?_
 have hh:=affineDegree_span_singleton hr.ne_zero
 rw[affineDegree,show(affineHilbertPolynomial (Ideal.span {R})).natDegree=2 from hs] at hh
 rw[plain_coeff hs,plain_coeff hd]
 norm_num[Nat.factorial] at hh ⊢
 rw[mul_assoc,hh]
 exact ho
end
/- AtlasDewPlan71 -/
section
structure Duty(B:Box (Fin 3)) (d:Derivation ℤ E E) (R:MvPolynomial (Fin 3) E)
  (v:ℕ):Prop where
 total:B.S=fun _=>1
 index:B.T=Fin.val
 height:B.b=2*v
 cap:2*v≤B.a
 pos:1≤v
 upper:v≤40
 degree:1≤R.totalDegree
 small:R.totalDegree≤204
 prime:Prime R
 dim_eq:dim (Ideal.span {R})=2
 ordinary:(scalarMotion d R).Small B.S B.a
 speed:(scalarMotion d R).Small B.T B.b
 area:2*coeff (B.chart E) (Ideal.span {R}) 2≤6*R.totalDegree*(v:ℚ)^2
structure Trial(B:Box (Fin 3)) (d:Derivation ℤ E E) (R:MvPolynomial (Fin 3) E)
  (v:ℕ)(P:Ideal (MvPolynomial (Fin 3) E))(T:Finset K)
  (j:K→Fin 3→E)(a:ℕ):Prop extends Active P T j 0 where
 duty:Duty B d R v
 mem:R∈P
 inj:Set.InjOn j (T:Set K)
 allowed:75184≤a
 regular:∀z∈T,(scalarMotion d R).Regular d (j z)
 excess:¬ Cap (load P T j (fun _=>1)) 1 (a*coeff (B.chart E) P 1)
theorem Duty.grow(q:Duty B d R v)(hd:dim P=m):
  (affineHilbertPolynomial P).leadingCoeff*(v:ℚ)^m≤coeff (B.chart E) P m:=by
 apply Box.grow_coeff q.pos _ _ hd
 · intro i;rw[q.total,mul_one];have:=q.cap;omega
 · intro i;rw[q.index,q.height,mul_comm];exact Nat.mul_le_mul_right v (by omega)
theorem Duty.fits(q:Duty B d R v)(hg:G.totalDegree≤ s*v):
  Tariff B B.a B.b G s:=by
 constructor
 · rw[q.total]
   apply WeightCap.of_total
   exact hg.trans (Nat.mul_le_mul_left s (by have:=q.cap;omega))
 · rw[q.index,q.height]
   refine(weight_ordinary (W:=Fin.val) (k:=2) (fun i=>by omega) G).mono ?_
   rw[mul_comm 2,←mul_assoc]
   exact Nat.mul_le_mul_right _ hg
theorem Duty.step(q:Duty B d R v)(h:Tariff B B.a B.b G s):
  Tariff B B.a B.b ((scalarMotion d R).differential d G) (s+1):=
 ⟨q.ordinary.growth h.first,q.speed.growth h.second⟩
end
/- AtlasDewConstraint71 -/
section
theorem Trial.still(h:Trial B d R v P T j a)(hg:Tariff B B.a B.b G s)
  (hv:∀z∈T,G∈thick (j z) w)(hn:s+n≤a*w):
  Still ((scalarMotion d R).differential d) P n G:=by
 intro i hi
 have hu:Tariff B B.a B.b (((scalarMotion d R).differential d)^[i] G) (s+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>
   rw[Function.iterate_succ_apply']
   exact h.duty.step ih
 apply curve_forced h.prime h.dimension h.inj h.excess hu.lifts (by omega:s+i<a*w)
 intro z hz
 exact(Tangent.thickened (h.regular z hz).velocity w).still (hv z hz) n i hi
theorem Trial.aux[CharP E 2130706433][Infinite E](h:Trial B d R v P T j a)
  (he:(affineHilbertPolynomial P).leadingCoeff≤33000*v*R.totalDegree):
  Tangent ((scalarMotion d R).differential d) P:=by
 have q:=h.duty
 obtain⟨n,l,s,hq⟩:=section_window q.degree q.small q.pos q.upper (curve_one h.prime h.dimension) he
 obtain⟨z,hz⟩:=card_pos.mp (Nat.zero_lt_of_lt h.two)
 obtain⟨g,hg,hg',hd⟩:=auxiliary_section h.prime h.dimension (h.data z hz) q.prime.ne_zero
  h.mem hq.degree hq.room
 have hv (z:K) (hz:z∈T):g∈thick (j z) 1:=
  thick_one.mpr (h.data z hz _ hg)
 have hu:=h.still (q.fits (hd.trans hq.cost)) hv
  (n:=l) (by rw[mul_one];exact hq.budget.trans h.allowed)
 exact tangent_by_cut h.prime h.dimension h.mem q.prime q.dim_eq hg' hd hq.order
  (by have:=hq.budget;omega) hu
theorem Trial.large[CharP E 2130706433](h:Trial B d R v P T j a)
  (he:33000*v*R.totalDegree<(affineHilbertPolynomial P).leadingCoeff)
  (hg:Tariff B B.a B.b G s)(hx:G∉Ideal.span {R})(hs:s≤1761564840)
  (ht:Still ((scalarMotion d R).differential d) P 330000 G):
  Tangent ((scalarMotion d R).differential d) P:=by
 have q:=h.duty
 have hi:=Ideal.isPrime_span_singleton_of_prime q.prime
 have h₁:Tangent ((scalarMotion d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _)
 have h₂:(Ideal.span {R}⊔Ideal.span {G}) ≤
   Still.ideal ((scalarMotion d R).differential d) P 330000:=
  sup_le (fun _ hh=>h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) hh _)
   ((Ideal.span_singleton_le_iff_mem _).mpr ht)
 have h₃:dim (Ideal.span {R}⊔Ideal.span {G})≤1:=
  (cut_drop hi hx).trans_eq (by rw[q.dim_eq])
 apply Tangent.of_budget (B:=B.chart E) h.prime (by decide:330000<2130706433) h₃ h₂
 refine(coeff_allowed hi q.dim_eq hx (lift_allowed hg.lifts)).trans_lt ?_
 have h₄:=q.grow h.dimension
 have h₅:=mul_lt_mul_of_pos_right he (by exact_mod_cast q.pos:(0:ℚ)<v)
 have h₆:=mul_le_mul (by exact_mod_cast hs:(s:ℚ)≤1761564840) q.area
  (mul_nonneg (by norm_num) (coeff_nonneg q.dim_eq.le)) (by norm_num)
 push_cast
 norm_num only[pow_one] at h₄
 linarith only[h₄,h₅,h₆,mul_nonneg (Nat.cast_nonneg (α:=ℚ) R.totalDegree) (sq_nonneg (v:ℚ))]
end
/- AtlasDewCalibrate71 -/
section
def width(f:Family):Rate:=⟨min (2*f.gap) 41970⟩
def precision:ℕ:=1100000
def Window(f:Family)(a:ℕ):=
 (f.gap=19030∧a=76142) ∨
 (f.gap=19223∧a=76914) ∨
 (f.gap=21105∧a=84443)
theorem Window.allow(q:Window f a):75184≤a:=by rcases q with h|h|h<;>omega
theorem width_order(b:f.Basis):b.d<(width f).x:=by
 have:=b.range
 have:=f.low
 have hi:=f.high
 simp only[width]
 omega
theorem Window.slack(q:Window f a)(b:f.Basis):
  (width f).wt b.d+330000≤a*((width f).x-f.gap):=by
 rcases q with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩<;>norm_num[Rate.wt,width,h]<;>omega
theorem width_max(b:f.Basis):(width f).wt b.d≤1761564840:=by
 have hx:(width f).x≤41970:=by have:=f.high;simp only[width];omega
 have hh:=Nat.mul_le_mul hx hx
 unfold Rate.wt
 omega
theorem width_valid(b:f.Basis):(width f).Valid b.d:=by
 have hx:(width f).x≤41970:=by have:=f.high;simp only[width];omega
 have hd:=b.range.trans f.high
 exact⟨hd,hx,by have:=width_max b;omega⟩
theorem width_length(f:Family):2*(width f).x+1000000≤precision:=by
 simp only[precision,width]
 have:=f.high
 omega
def testDet(b:f.Basis)(d:Derivation ℤ E E)(R:MvPolynomial (Fin 3) E)(ι:K →+* E)
  (u:E):=(scalarMotion d R).check d b ι u precision (width f).x
theorem Duty.witness_tariff(q:Duty B d R v)(b:f.Basis)(ι:K →+* E)(u:E):
  Tariff B B.a B.b (testDet b d R ι u) ((width f).wt b.d):=by
 have hn:2*(width f).x≤precision:=by have:=width_length f;omega
 exact⟨q.ordinary.check _ _ _ _ (width_order b).le hn,
  q.speed.check _ _ _ _ (width_order b).le hn⟩
theorem witness_order(b:f.Basis)(hj:JetData f ι u d j T 2 precision)
  (hr:∀z∈T,(scalarMotion d R).Regular d (j z)):
  ∀z∈T,testDet b d R ι u∈thick (j z) ((width f).x-f.gap):=by
 apply hj.check hr rfl b rfl
 · have:=f.high;simp only[width];omega
 have:=width_length f;omega
theorem Trial.invariant[CharP E 2130706433][Infinite E]
  (h:Trial B d R v P T j a)(w:Window f a)(b:f.Basis)
  (hj:JetData f ι u d j T 2 precision)(hn:testDet b d R ι u∉Ideal.span {R}):
  testDet b d R ι u∈P∧Tangent ((scalarMotion d R).differential d) P:=by
 have ht:=h.duty.witness_tariff b ι u
 have hs:=h.still ht (witness_order b hj h.regular) (w.slack b)
 refine⟨hs 0 (by decide),?_⟩
 rcases le_or_gt (affineHilbertPolynomial P).leadingCoeff (33000*v*R.totalDegree) with he|he
 · exact h.aux he
 exact h.large he ht hn (width_max b) hs
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
variable[CharP E 2130706433]
/- AtlasDewPacket71 -/
section
structure RegularPacket(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(j:K→Fin 3→E)(ι:K →+* E)(d:Derivation ℤ E E)
  (R:MvPolynomial (Fin 3) E)(T:Finset K):Prop where
 jets:JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 precision
 regular:∀z∈T,(scalarMotion d R).Regular d (j z)
 sites:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 lift:∃κ₀:K →+* k,ι=(lifted E).comp κ₀
 natural:NaturalDeriv k d
 short:ShortEq k R
theorem RegularPacket.sub(p:RegularPacket k f j ι d R T)(hs:S⊆T):
  RegularPacket k f j ι d R S:=
 ⟨p.jets.sub hs le_rfl,fun z hz=>p.regular z (hs hz),fun z hz=>p.sites z (hs hz),
  p.lift,p.natural,p.short⟩
theorem RegularPacket.rank(p:RegularPacket k f j ι d R T)(q:Duty B d R v)
  (h:Active P T j m)(hm:R∈P)
  (ht:Tangent ((scalarMotion d R).differential d) P)(b:f.Basis)
  (hs:testDet b d R ι (ν Polynomial.X)∈P)
  (hc:ChartBound k P (testDet b d R ι (ν Polynomial.X)) m):
  Cap (load P T j (fun _=>1)) (m+1)
   (closedScale m v*(affineHilbertPolynomial P).leadingCoeff):=by
 obtain⟨κ₀,hι⟩:=p.lift
 have hh:∀i:ℕ,i+1<2130706433→(i+1:E)≠0:=by
  intro i hi
  rw[←Nat.cast_add_one]
  exact fun he=>Nat.not_dvd_of_pos_of_lt (by omega) hi ((CharP.cast_eq_zero_iff _ _ _).mp he)
 have hw:=q.speed
 rw[q.index,q.height] at hw
 exact h.closed p.jets p.regular ht hs (width_order b) hι p.natural hh (width_valid b) (show(width f).x≤2*f.gap from min_le_left ..)
  (width_length f) (by decide) q.pos hw hm p.short hc
theorem RegularPacket.transverse(p:RegularPacket k f j ι d R T)
  (w:Window f a)(b:f.Basis)
  (hn:testDet b d R ι (ν Polynomial.X)∉Ideal.span {R})(h:Trial B d R v P T j a):False:=by
 obtain⟨hm,ht⟩:=h.invariant w b p.jets hn
 have hc:=p.rank h.duty h.toActive h.mem ht b hm
  (chart_two h.mem p.short h.duty.prime hn hm (.inr rfl))
 apply h.excess
 refine cap_mono hc (fun _=>le_rfl) ?_
 have hg:=h.duty.grow h.dimension
 have hv:1≤(v:ℚ):=by exact_mod_cast h.duty.pos
 have hp:=curve_one h.prime h.dimension
 have ha:(75184:ℚ)≤a:=by exact_mod_cast h.allowed
 have h₁:=mul_le_mul_of_nonneg_left hv (zero_le_one.trans hp)
 change (45:ℚ)*_≤_
 rw[show(0:ℕ)+1=1 from rfl,pow_one] at hg
 linarith only[h₁,hp,hg,mul_le_mul_of_nonneg_right ha
  (coeff_nonneg (B:=B.chart E) (show dim P≤1 from h.dimension.le))]
end
/- AtlasDewSurfaceRate71 -/
section
theorem RegularPacket.curve_cap(p:RegularPacket k f j ι d R T)(q:Duty B d R v)
  (w:Window f a)(b:f.Basis)
  (hn:testDet b d R ι (ν Polynomial.X)∉Ideal.span {R}):
  RateCap (B.chart E) (Ideal.span {R}) T j (fun _=>1) 1 ((a:ℚ)/(1:ℕ)):=by
 intro P hP hp hd
 rw[←load_incident P T j _,Nat.cast_one,div_one]
 have ha:=w.allow
 by_cases h₂:(incident P T j).card≤1
 · exact load_unit hd (by exact_mod_cast (show(incident P T j).card≤a by omega))
 by_contra ht
 have p':=p.sub (incident_sub (P:=P) (u:=j))
 exact p'.transverse w b hn ⟨⟨hp,hd,by decide,fun _ hz=>(mem_incident.mp hz).2,
  by omega⟩,q,hP (Ideal.mem_span_singleton_self _),p'.jets.inj,ha,p'.regular,ht⟩
theorem RegularPacket.surface_cap(p:RegularPacket k f j ι d R T)(q:Duty B d R v)
  (w:Window f a)(b:f.Basis):
  Cap (load (Ideal.span {R}) T j (fun _=>1)) 2
   ((a:ℚ)*(a+1)*coeff (B.chart E) (Ideal.span {R}) 2):=by
 have ha:=w.allow
 have ha':(75184:ℚ)≤a:=by exact_mod_cast ha
 have ha₂:(120000000:ℚ)≤(a:ℚ)*(a+1):=by nlinarith
 have hp:=Ideal.isPrime_span_singleton_of_prime q.prime
 by_cases hn:testDet b d R ι (ν Polynomial.X)∈Ideal.span {R}
 · by_cases hc:T.card≤1
   · exact load_unit q.dim_eq (le_trans (show(T.card:ℚ)≤1 by exact_mod_cast hc) (by linarith only[ha₂]))
   have h:Active (Ideal.span {R}) T j 1:=⟨hp,q.dim_eq,by decide,p.sites,by omega⟩
   have hm:=Ideal.mem_span_singleton_self R
   have hr:=p.rank q h hm (Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _))
    b hn (chart_three hm p.short q.prime.ne_zero)
   refine cap_mono hr (fun _=>le_rfl) ?_
   have hg:=q.grow q.dim_eq
   have hv:1≤(v:ℚ):=by exact_mod_cast q.pos
   have hp':0≤(affineHilbertPolynomial (Ideal.span {R})).leadingCoeff:=
    (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top).le
   have h₀:=mul_le_mul_of_nonneg_left (show(v:ℚ)≤(v:ℚ)^2 by nlinarith) hp'
   change (120000000:ℚ)*(v:ℚ)*_≤_
   linarith only[h₀,hg,mul_le_mul_of_nonneg_right ha₂
    (coeff_nonneg (B:=B.chart E) q.dim_eq.le)]
 · simpa only[Nat.cast_one,div_one] using (p.curve_cap q w b hn).surface
    (by omega) (by decide) _ le_rfl hp q.dim_eq
theorem RegularPacket.count(p:RegularPacket k f j ι d R T)(q:Duty B d R v)
  (w:Window f a)(b:f.Basis):
  (T.card:ℚ)≤(a:ℚ)*(a+1)*(2*coeff (B.chart E) (Ideal.span {R}) 2):=by
 have hc:=Aster71.cap_points (d:=2) (by simp) p.sites (p.surface_cap q w b)
 norm_num[Nat.factorial] at hc
 linarith only[hc]
end
end
section
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
/- AtlasDewTile71 -/
section
theorem ordinary_sum(x:Fin 3 →₀ ℕ):
  Finsupp.weight (fun _=>(1:ℕ)) x=jetF threeSlots x:=by
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_three]
 change x 0•(1:ℕ)+x 1•(1:ℕ)+x 2•(1:ℕ)=x 0+x 1+x 2
 simp
theorem index_sum(x:Fin 3 →₀ ℕ):
  Finsupp.weight Fin.val x=idxF threeSlots x:=by
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_three]
 change x 0•(0:ℕ)+x 1•(1:ℕ)+x 2•(2:ℕ)=x 1+2*x 2
 simp[mul_comm]
def wedge(E:Type)[Field E](s v:ℕ):=boxSpace threeSlots E (2*s) (2*v) zeroS
theorem inside_iff(hs:v≤ s)(n:ℕ)(x:Fin 3 →₀ ℕ):
  inside (fun _=>1) Fin.val (2*s) (2*v) n x↔x∈n•box threeSlots (2*s) (2*v) zeroS:=by
 rw[inside,ordinary_sum,index_sum,box_powers threeSlots (by omega:2*v≤2*s),
  mul_comm (2*s),mul_comm (2*v),mul_left_comm n 2 v]
 exact⟨fun h=>⟨h.1,h.2,fun i=>Fin.elim0 i⟩,fun h=>⟨h.1,h.2.1⟩⟩
def double(hv:1≤v)(hs:v≤ s):Box (Fin 3) where
 S:=fun _=>1
 T:=Fin.val
 a:=2*s
 b:=2*v
 positive:=fun _=>le_rfl
 first:=fun _=>by omega
 second:=fun i=>by omega
 split:=by
  intro n x h
  rw[inside_iff hs,succ_nsmul,Set.mem_add] at h
  obtain⟨u,hu,t,ht,rfl⟩:=h
  exact⟨u,t,rfl,(inside_iff hs _ _).mpr hu,(inside_iff hs _ _).mpr (by rwa[one_nsmul])⟩
theorem wedge_var(hv:1≤v)(hs:v≤ s)(i:(double hv hs).Exps 1):
  ((double hv hs).chart E).tile (MvPolynomial.X i)∈wedge E s v:=by
 rw[Box.tile_var,wedge,boxSpace,mem_restrictSupport_iff]
 have h:=(inside_iff hs 1 i.val).mp i.property
 rw[one_nsmul] at h
 intro y hy
 rwa[Finset.mem_singleton.mp (support_monomial_subset hy)]
theorem tile_map{σ τ:Type}(M:Submodule E (MvPolynomial σ E))
  (π:MvPolynomial τ E →ₐ[E] MvPolynomial σ E)
  (hu:(1:MvPolynomial σ E)∈M)(hx:∀i,π (MvPolynomial.X i)∈M)
  {p:MvPolynomial τ E}(hp:p.totalDegree≤n):π p∈M^n:=by
 have h (d:τ →₀ ℕ) (a:E) (hd:d.degree≤n):
   π (monomial d a)∈M^n:=by
  have hc:π (C a)∈M^0:=by
   rw[pow_zero]
   exact Submodule.mem_one.mpr ⟨a,(π.commutes a).symm⟩
  clear hp
  induction n generalizing d with
  | zero=>
   rw[(Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd),monomial_zero']
   exact hc
  | succ n ih=>
   by_cases he:d=0
   · rw[he,monomial_zero']
     exact power_inc hu (Nat.zero_le _) hc
   obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr he
   have hl:Finsupp.single i 1≤d:=Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
   have hg:=congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
   rw[map_add,Finsupp.degree_single] at hg
   have hm:=Submodule.mul_mem_mul (ih (d-Finsupp.single i 1) (by omega)) (hx i)
   rw[pow_succ]
   rw[←map_mul,MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] at hm
   exact hm
 conv_rhs=>rw[as_sum p,map_sum]
 exact Submodule.sum_mem _ fun u hu=>h u _ (Finset.sup_le_iff.mp hp u hu)
theorem wedge_lift(hv:1≤v)(hs:v≤ s)(h:R∈(wedge E s v)^n):
  ((double hv hs).chart E).lifts R n:=by
 have hi:=box_pow threeSlots h
 rw[boxSpace,mem_restrictSupport_iff] at hi
 apply Box.lift
 · intro x hx
   change Finsupp.weight (fun _=>(1:ℕ)) x≤(2*s)*n
   rw[ordinary_sum,mul_comm]
   exact(hi hx).1
 intro x hx
 change Finsupp.weight Fin.val x≤(2*v)*n
 rw[index_sum,mul_comm]
 exact(hi hx).2.1
end
/- AtlasDewWedge71 -/
section
theorem wedge_rank(hv:1≤v)(hs:v≤ s)(P:Ideal (MvPolynomial Coord E))(n:ℕ):
  (affineHilbertFunction (((double hv hs).chart E).pull P) n:ℤ) =
  col P ((wedge E s v)^n):=by
 let G:=(double hv hs).chart E
 let L:=(G.factor P).toLinearMap.domRestrict (quotientDegreeLE (G.pull P) n)
 have hi:Function.Injective L:=
  fun _ _ h=>Subtype.ext ((G.factor_bij P).1 h)
 have he:LinearMap.range L=((wedge E s v)^n).map (Ideal.Quotient.mkₐ E P).toLinearMap:=by
  ext x
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hx
    exact⟨G.tile p,tile_map _ _ (box_one threeSlots) (wedge_var hv hs) hp,rfl⟩
  rintro ⟨p,hp,rfl⟩
  obtain⟨Q,hQ,he⟩:=wedge_lift hv hs hp
  refine⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,?_⟩
  change Ideal.Quotient.mk P (((double hv hs).chart E).tile Q)=_
  rw[he]
  rfl
 rw[Atlas71.Multi.col,←he,LinearMap.finrank_range_of_inj hi]
 rfl
theorem wedge_good(E:Type)[Field E](s v:ℕ):Good (wedge E s v):=
 box_good ..
theorem wedge_ample(hv:1≤v)(hs:v≤ s):Ample (wedge E s v):=
 ample_coords (box_one threeSlots)
  (box_X threeSlots (fun i=>Fin.elim0 i) (by omega) (by omega))
theorem wedge_degree[Infinite E](hv:1≤v)(hs:v≤ s)(hd:dim P≤2):
  mixed P [wedge E s v,wedge E s v] =
   2*coeff ((double hv hs).chart E) P 2:=by
 have hh:=pure_symbol P (wedge_good E s v) (wedge_ample hv hs) hd
 let G:=(double hv hs).chart E
 have hx:(affineHilbertPolynomial (G.pull P)).natDegree≤2:=(G.dimension P).trans_le hd
 have h:∀ᶠ m:ℕ in Filter.atTop,(affineHilbertPolynomial (G.pull P)).eval (m:ℚ) =
   ((col P ((wedge E s v)^m):ℤ):ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial (G.pull P)] with m hm
  rw[hm,←wedge_rank hv hs,Int.cast_natCast]
 have ht:=coeff_agree hx h hh
 rw[show Nat.factorial 2=2 from rfl,Nat.cast_ofNat] at ht
 exact ht
end
/- AtlasDewVolume71 -/
section
section Area
variable[Infinite E]{d:ℕ}{f:MvPolynomial (Fin 3) E}
local notation "botD" => (⊥ : Ideal (MvPolynomial (Fin 3) E))
theorem wedge_volume(hw:1≤w)(hd:w≤d):
  mixed botD [wedge E d w,wedge E d w,wedge E d w]=6*(w:ℚ)^2*(2*d-w):=by
 have hx:dim botD≤3:=by simp
 have hh:=pure_symbol botD (wedge_good E d w) (wedge_ample hw hd) hx
 have hv:=(VolumeLaw.box (D:=2*d) (m:=w) zeroS (fun i=>Fin.elim0 i)
  (by omega) (by omega)).lead
 simp only[Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
 have he:(fun i=>col botD ((wedge E d w)^i)) =
   fun i:ℕ=>(((i*(w)+1)^2*(i*(2*d-w)+1):ℕ):ℤ):=by
  funext i
  have:=((wedge_good E d w).pow i).2
  rw[col_bot,wedge,boxSpace_rank threeSlots E (m:=w) (by omega)]
  simp
 rw[he] at hh
 change (symbol botD (List.replicate 3 (wedge E d w)):ℚ)=_
 rw[←hv.unique hh,Int.cast_natCast]
 norm_num[Nat.cast_sub (show w≤2*d by omega),Nat.factorial]
 ring
theorem wedge_cut(hw:1≤w)(hd:w≤d)(hf:f≠0)
  (he:f∈boxSpace threeSlots E d w zeroS):
  mixed (Ideal.span {f}) [wedge E d w,wedge E d w]≤3*(w:ℚ)^2*(2*d-w):=by
 have hx:dim botD≤2+1:=by simp
 have hd':2*w≤2*d:=by omega
 have hs:=box_sharp threeSlots hd' zeroS hf
 change Sharp (wedge E d w) _ _ at hs
 have hq:=hs.symbol (wedge_ample hw hd) (wedge_good E d w) (envelope_good threeSlots f) hx
 have hu:(envelope threeSlots f)^2≤wedge E d w:=by
  rw[wedge]
  intro u h
  exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 2 h)
 have hl:=ProperList.replicate (wedge_good E d w) 2
 have hm:=mixed_mono hl hx ((envelope_good threeSlots f).pow 2) (wedge_good E d w) hu
 rw[mixed_pow hl hx (envelope_good threeSlots f) 2] at hm
 have ha:=wedge_volume (E:=E) hw hd
 change mixed botD (List.replicate 3 (wedge E d w))=_ at ha
 change _≤ mixed botD (List.replicate 3 (wedge E d w)) at hm
 rw[ha,mixed,hq] at hm
 change (symbol (Ideal.span {f}) (List.replicate 2 (wedge E d w)):ℚ)≤_
 norm_num only[Nat.cast_ofNat] at hm
 linarith only[hm]
end Area
end
/- AtlasDewCharge71 -/
section
theorem total_equal(R:MvPolynomial (Fin 3) E):
  wt (jetF threeSlots) R=R.totalDegree:=by
 unfold wt MvPolynomial.totalDegree
 apply Finset.sup_congr rfl
 intro x _
 rw[←ordinary_sum]
 rw[Finsupp.weight_eq_sum,Finsupp.sum_fintype _ _ (fun _=>rfl)]
 simp
theorem full_area[Infinite E](hp:Prime R)(hv:1≤v)
  (hw:WeightCap Fin.val v R):
  2*coeff ((double hv (le_max_right R.totalDegree v)).chart E) (Ideal.span {R}) 2 ≤
   3*(v:ℚ)^2*(2*max (R.totalDegree:ℚ) v-v):=by
 have hd:=prime_first (Ideal.isPrime_span_singleton_of_prime hp)
  hp.ne_zero (Ideal.mem_span_singleton_self R)
 rw[←wedge_degree hv (le_max_right ..) hd,←Nat.cast_max]
 apply wedge_cut hv (le_max_right ..) hp.ne_zero
 rw[box_mem,total_equal]
 exact⟨le_max_left ..,Finset.sup_le fun x hx=>by rw[←index_sum];exact hw _ hx,
  fun i=>Fin.elim0 i⟩
theorem double_duty[Infinite E](hp:Prime R)(hv:1≤v)(hc:v≤40)
  (hw:WeightCap Fin.val v R)(ht:1≤R.totalDegree)
  (hm:R.totalDegree≤204)(hl:v≤2*R.totalDegree):
  Duty (double hv (le_max_right R.totalDegree v)) d R v:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
  (Ideal.isPrime_span_singleton_of_prime hp).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 refine⟨rfl,rfl,rfl,Nat.mul_le_mul_left _ (le_max_right ..),hv,hc,ht,hm,hp,Nat.succ.inj hd,
  ?_,?_,(full_area hp hv hw).trans ?_⟩
 · exact Implicit.small _ _ _ _ _ (after_one 2) (WeightCap.of_total (le_refl R.totalDegree))
    (by change 1≤2*max R.totalDegree v;omega)
    (by change 2*(R.totalDegree-1)+0≤2*max R.totalDegree v;omega)
 · exact Implicit.small _ _ _ _ _ (after_index 2) hw (Nat.zero_le _)
    (by change 2*(v-2)+1≤2*v;omega)
 have hx:2*max (R.totalDegree:ℚ) v-v≤2*R.totalDegree:=by
  have hq:(v:ℚ)≤2*R.totalDegree:=by exact_mod_cast hl
  rcases le_total (R.totalDegree:ℚ) v with h|h
  · rw[max_eq_right h];linarith
  rw[max_eq_left h];linarith
 linarith only[mul_le_mul_of_nonneg_left hx (sq_nonneg (v:ℚ))]
end
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
variable[CharP E 2130706433]
/- AtlasDewBill71 -/
section
open Iris71 Iris71.Geo Iris71.Dual
theorem RegularPacket.bill(p:RegularPacket k f j ι d R T)(w:Window f a)
  (hp:Prime R)(hv:1≤v)(hc:v≤40)(hw:WeightCap Fin.val v R)
  (ht:1≤R.totalDegree)(hm:R.totalDegree≤204)(hl:v≤2*R.totalDegree)
  (hi:Iris71.Link.jet θ R.totalDegree v≤c):
  (T.card:ℚ)≤(a:ℚ)*(a+1)*(4*c^3/V^2):=by
 obtain⟨b⟩:=f.basis
 have hh:=p.count (double_duty hp hv hc hw ht hm hl) w b
 refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 have h:=Ruling.stage_arithmetic ⟨by positivity,by exact_mod_cast hl⟩ hi
 rw[show(16:ℚ)*c^3/V^2=4*(4*c^3/V^2) by ring] at h
 linarith only[full_area hp hv hw,h]
end
/- AtlasDewDecode71 -/
section
open ProximityPrize.Benchmark
def pulse(P:Polynomial k)(i:Coord):=Polynomial.derivative^[i.val] P
def fieldJet(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (f:Family)(z:K)(i:Coord):=algebraMap (Polynomial k) E (pulse ((f.g z).map ρ) i)
theorem field_aligned(ρ:K →+* k)(hd:NaturalDeriv k d)(f:Family)(z:K):
  Aligned d (fieldJet E ρ f z) 2:=by
 intro i hi
 rw[fieldJet,hd]
 exact congrArg ν (Function.iterate_succ_apply' Polynomial.derivative _ _).symm
theorem sample_init(ρ:K →+* k)(f:Family)(z:K):
  fieldJet E ρ f z 0 =
   (translate ((lifted E).comp ρ) (ν Polynomial.X) (f.g z)).coeff 0:=by
 rw[translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
 rfl
theorem sample_inj(ρ:K →+* k)(f:Family):
  Set.InjOn (fun z=>fieldJet E ρ f z 0) (f.labels:Set K):=by
 intro x hx y hy he
 exact f.inj hx hy
  (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem sample_fresh(ρ:K →+* k)(i:Koala73.Protocol.I):
  nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i≠0:=by
 intro he
 exact Polynomial.X_ne_C (ρ (P1.node i))
  (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
theorem sample_char(n:ℕ)(hn:n+1<precision):(n+1:E)≠0:=by
 rw[←Nat.cast_add_one]
 exact fun he=>Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n)
  (hn.trans (by decide:precision<2130706433)) ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem sample_data(ρ:K →+* k)(hd:NaturalDeriv k d)(f:Family):
  JetData f ((lifted E).comp ρ) (ν Polynomial.X) d (fieldJet E ρ f)
   f.labels 2 precision:=
 ⟨fun c=>hd.constant (ρ c),hd.var,sample_char (E:=E),sample_fresh (E:=E) ρ,Subset.rfl,
  sample_inj ρ f,fun z _=>sample_init ρ f z,fun z _=>field_aligned ρ hd f z⟩
theorem regular_make(ρ:K →+* k)(hd:NaturalDeriv k d)(f:Family)(hs:T⊆f.labels)
  (hh:ShortEq k R)(hz:∀z∈T,eval (fieldJet E ρ f z) R=0)
  (he:∀z∈T,eval (fieldJet E ρ f z) (pderiv 2 R)≠0):
  RegularPacket k f (fieldJet E ρ f) ((lifted E).comp ρ) d R T:=by
 refine⟨(sample_data ρ hd f).sub hs le_rfl,
  fun z h=>(field_aligned ρ hd f z).full_regular (hz z h) (he z h),?_,⟨ρ,rfl⟩,hd,hh⟩
 intro z h p hp
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
 rw[aeval_eq_eval,map_mul,hz z h,zero_mul]
end
end
end
end Dew71
end
end
/- AtlasDewLocalize71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71.Raw
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den(k:Type) [Field k]:=
 (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem base_inj:Function.Injective toE:=
 MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem base_ne(h:H≠0):toE H≠0:=(map_ne_zero_iff _ base_inj).mpr h
theorem base_support(H:MvPolynomial Coord (Polynomial k)):
  (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem base_degree(H:MvPolynomial Coord (Polynomial k)):
  (toE H).totalDegree=H.totalDegree:=by rw[totalDegree,totalDegree,base_support]
theorem disjoint(h:0<H.totalDegree):
  Disjoint (den k:Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,rfl⟩ hh
 have hn:MvPolynomial.C p≠(0:MvPolynomial Coord (Polynomial k)):=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
 obtain⟨F,hF⟩:=Ideal.mem_span_singleton.mp hh
 have h':H*F≠0:=hF ▸ hn
 have he:=congrArg MvPolynomial.totalDegree hF
 rw[totalDegree_C,totalDegree_mul_of_isDomain
  (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
 omega
theorem local_prime(h:Prime H)(hd:0<H.totalDegree):Prime (toE H):=by
 have hp:=IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
 exact(Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp
def flip:MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k):=
 eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=>Polynomial.C (MvPolynomial.X i))
theorem flip_C(p:Polynomial k):
  flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
 eval₂Hom_C ..
theorem flip_X(i:Coord):
  flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
   Polynomial.C (MvPolynomial.X i):=
 by rw[flip,MvPolynomial.eval₂Hom_X']
theorem flip_coeff(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
 induction F using MvPolynomial.induction_on generalizing a with
 | C p=>
  rw[flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
  split<;>simp
 | add F G ih ih'=>
  rw[map_add,Polynomial.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,ih',
   AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
 | mul_X F i ih=>
  rw[map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
  split<;>simp[ih]
theorem flip_ne(h:H≠0):flip H≠0:=by
 intro he
 apply h
 ext a n
 rw[←flip_coeff,he]
 simp
theorem flip_bound:(flip H).natDegree≤n↔ ∀a,(H.coeff a).natDegree≤n:=by
 constructor
 · intro h a
   apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[←flip_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)];rfl
 intro h
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 ext a
 rw[flip_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt ((h a).trans_lt hi)];rfl
theorem flip_le(h:F≠0)(hd:H∣F):
  (flip H).natDegree≤(flip F).natDegree:=
 Polynomial.natDegree_le_of_dvd (map_dvd flip hd) (flip_ne h)
end Dew71.Raw
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPrimitive71 -/
noncomputable section
namespace Dew71
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable{E F:Type} [Field E][Field F]{k:Type} [Field k]
variable{P I J D A:Ideal (MvPolynomial (Fin 3) E)}
variable{R Q H G:MvPolynomial (Fin 3) E}{x:Fin 3→E}
variable{n m i l s v a w b e y:ℕ}{c:ℚ}
variable{f:Family}{ι:K →+* E}{u:E}{d:Derivation ℤ E E}{j:K→Fin 3→E}
variable{T S:Finset K}{B:Box (Fin 3)}{r:Rate}{basis:f.Basis}
variable{φ:MvPolynomial (Fin 3) E →+* F}
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{ρ:K →+* k}{Z₁ Z₂:MvPolynomial (Fin 3) (Polynomial k)}
open Module
open Raw
theorem capture(hr:Prime R)(hf:Z₁≠0)(hd:R∣toE Z₁):
  ∃H,H∣Z₁∧Prime H∧R∣toE H:=by
 induction Z₁ using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hf rfl)
 | h₂ a ha=>exact False.elim (hr.not_isUnit (isUnit_of_dvd_unit hd (ha.map toE)))
 | h₃ a p ha hp ih=>
  rw[map_mul] at hd
  rcases hr.dvd_or_dvd hd with he | he
  · exact⟨p,dvd_mul_right ..,hp,he⟩
  obtain⟨Q,hQ,hq,hx⟩:=ih ha he
  exact⟨Q,hQ.trans (dvd_mul_left ..),hq,hx⟩
theorem factor_short(hF:(flip Z₁).natDegree≤600000000)
  (ht:Z₁.totalDegree≤500):ShortEq k (toE Z₁):=by
 refine⟨Z₁,1500,668318500,⟨?_,?_⟩,by decide,rfl⟩
 · intro m hm
   have h:=flip_bound.mp hF m
   have hd:m.degree≤500:=(le_totalDegree hm).trans ht
   omega
 · intro m hm
   have hd:m.degree≤500:=(le_totalDegree hm).trans ht
   rw[index_sum]
   change m.degree+(m 1+2*m 2)≤1500
   rw[Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd ⊢
   omega
theorem prime_scale(hr:Prime R)(hf:Z₁≠0)(hd:R∣toE Z₁)
  (hF:(flip Z₁).natDegree≤600000000)(ht:Z₁.totalDegree≤500):
  ∃a:E,a≠0∧ShortEq k (C a*R):=by
 obtain⟨H,hH,hp,hdiv⟩:=capture hr hf hd
 have hn:=base_ne (E:=E) hp.ne_zero
 have hd':0<H.totalDegree:=by
  by_contra! he
  have h:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  rw[h,map_C] at hn hdiv
  have hv:=(map_ne_zero_iff _ (C_injective ..)).mp hn
  exact hr.not_isUnit (isUnit_of_dvd_unit hdiv ((isUnit_iff_ne_zero.mpr hv).map C))
 have he:=hr.associated_of_dvd (local_prime hp hd') hdiv
 obtain⟨u,hu⟩:=hdiv
 have h₀:=(dvd_dvd_iff_associated.mpr he).2
 have h₁:u.totalDegree=0:=by
  obtain⟨t,h⟩:=h₀
  have hc:=congrArg MvPolynomial.totalDegree h
  rw[totalDegree_mul_of_isDomain hn (by intro hz;rw[hz,mul_zero] at h;exact hr.ne_zero h)] at hc
  have hu':=congrArg MvPolynomial.totalDegree hu
  rw[totalDegree_mul_of_isDomain hr.ne_zero (by intro hz;rw[hz,mul_zero] at hu;exact hn hu)] at hu'
  omega
 rw[totalDegree_eq_zero_iff_eq_C.mp h₁,mul_comm] at hu
 refine⟨u.coeff 0,fun hz=>hn (by rw[hu,hz,map_zero,zero_mul]),?_⟩
 rw[←hu]
 refine factor_short ((flip_le hf hH).trans hF) (le_trans ?_ ht)
 obtain⟨t,rfl⟩:=hH
 rw[totalDegree_mul_of_isDomain hp.ne_zero (right_ne_zero_of_mul hf)]
 omega
end
section
open Module
/- AtlasDewRows71 -/
section
theorem row_bound(hr:R≠0)(ht:R.totalDegree≤204):
  affineHilbertFunction (Ideal.span {R}) 500≤16673702:=by
 have he:=affineHilbertFunction_span_singleton hr (ht.trans (by decide:204≤500))
 have hk:Nat.choose 299 3≤Nat.choose (500-R.totalDegree+3) 3:=
  Nat.choose_le_choose 3 (by omega)
 rw[Nat.card_fin,show 500+3=503 by decide,show Nat.choose 503 3=21084251 by
  rw[Nat.choose_eq_descFactorial_div_factorial];decide] at he
 rw[show Nat.choose 299 3=4410549 by rw[Nat.choose_eq_descFactorial_div_factorial];decide] at hk
 have hu:(4410549:ℚ)≤Nat.choose (500-R.totalDegree+3) 3:=by exact_mod_cast hk
 apply Nat.cast_le (α:=ℚ) |>.mp
 norm_num only[Nat.cast_ofNat] at he ⊢
 linarith only[he,hu]
theorem select_rows(hr:R≠0)(ht:R.totalDegree≤204)
  (he:∀z∈T,eval (j z) R=0):
  ∃(ι:Type) (_:Fintype ι) (z:ι→ ↥T),Fintype.card ι≤16673702 ∧
   ∀Q:MvPolynomial Coord E,Q.totalDegree≤500 →
   (∀i,eval (j (z i)) Q=0)→ ∀y∈T,eval (j y) Q=0:=by
 let I:=Ideal.span {R}
 let D:=quotientDegreeLE I 500
 have h₀ (z:T):∀p∈I,aeval (j z.val) p=0:=by
  intro p hp
  obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
  rw[aeval_eq_eval,map_mul,he _ z.property,zero_mul]
 let e (z:T):D →ₗ[E] E:=
  (Ideal.Quotient.liftₐ I (aeval (j z.val)) (h₀ z)).toLinearMap.domRestrict D
 obtain⟨ι,z,hz,hs,hi⟩:=exists_linearIndependent' E e
 let:=Fintype.ofInjective z hz
 refine⟨ι,inferInstance,z,?_,?_⟩
 · have h:=hi.fintype_card_le_finrank
   rw[Module.finrank_linearMap,Module.finrank_self,mul_one] at h
   exact h.trans (row_bound hr ht)
 intro Q hQ hz' y hy
 let x:D:=⟨Ideal.Quotient.mk I Q,mk_mem_quotientDegreeLE hQ⟩
 have he' (w:T):e w x=eval (j w.val) Q:=by rw[←aeval_eq_eval];rfl
 rw[←show e ⟨y,hy⟩ x=eval (j y) Q from he' _]
 have ha:e ⟨y,hy⟩∈Submodule.span E (Set.range (e ∘ z)):=by
  rw[hs];exact Submodule.subset_span (Set.mem_range_self _)
 refine Submodule.span_induction (p:=fun u _=>u x=0) ?_ rfl ?_ ?_ ha
 · rintro _ ⟨i,rfl⟩
   exact(he' _).trans (hz' i)
 · intro u v _ _ hu hv
   rw[LinearMap.add_apply,hu,hv,add_zero]
 intro a u _ hu
 rw[LinearMap.smul_apply,hu,smul_zero]
end
/- AtlasDewColumns71 -/
section
namespace Columns
abbrev Shape:=(Fin 3 →₀ ℕ)
abbrev Form(k:Type) [Field k]:=MvPolynomial (Fin 3) (Polynomial k)
variable{x:Shape}
variable{S:Finset Shape}{g:Shape→ℕ}
abbrev Tape(k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ):=
 (x:S)→ Polynomial.degreeLT k (g x.val)
def pack(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Tape k S g →ₗ[k] Form k where
 toFun v:= ∑x:S,monomial x.val (v x).val
 map_add' v w:=by
  simp only[Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
 map_smul' c v:=by
  simp only[Pi.smul_apply,Submodule.coe_smul_of_tower,
   RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem pack_coeff(v:Tape k S g)(x:S):
  (pack k S g v).coeff x.val=(v x).val:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
 simp
theorem pack_out(v:Tape k S g)(hx:x∉S):
  (pack k S g v).coeff x=0:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
 refine sum_eq_zero fun y _=> ?_
 split
 · next he=>exact False.elim (hx (he ▸ y.property))
 rfl
theorem pack_inj(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Function.Injective (pack k S g):=by
 intro x y he
 ext i:1
 exact Subtype.ext (by rw[←pack_coeff,he,pack_coeff])
instance tape_finite:Module.Finite k (Tape k S g):=by
 have(x:S):Module.Finite k (Polynomial.degreeLT k (g x.val)):=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
   (Polynomial.degreeLTEquiv k (g x.val)).injective
 unfold Tape
 infer_instance
theorem tape_dim(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  finrank k (Tape k S g)= ∑x∈S,g x:=by
 unfold Tape
 rw[Module.finrank_pi_fintype]
 simp only[(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
 exact Finset.sum_attach _ _
def monomials(n:ℕ):=Finsupp.degreeLEFinset (Fin 3) n
abbrev Table(k:Type) [Field k] (n r:ℕ):=Tape k (monomials n) (fun _=>r+1)
def expand(k:Type)[Field k](n r:ℕ):=pack k (monomials n) (fun _=>r+1)
theorem space_dim(k:Type)[Field k](n r:ℕ):
  finrank k (Table k n r)=(n+3).choose 3*(r+1):=by
 have h:=tape_dim k (monomials n) (fun _=>r+1)
 rw[monomials] at h
 simp only[sum_const,smul_eq_mul,Finsupp.card_degreeLEFinset,Fintype.card_fin] at h
 exact h
theorem expand_spec(u:Table k n m):
  (expand k n m u).totalDegree≤n∧(Raw.flip (expand k n m u)).natDegree≤ m:=by
 constructor
 · apply Finset.sup_le
   intro t ht
   have hx:t∈monomials n:=by
    by_contra hn
    exact(mem_support_iff.mp ht) (pack_out u hn)
   exact Finsupp.mem_degreeLEFinset.mp hx
 apply Raw.flip_bound.mpr
 intro t
 by_cases he:t∈monomials n
 · have hp:(expand k n m u).coeff t=(u ⟨t,he⟩).val:=pack_coeff u ⟨t,he⟩
   rw[hp]
   have hh:=(u ⟨t,he⟩).property
   rw[Polynomial.mem_degreeLT] at hh
   by_cases hz:(u ⟨t,he⟩).val=0
   · rw[hz,Polynomial.natDegree_zero];omega
   exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hh)
 rw[expand,pack_out u he,Polynomial.natDegree_zero]
 omega
theorem pulse_deg(P:Polynomial k)(i:Coord):(pulse P i).natDegree≤P.natDegree:=by
 unfold pulse
 induction i.val with
 | zero=>exact le_rfl
 | succ n ih=>
  rw[Function.iterate_succ_apply']
  exact(Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
theorem row_deg{P:Polynomial k}(hp:P.natDegree≤136637)(u:Table k n m):
  (eval (pulse P) (expand k n m u)).natDegree≤ m+136637*n:=by
 obtain⟨ht,h⟩:=expand_spec u
 conv=>lhs;rw[(expand k n m u).as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 rw[eval_monomial,Finsupp.prod]
 have h₁:x.degree≤n:=(le_totalDegree hx).trans ht
 have h₂:=Raw.flip_bound.mp h x
 refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (show
  ((expand k n m u).coeff x).natDegree+136637*x.degree≤ m+136637*n by omega))
 refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
 rw[Finsupp.degree_eq_sum,mul_sum]
 have hh (i:Coord):=Polynomial.natDegree_pow_le_of_le (x i) ((pulse_deg P i).trans hp)
 refine(sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
  (sum_le_sum fun i _=> ?_)
 simpa only[mul_comm] using hh i
end Columns
end
end
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{ρ:K →+* k}{Z₁ Z₂:MvPolynomial (Fin 3) (Polynomial k)}
open Module
/- AtlasDewNull71 -/
section
namespace Columns
variable{U:Type} [Fintype U]
abbrev colValues(k:Type) [Field k] (n m:ℕ):=Polynomial.degreeLT k (m+136637*n+1)
instance valueFinite (k:Type) [Field k] (n m:ℕ):
  Module.Finite k (colValues k n m):=
 Module.Finite.of_injective (Polynomial.degreeLTEquiv k _).toLinearMap
  (Polynomial.degreeLTEquiv k _).injective
theorem value_dim(k:Type)[Field k](U:Type)[Fintype U](n m:ℕ):
  finrank k (U→colValues k n m)=Fintype.card U*(m+136637*n+1):=by
 rw[Module.finrank_pi_fintype]
 simp only[colValues,(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,
  Fintype.card_fin,sum_const,smul_eq_mul,card_univ]
def read(P:Polynomial k)(hp:P.natDegree≤136637)(n m:ℕ):
  Table k n m →ₗ[k] colValues k n m:=
 let L:=((aeval (pulse P)).toLinearMap.restrictScalars k).comp (expand k n m)
 L.codRestrict (colValues k n m) (by
  intro u
  change aeval (pulse P) (expand k n m u)∈Polynomial.degreeLT k _
  rw[aeval_eq_eval,Polynomial.mem_degreeLT]
  by_cases h:eval (pulse P) (expand k n m u)=0
  · rw[h,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
  exact(Polynomial.natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le (row_deg hp u)))
theorem pick(x:U→ Polynomial k)(hx:∀i,(x i).natDegree≤136637)
  (h:Fintype.card U*(m+136637*n+1)<(n+3).choose 3*(m+1)):
  ∃G:MvPolynomial Coord (Polynomial k),G≠0∧G.totalDegree≤n ∧
   (Raw.flip G).natDegree≤ m∧ ∀i,eval (pulse (x i)) G=0:=by
 let L:=LinearMap.pi (fun i=>read (x i) (hx i) n m)
 have h':finrank k (U→colValues k n m)<finrank k (Table k n m):=by
  rw[value_dim,space_dim];exact h
 obtain⟨u,hu,hn⟩:=(show ∃u,u∈LinearMap.ker L∧u≠0 from by
  by_contra! he
  exact LinearMap.ker_ne_bot_of_finrank_lt (f:=L) h'
   (eq_bot_iff.mpr (fun u hu=>(Submodule.mem_bot _).mpr (he u hu))))
 have hi:expand k n m u≠0:=fun e=>hn
  (pack_inj _ _ _ (e.trans (map_zero (expand k n m)).symm))
 refine⟨_,hi,(expand_spec u).1,(expand_spec u).2,?_⟩
 intro i
 rw[←aeval_eq_eval]
 exact congrArg (fun y:colValues k n m=>y.val)
  (congrFun (LinearMap.mem_ker.mp hu) i)
end Columns
end
/- AtlasDewFork71 -/
section
theorem aux_numeric(U:Type)[Fintype U](hu:Fintype.card U≤16673702):
  Fintype.card U*(600000000+136637*500+1)<(500+3).choose 3*(600000000+1):=by
 rw[Nat.choose_eq_descFactorial_div_factorial]
 exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)
theorem auxiliary(hr:R≠0)(ht:R.totalDegree≤204)
  (hs:T⊆f.labels)(he:∀z∈T,eval (fieldJet E ρ f z) R=0):
  ∃G:MvPolynomial Coord (Polynomial k),G≠0∧G.totalDegree≤500 ∧
   (Raw.flip G).natDegree≤600000000 ∧
   ∀z∈T,eval (fieldJet E ρ f z) (toE G)=0:=by
 obtain⟨U,hU,z,hz,hh⟩:=select_rows hr ht he
 let y (i:U):=(f.g (z i)).map ρ
 have hy (i:U):(y i).natDegree≤136637:=by
  exact(Polynomial.natDegree_map_le ..).trans (f.tight (hs (z i).property))
 obtain⟨G,hG,hg,hc,hj⟩:=Columns.pick (n:=500) (m:=600000000) y hy (aux_numeric U hz)
 refine⟨_,hG,hg,hc,hh _ ?_ ?_⟩
 · rw[Raw.base_degree];exact hg
 intro i
 change eval (ν ∘ pulse (y i)) (toE G)=0
 rw[←map_eval,hj i,map_zero]
def ProperThrough(R:MvPolynomial Coord E)(j:K→ Coord→E)(T:Finset K):=
 ∃Q, ¬ R∣Q∧Q.totalDegree≤500∧ ∀z∈T,eval (j z) Q=0
theorem height_fork(hr:Prime R)(ht:R.totalDegree≤204)
  (hs:T⊆f.labels)(he:∀z∈T,eval (fieldJet E ρ f z) R=0):
  ProperThrough R (fieldJet E ρ f) T∨ ∃a:E,a≠0∧ShortEq k (C a*R):=by
 obtain⟨G,hG,hg,hc,hj⟩:=auxiliary hr.ne_zero ht hs he
 by_cases hd:R∣toE G
 · exact .inr (prime_scale hr hG hd hc hg)
 exact .inl ⟨toE G,hd,by rw[Raw.base_degree];exact hg,hj⟩
end
end
/- AtlasDewField71 -/
section
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable{κ₀:K →+* k}
variable[CharP E 2130706433]
open Iris71 Iris71.Dual
theorem field_bound(w:Window f a)(hp:Prime R)(hv:1≤v)(hc:v≤40)
  (hw:WeightCap Fin.val v R)(ht:1≤R.totalDegree)(hm:R.totalDegree≤204)
  (hl:v≤2*R.totalDegree)(hi:Iris71.Link.jet θ R.totalDegree v≤c)
  (hs:T⊆f.labels)(hz:∀z∈T,eval (fieldJet E κ₀ f z) R=0)
  (he:∀z∈T,eval (fieldJet E κ₀ f z) (pderiv 2 R)≠0):
  ProperThrough R (fieldJet E κ₀ f) T ∨
   (T.card:ℚ)≤(a:ℚ)*(a+1)*(4*c^3/V^2):=by
 rcases height_fork hp hm hs hz with h|⟨t,ht',h'⟩
 · exact .inl h
 right
 obtain⟨δ,hδ⟩:=natural_exists k E
 have hn:Prime (C t*R):=
  (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr ht').map C)).prime hp
 have hd:(C t*R).totalDegree=R.totalDegree:=by
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn.ne_zero) hp.ne_zero,totalDegree_C,zero_add]
 have hu:WeightCap Fin.val v (C t*R):=by
  intro x hx
  rw[mem_support_iff,coeff_C_mul] at hx
  exact hw x (mem_support_iff.mpr (right_ne_zero_of_mul hx))
 have q:=regular_make κ₀ hδ f hs h' (fun z h=>by rw[map_mul,hz z h,mul_zero])
  (fun z h=>by rw[pderiv_C_mul,map_mul,eval_C];exact mul_ne_zero ht' (he z h))
 exact q.bill w hn hv hc hu (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
end
/- AtlasDewRescale71 -/
section
theorem descend_prime{A B:Type} [CommRing A][CommRing B](π:A →+* B)
  {r:A}(hp:Prime (π r))(h:∀q:A,π r∣π q→ r∣q):Prime r:=by
 refine⟨fun he=>hp.ne_zero (by rw[he,map_zero]),fun hu=>hp.not_isUnit (hu.map π),?_⟩
 intro x y hm
 have hg:=map_dvd π hm
 rw[map_mul] at hg
 exact(hp.dvd_or_dvd hg).imp (h x) (h y)
section Dilation
variable{t u:E}
def stepSize(t:E)(i:Fin 3):=if i=2 then t else 1
def adjust(t:E):MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E:=aeval (fun i:Coord=>C (stepSize t i)*(MvPolynomial.X i:MvPolynomial Coord E))
theorem adjust_var(t:E)(i:Coord):
  adjust t (MvPolynomial.X i)=C (stepSize t i)*MvPolynomial.X i:=aeval_X _ _
theorem adjust_scalar(t a:E):
  adjust t (C a)=C a:=(adjust t).commutes a
theorem adjust_inverse(h:t*u=1)(R:MvPolynomial Coord E):
  adjust u (adjust t R)=R:=by
 have he:(adjust u).comp (adjust t)=AlgHom.id E (MvPolynomial Coord E):=by
  ext i
  rw[AlgHom.comp_apply,adjust_var,map_mul,adjust_scalar,adjust_var,←mul_assoc,←map_mul]
  have hh:stepSize t i*stepSize u i=1:=by unfold stepSize;split<;>simp[h]
  rw[hh,map_one,one_mul];rfl
 exact DFunLike.congr_fun he R
theorem adjust_support(t:E)(R:MvPolynomial Coord E):
  (adjust t R).support⊆R.support:=by
 intro m hm
 by_contra hn
 have hu:=mem_support_iff.mp hm
 apply hu
 rw[as_sum R,map_sum,coeff_sum]
 refine sum_eq_zero fun n hn'=> ?_
 have he:n≠m:=fun e=>hn (e ▸ hn')
 rw[adjust,aeval_monomial]
 change (C _*_:MvPolynomial Coord E).coeff m=0
 simp only[Finsupp.prod,mul_pow,prod_mul_distrib,←map_pow,←map_prod,←mul_assoc,←map_mul]
 have hb:(∏i∈n.support,(MvPolynomial.X i:MvPolynomial Coord E)^n i)=monomial n 1:=by
  rw[monomial_eq,map_one,one_mul];rfl
 rw[hb,C_mul_monomial]
 simp[coeff_monomial,he]
end Dilation
variable{t u:E}
theorem adjust_prime(h:t*u=1)(hp:Prime R):Prime (adjust t R):=by
 apply descend_prime (adjust u).toRingHom
 · change Prime (adjust u (adjust t R))
   rw[adjust_inverse h];exact hp
 intro q hq
 have hh:=map_dvd (adjust t) hq
 change adjust t (adjust u _)∣adjust t (adjust u q) at hh
 rwa[adjust_inverse ((mul_comm _ _).trans h),adjust_inverse ((mul_comm _ _).trans h)] at hh
theorem adjust_total(h:t*u=1)(R:MvPolynomial Coord E):
  (adjust t R).totalDegree=R.totalDegree:=by
 have he:(adjust t R).support=R.support:=by
  refine Subset.antisymm (adjust_support t R) ?_
  exact(show(adjust u (adjust t R)).support=R.support by rw[adjust_inverse h]) ▸
   adjust_support u (adjust t R)
 rw[totalDegree,totalDegree,he]
theorem adjust_eval(t:E)(x:Coord→E)(R:MvPolynomial Coord E):
  eval x (adjust t R)=eval (fun i=>stepSize t i*x i) R:=by
 rw[←aeval_eq_eval,←aeval_eq_eval]
 have he:(aeval x).comp (adjust t)=aeval (fun i=>stepSize t i*x i):=by
  ext i
  rw[AlgHom.comp_apply,adjust_var,map_mul,aeval_C,aeval_X,aeval_X]
  rfl
 exact DFunLike.congr_fun he R
theorem adjust_deriv(t:E)(R:MvPolynomial Coord E):
  pderiv 2 (adjust t R)=C t*adjust t (pderiv 2 R):=by
 induction R using MvPolynomial.induction_on with
 | C a=>rw[adjust_scalar,pderiv_C,map_zero,mul_zero]
 | add p q h₁ h₂=>rw[map_add,map_add,h₁,h₂,map_add,map_add,mul_add]
 | mul_X p i h=>
  rw[map_mul,pderiv_mul,h,adjust_var,pderiv_C_mul,pderiv_mul,map_add,map_mul,map_mul,adjust_var]
  by_cases he:i=2
  · subst i
    rw[pderiv_X_self,map_one,show stepSize t 2=t by simp[stepSize]];ring
  rw[pderiv_X_of_ne he,map_zero]
  ring
end
/- AtlasDewBase71 -/
section
variable[Algebra E F]
local notation "φ₀" => algebraMap E F
local notation "expand₀" => MvPolynomial.map (σ:=Coord) (algebraMap E F)
variable{D₀:MvPolynomial (Fin 3) F}
def project(l:F →ₗ[E] E)(P:MvPolynomial Coord F):MvPolynomial Coord E:=
 ∑m∈P.support,monomial m (l (P.coeff m))
theorem project_coeff(l:F →ₗ[E] E)(P:MvPolynomial Coord F)(m:Coord →₀ ℕ):
  (project l P).coeff m=l (P.coeff m):=by
 rw[project,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem project_mul(l:F →ₗ[E] E)(D₀:MvPolynomial Coord F)(R:MvPolynomial Coord E):
  project l (D₀*expand₀ R)=project l D₀*R:=by
 ext m
 rw[project_coeff,coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro z _
 rw[coeff_map,project_coeff,mul_comm,mul_comm _ (R.coeff z.2),←Algebra.smul_def,map_smul,
  smul_eq_mul]
theorem project_unit(l:F →ₗ[E] E)(hl:l 1=1)(R:MvPolynomial Coord E):
  project l (expand₀ R)=R:=by
 ext m
 rw[project_coeff,coeff_map]
 have hh:=l.map_smul (R.coeff m) (1:F)
 rwa[Algebra.smul_def,mul_one,hl,smul_eq_mul,mul_one] at hh
theorem descend_dvd(h:expand₀ R∣expand₀ Q):R∣Q:=by
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero E (one_ne_zero:(1:F)≠0)
 let b:=(l 1)⁻¹•l
 have hb:b 1=1:=by rw[show b 1=(l 1)⁻¹*l 1 from rfl,inv_mul_cancel₀ hl]
 obtain⟨P,hP⟩:=h
 refine⟨project b P,?_⟩
 rw[←project_unit b hb Q,hP,mul_comm,project_mul,mul_comm]
theorem base_prime(h:Prime (expand₀ R)):Prime R:=
 descend_prime _ h (fun _=>descend_dvd)
theorem base_support(R:MvPolynomial Coord E):(expand₀ R).support=R.support:=
 support_map_of_injective _ (algebraMap E F).injective
theorem base_total(R:MvPolynomial Coord E):(expand₀ R).totalDegree=R.totalDegree:=by
 rw[totalDegree,totalDegree,base_support]
end
end Dew71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
namespace Atlas71.Static72
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (nad8 na2x na5W toGeo5 proj54 na7J
 ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
 dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
open Koala7000.StaticDiff
section
abbrev T7000:ℕ:=178286
def Cstat(k:ℕ):ℕ:=
 max (4*k) (2+(2*k*(n7000-T7000)+(T7000-k)-1)/(T7000-k))
theorem Cstat_upper{k:ℕ}(hk:k≤136637):Cstat k≤550225:=by
 unfold Cstat
 apply max_le
 · omega
 have hd:0<T7000-k:=by unfold T7000;omega
 have hh:=(Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
   550224*(T7000-k) by unfold T7000 n7000;omega)
 omega
structure Data71 where
 overhead:ℕ
 word:I→K
structure Decode(M:Data71) (Γ:Finset K) where
 scalar:K→ Polynomial K
 distinct:Set.InjOn scalar (Γ:Set K)
 degree:∀z∈Γ,(scalar z).natDegree≤b7000+M.overhead
 hits:∀z∈Γ,T7000≤(univ.filter fun i:I=>(scalar z).eval (node i)=M.word i).card
def staticJetPoint(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count(M:Data71){Γ:Finset K}
  (_F:Decode M Γ){C:Ideal Poly4}(hP:C.IsPrime)(hdim:DimLE4 C 1)
  {c:Class4}(_hc:Chamber4 c.1){D:Poly4}(hD:HasCap4 D c)(hprop:D∉C)
  (pt:K→Fin 4→BaseField)(hinj:Set.InjOn pt (Γ:Set K))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤pointKer4 (pt γ))
  (honD:∀γ∈Γ_C,MvPolynomial.eval (pt γ) D=0):
  (Γ_C.card:ℚ)≤curveDeg4 C c:=by
 classical
 let cs:Fin 4→ Class4:= ![c,unitClass4,unitClass4,unitClass4]
 have hcov:CoversCoords4 cs:=coversCoords4_of_unit (i:=1) (by simp[cs,leClass4,leCap4,unitClass4,unitCap4])
 have hdiv:=na2v hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
  (by simpa[cs] using hD) hprop Γ_C (fun γ=>pointKer4 (pt γ)) (fun _=>1)
  (fun a ha b hb heq=>hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
  (fun γ hγ=>nba9 hP hdim (honC γ hγ) hprop (honD γ hγ))
 have hsum: ∑γ∈Γ_C,((1:ℕ):ℚ)*mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card:ℚ):=by
  simp[na66]
 rw[hsum] at hdiv
 simpa[cs,curveDeg4] using hdiv
def lowerJetPoint(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,0,0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(γ:K){f:Poly4}
  (hZ:IsZFree f)(hE:∀m∈f.support,m 2=0):
  MvPolynomial.eval (lowerJetPoint M F γ) f=MvPolynomial.eval (staticJetPoint M F γ) f:=by
 rw[MvPolynomial.eval_eq',MvPolynomial.eval_eq']
 refine Finset.sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · change lowerJetPoint M F γ 2^m 2=staticJetPoint M F γ 2^m 2
   rw[hE m hm,pow_zero,pow_zero]
 · change lowerJetPoint M F γ 3^m 3=staticJetPoint M F γ 3^m 3
   rw[hZ m hm,pow_zero,pow_zero]
theorem static_curve_count_constY(M:Data71){Γ:Finset K}
  (F:Decode M Γ){C:Ideal Poly4}{c:BaseField}
  (hY:MvPolynomial.X 0-MvPolynomial.C c∈C)
  (pt:K→Fin 4→BaseField)
  (hpt0:∀γ∈Γ,pt γ 0=algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤pointKer4 (pt γ)):
  Γ_C.card≤1:=by
 refine Finset.card_le_one.mpr fun a ha b hb=> ?_
 have h1:=RingHom.mem_ker.mp (honC a ha hY)
 have h2:=RingHom.mem_ker.mp (honC b hb hY)
 simp only[map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at h1 h2
 rw[hpt0 a (hsub ha)] at h1
 rw[hpt0 b (hsub hb)] at h2
 have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
  IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
 exact F.distinct (hsub ha) (hsub hb)
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 983 ≤ M.overhead) (hhi : M.overhead ≤ 5566)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (na8G hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (na61 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(hlo:983≤M.overhead)(hhi:M.overhead≤5566)
  {C:Ideal Poly4}(hP:C.IsPrime)(hdim:DimLE4 C 1)
  {P:Cap4}(hCh:Chamber4 P)(h:ℕ)(hh:h=1∨h=2)
  (hact:(h=1→1≤P.2.1)∧(h=2→1≤P.2.2.1))
  {R:Poly4}(hRcap:HasCap4 R (P,0))(hRE:h=1→ ∀m∈R.support,m 2=0)
  (hRinC:R∈C)(hsep_nC:sepH h R∉C)
  (hdeg_pos:1≤curveDeg4 C (P,0))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤pointKer4 (staticJetPoint M F γ)):
  (Γ_C.card:ℚ)≤(Cstat (b7000+M.overhead):ℚ)*curveDeg4 C (P,0):=
 static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
  (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _=>rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY(M:Data71){Γ:Finset K}
  (F:Decode M Γ){C:Ideal Poly4}(hP:C.IsPrime)(hdim:DimLE4 C 1)
  {P:Cap4}(hCh:Chamber4 P)(hd:1≤P.1)
  (pt:K→Fin 4→BaseField)(hinj:Set.InjOn pt (Γ:Set K))
  {γ:K}(hγ:γ∈Γ)(honC:C≤pointKer4 (pt γ))
  (hY:MvPolynomial.X 0-MvPolynomial.C (pt γ 0)∉C):
  1≤curveDeg4 C (P,0):=by
 have hcap:HasCap4 (MvPolynomial.X 0-MvPolynomial.C (pt γ 0)) (P,0):=
  hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) na91) (hasCap4_C _ _)
 have hc:=curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C:={γ})
  (Finset.singleton_subset_iff.mpr hγ)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];exact honC)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];simp)
 simpa using hc
end
/- AtlasStaticLower71 -/
section
theorem static_lower_irred_count(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(hlo:983≤M.overhead)(hhi:M.overhead≤5566)
  {d:ℕ}(hd1:1≤d)(hdp:d<p7000)
  {R:Poly4}(hirr:Irreducible R)
  (hRcap:HasCap4 R ((d,d,0,d),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (staticJetPoint M F γ) R=0):
  (Γ_R.card:ℚ)≤(Cstat (b7000+M.overhead):ℚ)*(d:ℚ)^2:=by
 classical
 set k:=b7000+M.overhead
 have hRZ:IsZFree R:=isZFree_of_hasCap4 hRcap
 have hRE:∀m∈R.support,m 2=0:=fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1
 by_cases hsep0:MvPolynomial.pderiv 1 R=0
 ·
  have hZ0:∀m∈R.support,m 1=0:=by
   intro m hm
   by_contra hne
   have hpos:0< m 1:=Nat.pos_of_ne_zero hne
   have hlt:m 1<p7000:=by
    have hm_cap:=hRcap m hm
    simp only[Support4Cap,Set.mem_ofPred_eq] at hm_cap
    omega
   let m':=m-Finsupp.single 1 1
   have hm_eq:m'+Finsupp.single 1 1=m:=by
    ext i;simp only[m',Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
    split_ifs with hi
    · subst hi;omega
    · omega
   have hc:=congrArg (fun p:Poly4=>p.coeff m') hsep0
   rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero,hm_eq] at hc
   have hm'1:(m' 1+1:ℕ)=m 1:=by
    have:=congrFun (congrArg DFunLike.coe hm_eq) 1
    simp at this;omega
   change R.coeff m*((m' 1+1:ℕ):BaseField)=0 at hc
   rw[hm'1] at hc
   rcases mul_eq_zero.mp hc with h0 | h0
   · exact MvPolynomial.mem_support_iff.mp hm h0
   · exact natCast_ne_zero_baseField hpos hlt h0
  let r:Polynomial BaseField:= ∑m∈R.support,Polynomial.monomial (m 0) (R.coeff m)
  have hR_eq:R=Polynomial.aeval (MvPolynomial.X (0:Fin 4):Poly4) r:=by
   rw[R.as_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
   rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Fin.prod_univ_four,hZ0 m hm,hRE m hm,hRZ m hm,pow_zero,pow_zero,pow_zero,
    mul_one,mul_one,mul_one]
  have hr_irr:Irreducible r:=by
   have hne:r≠0:=fun h0=>hirr.ne_zero (by rw[hR_eq,h0,map_zero])
   let ret:Poly4 →+* Polynomial BaseField:=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0,0,0]
   have hret:∀p:Polynomial BaseField,ret (Polynomial.aeval (MvPolynomial.X 0) p)=p:=by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n c=>simp[ret,Polynomial.C_mul_X_pow_eq_monomial]
   refine⟨fun hu=>hirr.not_isUnit (by rw[hR_eq];exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
    fun a b hab=> ?_⟩
   have hmul:R=Polynomial.aeval (MvPolynomial.X 0) a*Polynomial.aeval (MvPolynomial.X 0) b:=by
    rw[hR_eq,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)):=ha.map ret
     rwa[hret] at hu'
   · right
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)):=hb.map ret
     rwa[hret] at hu'
  have hcard1:Γ_R.card≤1:=by
   refine Finset.card_le_one.mpr fun a ha b hb=> ?_
   have hev:∀γ∈Γ_R,r.eval (staticJetPoint M F γ 0)=0:=by
    intro γ hγ
    have h0:=honR γ hγ
    rw[hR_eq] at h0
    have hcomp:∀p:Polynomial BaseField,
      MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
       p.eval (staticJetPoint M F γ 0):=by
     intro p
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>simp[map_add,hp,hq]
     | monomial n c=>simp[Polynomial.eval_monomial]
    rwa[hcomp] at h0
   obtain⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr (hev a ha)
   have hlin_nu:¬ IsUnit (Polynomial.X-Polynomial.C (staticJetPoint M F a 0)):=by
    intro hu
    have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_X_sub_C] at h0
    exact one_ne_zero h0
   have hq_u:IsUnit q:=(hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
   have hq_ne:q≠0:=hq_u.ne_zero
   have hq_C:q=Polynomial.C (q.coeff 0):=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
   have hq0_ne:q.coeff 0≠0:=fun h0=>hq_ne (by rw[hq_C,h0,map_zero])
   have hb0:=hev b hb
   rw[hq,hq_C,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C] at hb0
   have hab_eq:staticJetPoint M F a 0=staticJetPoint M F b 0:=
    (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
   exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
    have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
     IsFractionRing.injective (Polynomial L) BaseField hab_eq
    have hs:F.scalar a=F.scalar b:=
     Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
    funext i;simp[staticJetPoint,hs])
  have hC1:1≤Cstat k:=le_trans (by dsimp only[k,b7000];omega:1≤4*k) (le_max_left _ _)
  have hd2:1≤d^2:=by nlinarith
  have hnat:Γ_R.card≤Cstat k*d^2:=hcard1.trans (Nat.mul_le_mul hC1 hd2)
  exact_mod_cast hnat
 ·
  let π:Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,0]
  let ι2:MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1]
  have hπι:∀p:MvPolynomial (Fin 2) BaseField,π (ι2 p)=p:=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>rw[map_add,map_add,hp,hq]
   | mul_X p i hp=>
    rw[map_mul,map_mul,hp]
    fin_cases i<;>simp[π,ι2]
  have hιπ_free:∀f:Poly4,IsZFree f→(∀m∈f.support,m 2=0)→ι2 (π f)=f:=by
   intro f hfZ hfE
   rw[f.as_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[MvPolynomial.monomial_eq,map_mul,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
   congr 1
   rw[Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
    hfE m hm,hfZ m hm,pow_zero,pow_zero,mul_one,mul_one]
   simp[π,ι2]
  have hR_irr2:Irreducible (π R):=by
   refine⟨fun hu=>hirr.not_isUnit (by rw[←hιπ_free R hRZ hRE];exact hu.map ι2.toRingHom),fun a b hab=> ?_⟩
   have hmul:R=ι2 a*ι2 b:=by rw[←hιπ_free R hRZ hRE,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left;simpa[hπι] using ha.map π.toRingHom
   · right;simpa[hπι] using hb.map π.toRingHom
  let C:Ideal Poly4:=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R}
  have hker_sub:∀p:Poly4,p-ι2 (π p)∈Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4):=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>
    rw[map_add,map_add,show p+q-(ι2 (π p)+ι2 (π q))=(p-ι2 (π p))+(q-ι2 (π q)) by ring]
    exact Ideal.add_mem _ hp hq
   | mul_X p i hp=>
    rw[map_mul,map_mul]
    have hid:p*MvPolynomial.X i-ι2 (π p)*ι2 (π (MvPolynomial.X i)) =
      (p-ι2 (π p))*MvPolynomial.X i+ι2 (π p)*(MvPolynomial.X i-ι2 (π (MvPolynomial.X i))):=by
     ring
    rw[hid]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    fin_cases i
    · simp[π,ι2]
    · simp[π,ι2]
    · change MvPolynomial.X 2-ι2 (π (MvPolynomial.X 2))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inr rfl)
    · change MvPolynomial.X 3-ι2 (π (MvPolynomial.X 3))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_three,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inl rfl)
  have hC_eq:C=(Ideal.span {π R}).comap π.toRingHom:=by
   apply le_antisymm
   · rw[Ideal.span_le]
     rintro f (rfl | rfl | rfl)
     · simp[π]
     · simp[π]
     · exact Ideal.subset_span rfl
   · intro f hf
     rw[Ideal.mem_comap,Ideal.mem_span_singleton] at hf
     obtain⟨q,hq⟩:=hf
     have hq':π f=π R*q:=hq
     have hspan_le:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)≤C:=
      Ideal.span_mono (by intro x hx;rcases hx with rfl | rfl<;>simp)
     have hιπ_mem:ι2 (π f)∈C:=by
      rw[hq',map_mul,hιπ_free R hRZ hRE]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
     have:=Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
     rwa[sub_add_cancel] at this
  have hC_prime:C.IsPrime:=by
   rw[hC_eq]
   have:(Ideal.span {π R}).IsPrime:=
    (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
   exact Ideal.IsPrime.comap π.toRingHom
  have hsep_nC:sepH 1 R∉C:=by
   intro hmem
   rw[hC_eq,Ideal.mem_comap,Ideal.mem_span_singleton] at hmem
   obtain⟨q,hq⟩:=hmem
   have hq':π (sepH 1 R)=π R*q:=hq
   have hd1:(π (sepH 1 R)).degreeOf 1<(π R).degreeOf 1:=by
    have hEq:π (sepH 1 R)=MvPolynomial.pderiv 1 (π R):=by
     rw[show sepH 1 R=MvPolynomial.pderiv 1 R by simp[sepH]]
     rw[R.as_sum,map_sum,map_sum,map_sum,map_sum]
     refine Finset.sum_congr rfl fun m hm=> ?_
     have hmon:MvPolynomial.monomial m (R.coeff m) =
       MvPolynomial.C (R.coeff m)*MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1:=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
       Fin.prod_univ_four,hRE m hm,hRZ m hm,pow_zero,pow_zero,mul_one,mul_one,mul_assoc]
     rw[hmon]
     simp[π,Derivation.leibniz,MvPolynomial.pderiv_X]
    rw[hEq]
    have hpos1:0<(π R).degreeOf 1:=by
     by_contra h0;push Not at h0
     have hz:MvPolynomial.pderiv 1 (π R)=0:=by
      ext e;rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero]
      have:e+Finsupp.single 1 1∉(π R).support:=by
       intro hmem'
       have:=MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
       simp at this;omega
      rw[MvPolynomial.notMem_support_iff.mp this];simp
     rw[←hEq] at hz
     have hsepZ:=isZFree_sepH 1 hRZ
     have hsepE:∀m∈(sepH 1 R).support,m 2=0:=by
      simp only[sepH, ↓reduceIte];exact EFree_pderiv hRE 1
     have:=hιπ_free (sepH 1 R) hsepZ hsepE
     rw[hz,map_zero] at this
     exact hsep0 (by simpa[sepH] using this.symm)
    rw[MvPolynomial.degreeOf_eq_sup,Finset.sup_lt_iff hpos1]
    intro e he
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at he
    have hne_c:(π R).coeff (e+Finsupp.single 1 1)≠0:=by
     intro h0;exact he (by simp[h0])
    have hle:=MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
    simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hle
    omega
   have hne_s:π (sepH 1 R)≠0:=by
    intro h0
    have hsepZ:=isZFree_sepH 1 hRZ
    have hsepE:∀m∈(sepH 1 R).support,m 2=0:=by
     simp only[sepH, ↓reduceIte];exact EFree_pderiv hRE 1
    have:=hιπ_free (sepH 1 R) hsepZ hsepE
    rw[h0,map_zero] at this
    exact hsep0 (by simpa[sepH] using this.symm)
   have hq_ne:q≠0:=fun h0=>hne_s (by rw[hq',h0,mul_zero])
   have hdeg_mul:=MvPolynomial.degreeOf_mul_eq (n:=1) hR_irr2.ne_zero hq_ne
   rw[←hq'] at hdeg_mul
   omega
  let cs:Fin 4→ Class4:= ![((d,d,0,d),0),UClass4,nag9,((d,d,0,d),0)]
  have hChD:Chamber4 (d,d,0,d):=by unfold Chamber4;dsimp only;omega
  have hcov:CoversCoords4 cs:=
   ⟨⟨2,by simp[cs,nag9]⟩,⟨2,by simp[cs,nag9]⟩,
    ⟨2,by simp[cs,nag9]⟩,⟨1,by simp[cs,UClass4]⟩⟩
  have hP0_prime:(Ideal.span ({MvPolynomial.X 3}:Set Poly4)).IsPrime:=
   (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
  have hX3_reg:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
    simp[MvPolynomial.X_ne_zero]))
  have hdim3:DimLE4 (Ideal.span ({MvPolynomial.X 3}:Set Poly4)) 3:=by
   simpa using dimLE4_after_section hX3_reg dimLE4_bot
  have hX2_nP0:MvPolynomial.X 2∉Ideal.span ({MvPolynomial.X 3}:Set Poly4):=by
   rw[Ideal.mem_span_singleton]
   intro ⟨q,hq⟩
   have:=congrArg (MvPolynomial.eval ![0,0,1,0]) hq
   simp at this
  have hP1_prime:(Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)).IsPrime:=by
   let π32:Poly4 →+* MvPolynomial (Fin 2) BaseField:=π.toRingHom
   have heq:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)=RingHom.ker π32:=by
    apply le_antisymm
    · rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π32,π]
    · intro f hf
      have h0:π f=0:=RingHom.mem_ker.mp hf
      have hsub:=hker_sub f
      rw[h0,map_zero,sub_zero] at hsub
      exact hsub
   rw[heq];exact RingHom.ker_isPrime π32
  have hX2_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3}:Set Poly4)) (MvPolynomial.X 2)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
  have hP1_eq:Ideal.span ({MvPolynomial.X 3}:Set Poly4)⊔Ideal.span {MvPolynomial.X 2} =
    Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4):=by
   rw[←Ideal.span_union];congr 1
  have hdim2:DimLE4 (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)) 2:=by
   rw[←hP1_eq];exact dimLE4_after_section hX2_reg hdim3
  have hR_nP1:R∉Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4):=by
   intro hmem
   have hker:π R=0:=by
    have hle:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)≤RingHom.ker π.toRingHom:=by
     rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π]
    exact RingHom.mem_ker.mp (hle hmem)
   exact hR_irr2.ne_zero hker
  have hR_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)) R):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
  have hC_sup:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)⊔Ideal.span {R}=C:=by
   dsimp only[C];rw[←Ideal.span_union];congr 1;ext x;simp[or_assoc,or_comm]
  have hdim1:DimLE4 C 1:=by
   rw[←hC_sup];exact dimLE4_after_section hR_reg hdim2
  have hdegC_le:curveDeg4 C ((d,d,0,d),0)≤(d:ℚ)^2:=by
   have hstep0:=naZ1 cs ⊥ ({0,2,3}:Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
    (MvPolynomial.X 3) (by simpa[cs] using na8F) hX3_reg
   have hstep1:=naZ1 cs (Ideal.span {MvPolynomial.X 3}) ({0,3}:Finset (Fin 4)) 2 (by decide)
    (by simpa using hdim3) (MvPolynomial.X 2) (by simpa[cs,nag9] using na1i) hX2_reg
   have hstep2:=naZ1 cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) ({0}:Finset (Fin 4)) 3 (by decide)
    (by simpa using hdim2) R (by simpa[cs] using hRcap) hR_reg
   rw[bot_sup_eq] at hstep0
   rw[hP1_eq] at hstep1
   rw[hC_sup] at hstep2
   have hbot:=na65 cs (fun i=>by fin_cases i<;>[exact hChD;exact chamber4_U;exact naW6;exact hChD])
   have hfin:insert (1:Fin 4) ({0,2,3}:Finset (Fin 4))=Finset.univ:=by decide
   have hins1:insert (2:Fin 4) ({0,3}:Finset (Fin 4))=({0,2,3}:Finset (Fin 4)):=by decide
   have hins2:insert (3:Fin 4) ({0}:Finset (Fin 4))=({0,3}:Finset (Fin 4)):=by decide
   rw[hfin] at hstep0;rw[hins1] at hstep1;rw[hins2] at hstep2
   have hcur:=na2I hdim1 (cs:=cs)
    (fun i=>by fin_cases i<;>[exact hChD;exact chamber4_U;exact naW6;exact hChD])
    (by
     have h1:cs 1=UClass4:=rfl
     have h2:cs 2=nag9:=rfl
     have h3:cs 3=((d,d,0,d),0):=rfl
     rw[h1,h2,h3]
     simp only[leClass4,leCap4,addClass4,addCap4,UClass4,nag9,unitClass4,unitCap4]
     omega)
   have hI4:I4 (cs 0) (cs 1) (cs 2) (cs 3)=(d:ℤ)^2:=by
    simp only[cs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
     Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,I4,UClass4,nag9,
     M4,M4Z,cap4Z]
    ring
   calc curveDeg4 C ((d,d,0,d),0)
     = mixedDeg4 cs C {0}:=hcur.symm
    _≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) {0,3}:=hstep2
    _≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0,2,3}:=hstep1
    _≤ mixedDeg4 cs ⊥ Finset.univ:=hstep0
    _=(I4 (cs 0) (cs 1) (cs 2) (cs 3):ℚ):=hbot
    _=(d:ℚ)^2:=by rw[hI4];push_cast;rfl
  have honC:∀γ∈Γ_R,C≤pointKer4 (lowerJetPoint M F γ):=by
   intro γ hγ
   rw[show C=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R} from rfl,Ideal.span_le]
   rintro f (rfl | rfl | rfl)
   · simp[pointKer4,RingHom.mem_ker,lowerJetPoint]
   · simp[pointKer4,RingHom.mem_ker,lowerJetPoint]
   · rw[SetLike.mem_coe,pointKer4,RingHom.mem_ker,eval_lowerJetPoint_eq_static M F γ hRZ hRE]
     exact honR γ hγ
  by_cases hconstY:∃c:BaseField,MvPolynomial.X 0-MvPolynomial.C c∈C
  · obtain⟨c,hc⟩:=hconstY
    have hc1:=static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _=>rfl) hsub honC
    have hC1:1≤Cstat k:=le_trans (by dsimp only[k,b7000];omega:1≤4*k) (le_max_left _ _)
    have hd2:1≤d^2:=by nlinarith
    exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
  · push Not at hconstY
    rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0,hγ0⟩
    · simp;positivity
    · have hdeg1:=one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
       (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
       (hconstY (lowerJetPoint M F γ0 0))
      have hcnt:=static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
       ⟨fun _=>hd1,fun h=>by omega⟩ hRcap (fun _=>hRE)
       (Ideal.subset_span (by simp)) hsep_nC
       (lowerJetPoint M F) (lowerJetPoint_injOn M F)
       (fun γ _ f hfZ hfE=>eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
       hdeg1 hsub honC
      exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(hlo:983≤M.overhead)(hhi:M.overhead≤5566)
  {d0:ℕ}(hdp:d0<p7000)
  {R:Poly4}(hRne:R≠0)(hRcap:HasCap4 R ((d0,d0,0,d0),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (staticJetPoint M F γ) R=0):
  (Γ_R.card:ℚ)≤550225*(d0:ℚ)^2:=by
 classical
 set k:=b7000+M.overhead
 have hC_le_cp:(Cstat k:ℚ)≤550225:=by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
 suffices hgen:∀(D:ℕ) (P:Poly4) (Γ_P:Finset K),
   P≠0→ P.totalDegree≤D→D<p7000 →
   IsZFree P→(∀m∈P.support,m 2=0) →
   Γ_P⊆Γ→(∀γ∈Γ_P,MvPolynomial.eval (staticJetPoint M F γ) P=0) →
   (Γ_P.card:ℚ)≤(Cstat k:ℚ)*(P.totalDegree:ℚ)^2 by
  have htd_le:R.totalDegree≤d0:=by
   refine Finset.sup_le fun m hm=> ?_
   have hm_cap:=hRcap m hm
   simp only[Support4Cap,Set.mem_ofPred_eq] at hm_cap
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_four];omega
  have hres:=hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
   (fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
  have htdQ:(R.totalDegree:ℚ)≤(d0:ℚ):=by exact_mod_cast htd_le
  calc (Γ_R.card:ℚ)≤(Cstat k:ℚ)*(R.totalDegree:ℚ)^2:=hres
   _≤(550225:ℚ)*(d0:ℚ)^2:=
     mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
 intro D
 induction D using Nat.strong_induction_on with
 | ind D ih=>
  intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
  by_cases htd0:P.totalDegree=0
  ·
   have hP_C:P=MvPolynomial.C (P.coeff 0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
   have hc0:P.coeff 0≠0:=fun h0=>hPne (by rw[hP_C,h0,map_zero])
   have hempty:Γ_P= ∅ := by
    rw[Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    have h0:=honP γ hγ
    rw[hP_C,MvPolynomial.eval_C] at h0
    exact hc0 h0
   simp only[hempty,Finset.card_empty,Nat.cast_zero]
   positivity
  · by_cases hirr:Irreducible P
    · have hPcap:HasCap4 P ((P.totalDegree,P.totalDegree,0,P.totalDegree),0):=by
       intro m hm
       have hdeg:m.degree≤P.totalDegree:=MvPolynomial.le_totalDegree hm
       rw[Finsupp.degree_eq_sum,Fin.sum_univ_four] at hdeg
       simp only[Support4Cap,Set.mem_ofPred_eq]
       have h2:=hPE m hm;have h3:=hPZ m hm
       omega
      exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
       hirr hPcap hPsub honP
    ·
     have hnu:¬ IsUnit P:=by
      intro hu
      obtain⟨u,hu⟩:=hu
      have h1:(P*(u⁻¹:Poly4ˣ)).totalDegree=0:=by
       rw[←hu,Units.mul_inv];simp
      rw[MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
      omega
     have hfac:∃A B:Poly4,P=A*B∧ ¬ IsUnit A∧ ¬ IsUnit B:=by
      rw[irreducible_iff] at hirr
      push Not at hirr
      exact hirr hnu
     obtain⟨A,B,hAB,hAnu,hBnu⟩:=hfac
     have hAne:A≠0:=fun h0=>hPne (by rw[hAB,h0,zero_mul])
     have hBne:B≠0:=fun h0=>hPne (by rw[hAB,h0,mul_zero])
     have hAtd_pos:0<A.totalDegree:=by
      by_contra h0;push Not at h0
      have hAC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hAnu (by rw[hAC];exact(isUnit_iff_ne_zero.mpr (fun h=>hAne (by rw[hAC,h,map_zero]))).map MvPolynomial.C)
     have hBtd_pos:0<B.totalDegree:=by
      by_contra h0;push Not at h0
      have hBC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hBnu (by rw[hBC];exact(isUnit_iff_ne_zero.mpr (fun h=>hBne (by rw[hBC,h,map_zero]))).map MvPolynomial.C)
     have htd_add:P.totalDegree=A.totalDegree+B.totalDegree:=by
      rw[hAB];exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
     have hdeg_add_var:∀i:Fin 4,(A*B).degreeOf i=A.degreeOf i+B.degreeOf i:=
      fun i=>MvPolynomial.degreeOf_mul_eq hAne hBne
     have hP3:P.degreeOf 3=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPZ n hn))
     have hP2:P.degreeOf 2=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPE n hn))
     have hAZ:IsZFree A:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hBZ:IsZFree B:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hAE:∀m∈A.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     have hBE:∀m∈B.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     let Γ_A:=Γ_P.filter fun γ=>MvPolynomial.eval (staticJetPoint M F γ) A=0
     let Γ_B:=Γ_P.filter fun γ=>MvPolynomial.eval (staticJetPoint M F γ) B=0
     have hcov:Γ_P⊆Γ_A ∪ Γ_B:=by
      intro γ hγ
      have h0:=honP γ hγ
      rw[hAB,map_mul] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h2⟩)
     have hcard_le:Γ_P.card≤Γ_A.card+Γ_B.card:=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
     have hA_cnt:=ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     have hB_cnt:=ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     calc (Γ_P.card:ℚ)≤(Γ_A.card:ℚ)+(Γ_B.card:ℚ):=by exact_mod_cast hcard_le
      _≤(Cstat k:ℚ)*(A.totalDegree:ℚ)^2+(Cstat k:ℚ)*(B.totalDegree:ℚ)^2:=
        add_le_add hA_cnt hB_cnt
      _≤(Cstat k:ℚ)*((A.totalDegree:ℚ)+(B.totalDegree:ℚ))^2:=by
        have hnnC:(0:ℚ)≤(Cstat k:ℚ):=Nat.cast_nonneg _
        have hnnAB:(0:ℚ)≤2*(A.totalDegree:ℚ)*(B.totalDegree:ℚ):=by positivity
        nlinarith
      _=(Cstat k:ℚ)*(P.totalDegree:ℚ)^2:=by rw[htd_add];push_cast;rfl
end
end
end Atlas71.Static72
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- AtlasStaticPlane71 -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (nad8 naD6 na2w)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static72
variable{Q:Poly4}{H₀:Flow.Raw}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
structure Span72(h:ℕ):Prop where
 low:1108≤h
 high:h≤5566
theorem ns2k(pk:Ruling.Tuned.Agreement g w₀ Γ h):
  ∃M:Data71, ∃D:Decode M Γ,M.overhead=h∧D.scalar=g:=by
 obtain⟨r,B,V,F,a,hC,hR,he⟩:=pk
 have hd:∀z∈Γ,(g z).natDegree≤131071+h:=by
  intro z hz
  have hb:=hC.degree z hz
  omega
 exact⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem nl1H(M:Data71)(D:Decode M Γ)(hd:D.scalar=g)
  (w₀ z:K)(hs:∀m∈Q.support,m 3=0):
  eval (staticJetPoint M D z) Q=eval (physicalPoint g w₀ z) (rename Fin.castSucc Q):=by
 rw[eval_four,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
 refine sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · rfl
 change _^m 3=_^m 3
 rw[hs m hm,pow_zero,pow_zero]
theorem nbe5(pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h)(hs:Γ'⊆Γ)
  (hn:F≠0)(hw:degreeOf 2 F=0)(hf:Fixed F)(hd:planeX F<p7000)
  (hz:∀z∈Γ',aeval (point g w₀ z) F=0):
  (Γ'.card:ℚ)≤550225*(planeX F:ℚ)^2:=by
 obtain⟨H,q⟩:=Flow.choose_lift hn
 obtain⟨Q,hQ⟩:=q.four hf.2
 have he:Q≠0:=by intro hh;rw[hh,map_zero] at hQ;exact q.live hQ.symm
 have hc:=q.fourCap hQ le_rfl hw hf.1
 obtain⟨M,D,hm,hD⟩:=ns2k pk
 apply static_lower_count M D (hm.symm ▸ (show 983≤h by have:=ht.low;omega)) (hm.symm ▸ ht.high) hd he hc hs
 intro z h'
 rw[nl1H M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
 exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- AtlasStaticRate71 -/
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
set_option backward.isDefEq.respectTransparency false
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable{H:Raw}{f:JetRing}{g:Decoders}{s:K}{t Γ:Finset K}
variable{J:Ideal JetRing}{d w h:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem static_limit(hf:staticFee slots (fromJet f)≤247000):f.totalDegree<p7000:=by
 have hh:=(static_width_bound f).trans hf
 have hk:(f.totalDegree:ℚ)<2130706433:=by
  norm_num[Link.c,θ] at hh
  linarith
 exact_mod_cast hk
theorem partial_free(hw:0<degreeOf 2 f)(hd:f.totalDegree<p7000):
  pderiv 2 f∉Ideal.span {f}:=by
 have hn:pderiv 2 f≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
 rw[Ideal.mem_span_singleton]
 exact fun h=>(partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
theorem large_stage(hw:0<degreeOf 2 f):
  mixed (Ideal.span {f}) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
   16*staticFee slots (fromJet f)^3/Dual.V^2:=by
 have hn:f≠0:=by rintro rfl;simp at hw
 apply(stage_cut (depth_live hw) (le_max_right ..) hn (depth_mem f)).trans
 rw[Nat.cast_max,depth_fee]
 exact stage_arithmetic (depth_index f) le_rfl
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable{H:Raw}{f e:JetRing}{g:Decoders}{s z:K}{t Γ Δ:Finset K}
variable{J:Ideal JetRing}{d w h n a:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
variable{A B:MvPolynomial (Fin 3) BaseField}
variable{D:Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
/- AtlasStoneJet71 -/
section
abbrev RawJet:=MvPolynomial (Fin 3) BaseField
def rawPart(i:Fin 5):Fin 3:=if h:i.val<3 then ⟨i.val,h⟩ else 0
theorem retract(f:JetRing):rename rawPart (fromJet f)=f:=by
 have he:rawPart ∘ xSlot slots=id:=by funext i;fin_cases i<;>rfl
 rw[fromJet,rename_rename,he,rename_id];rfl
theorem jet_prime(hp:Prime (fromJet f)):Prime f:=by
 apply Dew71.descend_prime fromJet.toRingHom hp
 intro q hq
 have hh:rename rawPart (fromJet f)∣rename rawPart (fromJet q):=map_dvd _ hq
 rwa[retract,retract] at hh
theorem raw_exists(he:includeRaw H=fromJet f):∃A:RawJet,wide₃ A=f:=by
 refine⟨rename rawPart H,?_⟩
 rw[map_rename]
 change rename rawPart (includeRaw H)=_
 rw[he,retract]
def pj(g:Decoders)(s z:K):Fin 3→BaseField:=physicalPoint g s z ∘ xSlot slots
theorem jet_eval(A:RawJet):
  aeval (jets g s z) (wide₃ A)=algebraMap BaseField Ω (eval (pj g s z) A):=by
 rw[aeval_eq_eval,map_eval]
 rfl
theorem two_base:(2:BaseField)≠0:=by
 exact fun h=>Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by decide:2<2130706433)
  ((CharP.cast_eq_zero_iff BaseField 2130706433 2).mp (by simpa using h))
theorem field_pj(hD:D.g=g)(s z:K):
  Dew71.fieldJet BaseField ρ₀ D z=fun i=>Dew71.stepSize 2 i*pj g s z i:=by
 subst g
 funext i
 fin_cases i
 · exact(one_mul _).symm
 · exact(one_mul _).symm
 change bX (liftPoly (D.g z)).derivative.derivative=2*bX (Polynomial.hasseDeriv 2 _)
 rw[←two_mul_hasse2,map_mul,map_ofNat]
theorem adjusted_eval(hD:D.g=g)(s z:K)(A:RawJet):
  eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A)=eval (pj g s z) A:=by
 rw[Dew71.adjust_eval,field_pj hD s z]
 have he:(fun i=>Dew71.stepSize x₀ i*(Dew71.stepSize 2 i*pj g s z i))=pj g s z:=by
  funext i
  rw[←mul_assoc]
  unfold Dew71.stepSize
  split<;>simp[two_base]
 rw[he]
theorem adjusted_zero(hD:D.g=g)(hA:wide₃ A=f)
  (hz:aeval (jets g s z) f=0):
  eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A)=0:=by
 rw[adjusted_eval hD s z]
 rwa[←hA,jet_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hz
theorem adjusted_deriv(hD:D.g=g)(hA:wide₃ A=f)
  (hz:aeval (jets g s z) (pderiv 2 f)≠0):
  eval (Dew71.fieldJet BaseField ρ₀ D z) (pderiv 2 (Dew71.adjust x₀ A))≠0:=by
 rw[Dew71.adjust_deriv,map_mul,eval_C,adjusted_eval hD s z]
 rw[←hA,pderiv_map,jet_eval] at hz
 exact mul_ne_zero (inv_ne_zero two_base) (fun h=>hz (by rw[h,map_zero]))
theorem proper_lift(hD:D.g=g)(s:K)(hA:wide₃ A=f)
  (he:Dew71.ProperThrough (Dew71.adjust x₀ A) (Dew71.fieldJet BaseField ρ₀ D) Γ):
  ∃Q:JetRing, ¬f∣Q∧Q.totalDegree≤500∧ ∀z∈Γ,aeval (jets g s z) Q=0:=by
 obtain⟨Q,hq,hd,hu⟩:=he
 refine⟨wide₃ (Dew71.adjust 2 Q),?_,?_,?_⟩
 · rw[←hA]
   intro h
   have hh:=map_dvd (Dew71.adjust x₀) (Dew71.descend_dvd h)
   rw[Dew71.adjust_inverse (mul_inv_cancel₀ two_base)] at hh
   exact hq hh
 · rwa[Dew71.base_total,Dew71.adjust_total (mul_inv_cancel₀ two_base)]
 intro z hz
 have hh:=hu z hz
 rw[field_pj hD s z] at hh
 rw[jet_eval,Dew71.adjust_eval,hh,map_zero]
end
/- AtlasStoneRegular71 -/
section
theorem short_limits(hf:staticFee slots (fromJet f)<11):
  f.totalDegree≤204∧depth f≤40:=by
 have h₁:=(static_width_bound f).trans_lt hf
 rw[depth_fee] at hf
 have h₂:=((depth_index f).jet_ge Dual.slope).trans_lt hf
 norm_num[Link.c,Plane.a,θ] at h₁ h₂
 have h₃:(f.totalDegree:ℚ)<205:=by linarith only[h₁]
 have h₄:(depth f:ℚ)<41:=by linarith only[h₂]
 have he:f.totalDegree<205:=by exact_mod_cast h₃
 have he':depth f<41:=by exact_mod_cast h₄
 omega
theorem adjust_weights(hA:wide₃ A=f):
  WeightCap Fin.val (depth f) (Dew71.adjust x₀ A):=by
 intro x hx
 rw[Dew71.index_sum]
 exact le_sup (f:=idxF threeSlots)
  (show x∈f.support by rw[←hA,Dew71.base_support];exact Dew71.adjust_support _ _ hx)
theorem regular_fork(hD:D.g=g)(hs:Γ⊆D.labels)(hw:Dew71.Window D a)
  (hf:staticFee slots (fromJet f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:includeRaw H=fromJet f)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)(hb:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)≠0):
  (∃Q:JetRing, ¬f∣Q∧Q.totalDegree≤500∧ ∀z∈Γ,aeval (jets g s z) Q=0) ∨
  (Γ.card:ℚ)≤a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2):=by
 obtain⟨A,hA⟩:=raw_exists he
 obtain⟨ht,hu⟩:=short_limits hf
 have hq:Prime A:=Dew71.base_prime (F:=Ω) (by rwa[hA])
 have hq':=Dew71.adjust_prime (inv_mul_cancel₀ two_base) hq
 have hd:(Dew71.adjust x₀ A).totalDegree=f.totalDegree:=by
  rw[Dew71.adjust_total (inv_mul_cancel₀ two_base),←hA,Dew71.base_total]
 have h₁:1≤f.totalDegree:=hv.trans_le (degreeOf_le_totalDegree ..)
 have h₂:=depth_limit f
 letI:Infinite BaseField:=Infinite.of_injective bX (IsFractionRing.injective ..)
 have h₃:=Dew71.field_bound hw hq' (depth_live hv) hu (adjust_weights hA)
  (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (c:=staticFee slots (fromJet f))
  (by rw[depth_fee,hd]) hs
  (fun z h=>adjusted_zero hD hA (hz z h))
  (fun z h=>adjusted_deriv hD hA (hb z h))
 exact h₃.imp_left (proper_lift hD s hA)
end
/- AtlasStoneVisible71 -/
section
variable{Q:JetRing}
theorem stage_in(hv:1≤w)(hd:w≤d)(hq:Q.totalDegree≤500):
  Q∈(stage d w)^500:=by
 have hu (i:Fin 3):MvPolynomial.X i∈stage d w:=by
  rw[stage_box]
  exact box_X threeSlots (fun i=>Fin.elim0 i) (by omega) (by omega) _
 exact Dew71.tile_map (stage d w) (AlgHom.id Ω JetRing) (stage_good d w).1 hu hq
theorem surf_dim(hp:Prime f):dim (Ideal.span {f})=2:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
  (Ideal.isPrime_span_singleton_of_prime hp).ne_top
 rw[Nat.card_fin] at hd
 exact Nat.succ.inj hd
theorem jet_sites(hz:∀z∈Γ,aeval (jets g s z) f=0):
  ∀z∈Γ,jets g s z∈zeroLocus Ω (Ideal.span {f}):=by
 intro z h p hp
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
 rw[map_mul,hz z h,zero_mul]
theorem visible_proper(hp:Prime f)(hw:0<degreeOf 2 f)
  (he:includeRaw H=fromJet e)(hc:Bound H (extent f) (depth f) ![0,0])
  (hq:¬f∣Q)(hd:Q.totalDegree≤500)(hm:e=f∨e=Q)
  (hg:Agreement g s t h)(hh:h≤5566)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)
  (ht:∀z∈Γ,aeval (jets g s z) Q=0)
  (hv:∀z∈Γ,visible e (jets g s z)):
  (Γ.card:ℚ)≤66004*500*(16*staticFee slots (fromJet f)^3/V^2):=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hp
 have hn:=surf_dim hp
 have hu:Q∉Ideal.span {f}:=fun he=>hq (Ideal.mem_span_singleton.mp he)
 obtain⟨L,hL⟩:=proper_cut (n:=1) hi hu hn
 let M:=stage (extent f) (depth f)
 have hgood:Good M:=stage_good ..
 have hl:ProperList [M]:=by simpa[ProperList] using hgood
 have hw':=depth_live hw
 have he':depth f≤extent f:=le_max_right ..
 have hc':∀I∈L,mass (jets g s) Γ 1 I≤66004*mixed I [M]:=by
  intro I h
  obtain⟨hi',hj,hq',hd'⟩:=hL.has I h
  apply visible_curve hw' he' he hc hi' hd' _ hg hh hs hv
  rcases hm with rfl|rfl
  · exact hj (Ideal.mem_span_singleton_self _)
  exact hq'
 have hh':=mass_cut hL hl rfl (hgood.pow 500) (stage_in hw' he' hd) hc' (by norm_num)
  (fun z h=>thick_one.mpr (ht z h))
 rw[Nat.cast_one,one_mul,mixed_pow hl hn.le hgood,Nat.cast_ofNat] at hh'
 have hb:=mass_card hi hn (jet_sites hz)
 have h₁:mixed (Ideal.span {f}) [M,M]≤16*staticFee slots (fromJet f)^3/V^2:=
  large_stage hw
 linarith only[h₁,hb,hh']
end
/- AtlasStonePrice71 -/
section
def trimRate(a:ℕ):=((a:ℚ)*(a+1)+500000)*4/V^2
theorem size_floor(hw:0<degreeOf 2 f):(1:ℚ)≤f.totalDegree:=by
 exact_mod_cast (show 1≤f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
theorem trim_nums{b x u v:ℚ}(ha:75184≤a)(hb:1≤b)
  (he:Link.c θ*b≤x)
  (h:(u≤66004/4*(16*x^3/V^2)+b^2∧v≤a*(a+1:ℚ)*(4*x^3/V^2)) ∨
    (u≤550225*b^2∧v≤66004*500*(16*x^3/V^2))):
  u+v≤trimRate a*x^3:=by
 have hh:=pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
  (zero_le_one.trans hb)) he 3
 have hx:b^2≤b^3:=by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
 have hy:(75184:ℚ)≤a:=by exact_mod_cast ha
 have hz:(5650000000:ℚ)≤a*(a+1:ℚ):=by nlinarith
 have hn:0≤x:=(mul_nonneg (Link.c_pos Dual.slope).le (zero_le_one.trans hb)).trans he
 have hr:=mul_le_mul_of_nonneg_right hz (pow_nonneg hn 3)
 norm_num[trimRate,Link.c,θ,V] at hh h ⊢
 rcases h with h | h<;>linarith only[h.1,h.2,hh,hx,sq_nonneg b,hr]
theorem proper_num{x:ℚ}(ha:75184≤a)(hx:0≤x):
  66004*500*(16*x^3/V^2)≤a*(a+1:ℚ)*(4*x^3/V^2):=by
 have hy:(75184:ℚ)≤a:=by exact_mod_cast ha
 have hz:(66004*2000:ℚ)≤a*(a+1:ℚ):=by nlinarith
 have hh:=mul_le_mul_of_nonneg_right hz (show 0≤4*x^3/V^2 by positivity)
 exact le_trans (le_of_eq (by ring)) hh
theorem regular_price(hD:D.g=g)(hs:Γ⊆D.labels)(hw:Dew71.Window D a)
  (hf:staticFee slots (fromJet f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:includeRaw H=fromJet f)
  (hg:Agreement g s D.labels h)(hh:h≤5566)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)(hb:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)≠0):
  (Γ.card:ℚ)≤a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2):=by
 rcases regular_fork hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
 · have ht':∀z∈Γ,visible f (jets g s z):=fun z h=>⟨1,hb z h⟩
   exact(visible_proper hp hv he (static_bound he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
    (proper_num hw.allow (area_pos ..))
 exact hu
end
/- AtlasStoneRaw71 -/
section
theorem raw_price(hD:D.g=g)(hs:Γ⊆D.labels)(hw:Dew71.Window D a)
  (hf:staticFee slots (fromJet f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:includeRaw H=fromJet f)(hg:Agreement g s D.labels h)(hh:h≤5566)
  (hz:∀z∈Γ,aeval (jets g s z) f=0):
  (Γ.card:ℚ)≤trimRate a*staticFee slots (fromJet f)^3:=by
 let test z:=aeval (jets g s z) (pderiv 2 f)=0
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hw':=depth_live hv
 have he':depth f≤extent f:=le_max_right ..
 have hc:=static_limit (hf.le.trans (by norm_num))
 have hn:=partial_free hv hc
 have hi:=Ideal.isPrime_span_singleton_of_prime hp
 have ht:∀z∈U,aeval (point g s z) (pderiv 2 (includeRaw H))=0:=by
  intro z h
  rw[he,show pderiv 2 (fromJet f)=fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
   partials_eval]
  exact(mem_filter.mp h).2
 have hl₀:=singular_price hw' he' he (static_bound he) hi (surf_dim hp) rfl hn hc hg hh
  (hU.trans hs) (fun z h=>jet_sites hz z (hU h)) ht
 have hl₁:=regular_price hD (hW.trans hs) hw hf hp hv he hg hh
  (fun z h=>hz z (hW h)) (fun z h=>(mem_filter.mp h).2)
 have hm:=hl₀.trans (add_le_add_left
  (mul_le_mul_of_nonneg_left (large_stage hv) (show(0:ℚ)≤66004/4 by norm_num)) _)
 refine le_trans (le_of_eq ?_) (trim_nums hw.allow (size_floor hv) (static_width_bound f)
  (Or.inl ⟨hm,hl₁⟩))
 exact_mod_cast (card_filter_add_card_filter_not test).symm
end
/- AtlasStoneFlat71 -/
section
theorem plane_price(hg:Agreement g s t h)(hh:Span72 h)(hs:Γ⊆t)
  (he:e≠0)(hw:degreeOf 2 e=0)(hd:e.totalDegree<p7000)
  (hz:∀z∈Γ,aeval (jets g s z) e=0):
  (Γ.card:ℚ)≤550225*(e.totalDegree:ℚ)^2:=by
 have hn:fromJet e≠0:=(map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr he
 have hw':degreeOf 2 (fromJet e)=0:=by
  change degreeOf (xSlot slots 2) (rename (xSlot slots) e)=0
  rwa[degreeOf_rename_of_injective jet_inj]
 rw[←jet_width e]
 exact nbe5 hg hh hs hn hw' (fixed_jet e) (by rwa[jet_width])
  (fun z h=>by rw[partials_eval];exact hz z h)
theorem partial_terminal(he:e≠0)(hd:e.totalDegree<p7000):
  ∃i,partials e i≠0∧degreeOf 2 (partials e i)=0 ∧
   (partials e i).totalDegree≤e.totalDegree:=by
 induction heq₀:e.totalDegree using Nat.strong_induction_on generalizing e with
 | ind n ih=>
  by_cases hu:degreeOf 2 e=0
  · exact⟨0,he,hu,heq₀.le⟩
  have hn:pderiv 2 e≠0:=
   pderiv_ne_zero_of_natCast_ne_zero _ _
    (nat_ne (Nat.pos_of_ne_zero hu) ((degreeOf_le_totalDegree ..).trans_lt hd))
  have hp:=partial_smaller hn
  obtain⟨i,hi,hj,hk⟩:=ih _ (hp.trans_eq heq₀) hn (hp.trans hd) rfl
  have heq (m:ℕ):partials e (m+1)=partials (pderiv 2 e) m:=by
   induction m with
   | zero=>rfl
   | succ m h=>exact congrArg (pderiv 2) h
  exact⟨i+1,by rw[heq];exact hi,by rw[heq];exact hj,
   by rw[heq];exact hk.trans (hp.trans_eq heq₀).le⟩
theorem missing_price(hg:Agreement g s t h)(hh:Span72 h)(hs:Γ⊆t)
  (he:e≠0)(hd:e.totalDegree<p7000)
  (hz:∀z∈Γ,¬ visible e (jets g s z)):
  (Γ.card:ℚ)≤550225*(e.totalDegree:ℚ)^2:=by
 obtain⟨i,hi,hj,hk⟩:=partial_terminal he hd
 refine(plane_price hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
 · intro z h
   exact not_ne_iff.mp (fun hn=>hz z h ⟨i,hn⟩)
 gcongr
end
/- AtlasStoneDescent71 -/
section
theorem extract_fixed(l:Lift (fromJet f) H):∃e:JetRing,includeRaw H=fromJet e:=by
 have hv (i:Fin 5) (h:degreeOf i (fromJet f)=0):degreeOf i (includeRaw H)=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  exact fun m h'=>degreeOf_le_iff.mp h.le m (l.small h')
 have hh:Fixed (includeRaw H):=⟨hv _ (fixed_jet f).1,hv _ (fixed_jet f).2⟩
 obtain⟨e,he⟩:=hh.of_jet
 exact⟨e,he.symm⟩
theorem extract_size(l:Lift (fromJet f) H)(he:includeRaw H=fromJet e):
  e.totalDegree≤f.totalDegree∧Bound H (extent f) (depth f) ![0,0]:=by
 have hm:fromJet f∈boxSpace slots Ω (extent f) (depth f) ![0,0]:=by
  rw[fromJet_mem];exact depth_mem f
 constructor
 · rw[←jet_width,←jet_width,←he]
   exact Finset.sup_mono l.small
 rw[bound_raw,boxSpace,mem_restrictSupport_iff]
 rw[boxSpace,mem_restrictSupport_iff] at hm
 exact fun _ hx=>hm (l.small hx)
theorem extract_zero(l:Lift (fromJet f) H)(he:includeRaw H=fromJet e)
  (hz:aeval (point g s z) (fromJet f)=0):aeval (jets g s z) e=0:=by
 rw[←partials_eval,←he,raw_eval,l.zeros _ _ _ hz,map_zero]
theorem descent_price(hg:Agreement g s t h)(hh:Span72 h)(hs:Γ⊆t)
  (hf:staticFee slots (fromJet f)<11)(hp:Prime f)(hv:0<degreeOf 2 f)
  (l:Lift (fromJet f) H)(he:includeRaw H=fromJet e)(hq:¬ f∣e)
  (hz:∀z∈Γ,aeval (point g s z) (fromJet f)=0)(ha:75184≤a):
  (Γ.card:ℚ)≤trimRate a*staticFee slots (fromJet f)^3:=by
 let test z:= ¬visible e (jets g s z)
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 obtain⟨hd,hc⟩:=extract_size l he
 have hn:e≠0:=fun h=>hq (h ▸ dvd_zero _)
 have hl₀:=missing_price hg hh (hU.trans hs) hn
  (hd.trans_lt (static_limit (hf.le.trans (by norm_num)))) (fun _ h=>(mem_filter.mp h).2)
 have hl₀':(U.card:ℚ)≤550225*(f.totalDegree:ℚ)^2:=hl₀.trans (by gcongr)
 have hl₁:=visible_proper hp hv he hc hq (hd.trans ((short_limits hf).1.trans (by decide)))
  (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h=>by rw[←partials_eval];exact hz z (hW h))
  (fun z h=>extract_zero l he (hz z (hW h))) (fun z h=>not_not.mp (mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (trim_nums ha (size_floor hv) (static_width_bound f)
  (Or.inr ⟨hl₀',hl₁⟩))
 exact_mod_cast (card_filter_add_card_filter_not test).symm
end
/- AtlasStoneAll71 -/
section
theorem scaled_support{u:Ω}(hu:u≠0)(f:JetRing):
  (C u*f).support=f.support:=by
 ext m
 rw[mem_support_iff,mem_support_iff,coeff_C_mul]
 exact⟨right_ne_zero_of_mul,fun h=>mul_ne_zero hu h⟩
theorem scaled_area{u:Ω}(hu:u≠0)(f:JetRing):
  staticFee slots (fromJet (C u*f))=staticFee slots (fromJet f):=by
 rw[staticFee,staticFee,jet_weight,jet_weight,jet_index_weight,jet_index_weight]
 simp only[wt,scaled_support hu]
theorem static_W(hD:D.g=g)(hs:Γ⊆D.labels)(hw:Dew71.Window D a)
  (hf:staticFee slots (fromJet f)<11)(hp:Prime (fromJet f))(hv:0<degreeOf 2 f)
  (hg:Agreement g s D.labels h)(hh:Span72 h)
  (hz:∀z∈Γ,aeval (point g s z) (fromJet f)=0):
  (Γ.card:ℚ)≤trimRate a*staticFee slots (fromJet f)^3:=by
 obtain⟨H,l⟩:=choose_lift hp.ne_zero
 obtain⟨e,he⟩:=extract_fixed l
 by_cases hq:f∣e
 case neg=>exact descent_price hg hh hs hf (jet_prime hp) hv l he hq hz hw.allow
 obtain⟨u,hu,hu'⟩:=l.proportional (by rw[he];exact map_dvd fromJet hq)
 have hq':Prime (C u*f):=
  (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (jet_prime hp)
 have he':includeRaw H=fromJet (C u*f):=by rw[map_mul,fromJet,rename_C];exact hu'
 have hv':0<degreeOf 2 (C u*f):=by
  rw[degreeOf_eq_sup,scaled_support hu,←degreeOf_eq_sup];exact hv
 have hz':∀z∈Γ,aeval (jets g s z) (C u*f)=0:=by
  intro z h
  rw[map_mul,←partials_eval g s z f,hz z h,mul_zero]
 rw[←scaled_area hu]
 exact raw_price hD hs hw (by rwa[scaled_area hu]) hq' hv' he' hg hh.high hz'
theorem static_jet(hD:D.g=g)(hs:Γ⊆D.labels)(hw:Dew71.Window D a)
  (hf:staticFee slots (fromJet f)<11)(hp:Prime (fromJet f))
  (hg:Agreement g s D.labels h)(hh:Span72 h)
  (hz:∀z∈Γ,aeval (point g s z) (fromJet f)=0):
  (Γ.card:ℚ)≤trimRate a*staticFee slots (fromJet f)^3:=by
 rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
 case inr=>exact static_W hD hs hw hf hp hv hg hh hz
 have hq:=jet_prime hp
 have hm:1≤f.totalDegree:=by
  by_contra! ht
  obtain he:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
  have hn:f.coeff 0≠0:=fun h=>hq.ne_zero (he.trans (by rw[h,map_zero]))
  exact hq.not_isUnit (by rw[he];exact(isUnit_iff_ne_zero.mpr hn).map C)
 have ha:=plane_price hg hh hs hq.ne_zero hv (static_limit (hf.le.trans (by norm_num)))
  (fun z h=>by rw[←partials_eval];exact hz z h)
 have hn:0≤ staticFee slots (fromJet f):=area_pos ..
 have hx:=trim_nums hw.allow (by exact_mod_cast hm) (static_width_bound f)
  (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
 rwa[add_zero] at hx
end
/- AtlasStoneFinal71 -/
section
open Iris71.Certificate.Data
theorem static_choice(p:Agreement g s t h)(ht:264940000000000000=t.card)
  (hw:(h≤1416∧a=76142)∨(h≤1801∧a=76914)∨(h≤5566∧a=84443)):
  ∃D:Dew71.Family,D.g=g∧D.labels=t∧Dew71.Window D a:=by
 obtain⟨r,B,U,F,b,q,hm,hd⟩:=p
 let m:=if a=76142 then 19030 else if a=76914 then 19223 else 21105
 have hl:19030≤ m:=by unfold m;split_ifs<;>decide
 have hu:m≤21105:=by unfold m;split_ifs<;>decide
 have hf:∀{z},z∈t→(g z).natDegree≤94427+2*m:=by
  intro z hz
  refine(q.degree z hz).trans ?_
  unfold m
  split_ifs<;>omega
 have htight:∀{z},z∈t→(g z).natDegree≤136637:=by
  intro z hz
  exact(q.degree z hz).trans (by omega)
 refine⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
 change (m=19030∧a=76142)∨(m=19223∧a=76914)∨(m=21105∧a=84443)
 unfold m
 split_ifs<;>omega
theorem static_tuned(p:Agreement g s t h)(ht:264940000000000000=t.card)(hh:Span72 h)
  {F:R}(hp:Prime F)(hf:Fixed F)(hc:staticFee slots F<11)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤trimRate 84443*staticFee slots F^3:=by
 obtain⟨D,hD,rfl,hw⟩:=static_choice (a:=84443) p ht (.inr (.inr ⟨hh.high,rfl⟩))
 obtain⟨f,rfl⟩:=hf.of_jet
 exact static_jet hD hs hw hc hp p hh hz
end
end
end Iris71.Geo.Ruling.Tuned
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable{h:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem fixed_rate(x y:ℚ)(hx:0≤x)(hl:x<110/10)(hy:95/100≤y):
  trimRate 84443*x^3≤y*(1/20*(444/100*x))*Settlement.scale:=by
 have h:0≤trimRate 84443:=by norm_num[trimRate,Dual.V]
 have h₁:=mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
 have h₂:=mul_le_mul_of_nonneg_right hy hx
 norm_num[trimRate,Dual.V,Settlement.scale] at h₁ ⊢
 linarith only[h₁,h₂,hx]
theorem fixed_budget(hs:Iris71.Geo.DivisorBox.Roots A₀ φ)(he:∀P∈A₀,DivisorBox.Early N (z*unitC C) P)
  (th:Bounded N (z*unitC C) G C)(hl:0<E)(hu:E≤20)
  (sel:Assignment N C z g w Γ cut)(hs₀:Δ⊆Γ)(hm:∀v∈Δ,cut v∈A₀)
  (hf:∀P∈A₀,Fixed (φ P))(u:Agreement g w Γ h)(hh:Span72 h)
  (hn:264940000000000000=Γ.card)(y:ℚ)(hy:95/100≤y):
  (Δ.card:ℚ)/Settlement.scale≤y * ∑P∈A₀,divWeight E P:=by
 have hx:=stationary_sum hs he th
 rw[hs.total] at hx
 have hh₀ (P:Ideal R) (_:P∈A₀):0≤ staticFee slots (φ P):=area_pos _ _
 have hy₀:0≤y:=by linarith
 have hb:=fee_budget hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
 apply(div_le_iff₀ (show 0<Settlement.scale by norm_num[Settlement.scale])).mpr
 rw[seed_sum hs,mul_sum,mul_sum,sum_mul,←fiber_sum Δ cut hm]
 refine sum_le_sum fun P hP=> ?_
 have hz:=hh₀ P hP
 have hsmall:=(single_le_sum hh₀ hP).trans_lt hx
 have hin:φ P∈P:=by
  have h:φ P∈Ideal.span ({φ P}:Set R):=Ideal.subset_span (Set.mem_singleton _)
  rwa[←hs.span P hP] at h
 have hon:On g w P (fiber Δ cut P):=by
  intro v hv F hF
  obtain⟨h,he⟩:=fiber_mem.mp hv
  rw[←he] at hF
  exact sel.onMark v (hs₀ h) hF
 have hfit:=static_tuned u hn hh (hs.prime P hP) (hf P hP) (hsmall.trans_le (by norm_num))
  (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv=>hon v hv _ hin)
 refine(hfit.trans (fixed_rate _ y hz hsmall hy)).trans ?_
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)) hy₀)
  (by norm_num[Settlement.scale])
def loadFour(Γ:Finset K)(cut:K→Ideal R)(E:ℚ):=
 ∑P∈(divisors Γ cut).image cut,divWeight E P
theorem divisor_total(ss:WindowSurvey N G C E rows)(b:Bounded N (z*unitC C) G C)
  (sel:Assignment N C z g w Γ cut)(u:Agreement g w Γ h)(hh:Span72 h)
  (hn:264940000000000000=Γ.card)(hu:E≤20)
  (d:Settlement.Frame)(hp:95/100≤d.pay)(loss:ℚ)
  (hl:d.trim≤loss)(hw:TagShadow N C z (304/100)→ceilingFee d≤loss):
  ((divisors Γ cut).card:ℚ)/Settlement.scale≤d.pay*loadFour Γ cut E+loss:=by
 let D:=divisors Γ cut
 let I₀:=D.image cut
 have hs:D⊆Γ:=filter_subset _ _
 have he:∀P∈I₀,DivisorBox.Early N (z*unitC C) P:=sel.divisors ss.scale
 obtain⟨φ,hφ⟩:=early_roots he
 let A₁:=I₀.filter (fun P=>Fixed (φ P))
 let A₂:=I₀.filter (fun P=> ¬Fixed (φ P))
 have hs₁:A₁⊆I₀:=filter_subset _ _
 have hs₂:A₂⊆I₀:=filter_subset _ _
 let f:=fun v=>Fixed (φ (cut v))
 have h₁:=fixed_budget (hφ.sub hs₁) (fun _ h=>he _ (hs₁ h)) b ss.scale.large hu sel
  ((filter_subset f D).trans hs) (fun v hv=>mem_filter.mpr
   ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
  (fun _ h=>(mem_filter.mp h).2) u hh hn d.pay hp
 obtain⟨r,B,V,J,a,ch,hg,ha⟩:=u
 have hc:Quartz72.Input r g Γ B V J a w:=
  ⟨ch,hg,by have:=hh.low;omega,by have:=hh.high;omega⟩
 have hpay:0≤d.pay:=by linarith only[hp]
 have h₂:=charge_travelling d hpay ss b hc sel ((filter_subset (fun v=> ¬ f v) D).trans hs) (fun v hv=>mem_filter.mpr
  ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
  (hφ.sub hs₂) (fun _ h=>he _ (hs₂ h)) (fun _ h=>(mem_filter.mp h).2) loss hl hw
 have hb:=fee_budget (hφ.sub hs₂) (fun _ h=>he _ (hs₂ h)) b ss.scale.large hu
  1 (by norm_num) le_rfl (fun _ _ h=>(mem_filter.mp h).2)
 rw[one_mul] at hb
 have ht:=add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
 rw[←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
 have hw:(∑P∈A₁,divWeight E P)+(∑P∈A₂,divWeight E P)=loadFour Γ cut E:=
  sum_filter_add_sum_filter_not _ _ _
 rwa[hw] at ht
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def nodeDebit(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(a:Ideal R):=
 firstProjection.payment E (value 170000)
  (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)
def posted(p:Projection)(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else p.actual E (isAxis P) P
def reserveAt(E:ℚ)(P:Ideal R):=
 586300000000*posted firstProjection E P+41700000000*posted secondProjection E P
def adjustment(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(A:Ideal R):=
 if rankKid A=1 then surfaceLoss A else lineError A (closeTime i N C (seating N C i A))
def chargedAt(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)
  (cut:K→Ideal R)(P:Ideal R):=
 reserveAt E P + ∑A∈mine (kids Δ cut) (seating N C i) P,adjustment N C i A
def netSamples(n:ℕ)(debit:ℚ):=
 max 0 (((n:ℚ)-max 0 debit)/Settlement.scale)
theorem netSamples_le(n:ℕ)(debit:ℚ):netSamples n debit≤(n:ℚ)/Settlement.scale:=by
 have hs:=Settlement.Frame.scale_pos
 exact max_le (by positivity)
  (div_le_div_of_nonneg_right (sub_le_self _ (le_max_left ..)) hs.le)
theorem netSamples_paid(n:ℕ){debit:ℚ}(hd:0≤debit):
  (n:ℚ)≤netSamples n debit*Settlement.scale+debit:=by
 rw[←sub_le_iff_le_add,←div_le_iff₀ Settlement.Frame.scale_pos]
 unfold netSamples
 rw[max_eq_right hd]
 exact le_max_right ..
/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def registerRow(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)(cut:K→Ideal R)
  (pick:Ideal R→Family)(P:Ideal R):Entry where
 family:=if P= ⊥ then .base else pick P
 t:=closeTime i N C P
 N:=netSamples (fiber Δ (home N C i cut) P).card (chargedAt N C i E Δ cut P)
 Q:= ∑A∈mine (kids Δ cut) (seating N C i) P,nodeDebit N C i E A
 G:=if P= ⊥ then 0 else multiplier (isAxis P) E*degreeG P
 H:=if P= ⊥ then 0 else firstProjection.actual E (isAxis P) P
 J:=if P= ⊥ then 0 else secondProjection.actual E (isAxis P) P
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)(E:ℚ)(pick:Ideal R→Family)
include q
theorem credit_total:
  (∑P∈sponsors N C i Δ cut,(registerRow N C i E Δ cut pick P).Q) =
   q.children.due firstProjection E:=by
 have seats:∀A∈kids Δ cut,seating N C i A∈sponsors N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
 rw[←q.node_paid]
 exact sum_fiberwise_of_maps_to seats (nodeDebit N C i E)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)(E:ℚ)(pick:Ideal R→Family)
include q
theorem register(gap:i.gap≤j.gap):
  Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
 time:=by
  intro P _
  change value 215000≤closeTime i N C P
  unfold closeTime
  split
  · exact(show value 215000≤value 900000 by norm_num[value,rat]).trans q.time.le
  exact le_max_left _ _
 stop:=by
  intro P hp
  by_cases hn:P= ⊥
  · change closeTime i N C P≤_
    rw[closeTime,ite_eq_left hn]
  exact(q.sponsor hp hn).2.2
 samples:=by
  intro P _
  exact le_max_left ..
 idle:=by
  intro P _ he
  simp only[registerRow,ite_eq_left he,and_self]
 parent:=fun P hp hn=>(q.sponsor hp hn).1
 start:=by
  intro P hp hn
  obtain⟨ht,ho⟩:=(q.sponsor hp hn).2.1
  exact⟨ht,fun A ha hP hd=>(add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
 jet:=fun _ _ hn=>if_neg hn
 first:=fun _ _ hn=>if_neg hn
 second:=fun _ _ hn=>if_neg hn
end Regular
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Finset Iris71.Geo Iris71.Certificate.Data
variable{ι:Type}{pool:Finset ι}{w t:ι→ℚ}
variable{M k:ℕ}{E:ℚ}{i:Bin}{L:Layers (value M)}
variable{a:Interval.Terms E}
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
def lastBand(i:Bin)(T r p:ℕ):CoarseRows:=
 ⟨⟨0,fun _=>146000000000,fun b=>if b=0 then 215000 else i.stop+1⟩,
  fun _=>T,fun _=>r,fun _=>p⟩
def limitTest(M:ℕ)(i:Bin)(a:Interval.Terms E)(r:CoarseRows):Bool:=
 decide (i.hi≤8100∧M≤100000000∧r.w r.last≤146000000000) &&
  r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
   (unbounded 1024 100000000) cumU cumV
def Limits(M k:ℕ)(a:Interval.Terms E):Prop:=
 ∀i∈Settlement.lane k, ∃r,limitTest M i a r=true
theorem Limits.prices(h:Limits M k a)(hi:i∈Settlement.lane k):rat 200 i.hi≤81/2:=by
 obtain⟨_,h⟩:=h i hi
 have u:=(of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
 exact((rat_le (by decide:0<200)).mpr u).trans (by norm_num[rat])
theorem Limits.bound(h:Limits M k a)(hi:i∈Settlement.lane k)
  (h₀:CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
  (ht:∀P∈pool,t P≤value i.stop):(∑P∈pool,w P)≤1460:=by
 obtain⟨r,hr⟩:=h i hi
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hr
 obtain⟨_,hm,hf⟩:=of_decide_eq_true hc
 have he:a.g.E*a.g.V=E*Dual.V:=by rw[a.gc.heavy,a.gc.volume]
 rw[←he] at h₀
 have hl:value M≤1:=(Dual.val_le.mpr hm).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hg:=CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
 have hu:=(Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
 rw[filter_true_of_mem ht] at hu
 exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num[Dual.val,Dual.unit,rat]))
def atEnd0(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 3843052 22405184 14194394869644370 else
 if i.lo=1900 then lastBand i 3843052 21833753 14093261274725410 else
 if i.lo=3000 then lastBand i 3843052 21525084 14060473494387714 else
 if i.lo=3900 then lastBand i 3843052 21114508 13990900392901602 else
 if i.lo=4500 then lastBand i 3843052 20773506 13933167442508738 else
 if i.lo=4830 then lastBand i 3843052 20773506 13933167442508738 else
 if i.lo=5080 then lastBand i 3843052 20489716 13883555201530786 else
 if i.lo=5250 then lastBand i 3843052 20253020 13844039354923906 else
 if i.lo=5380 then lastBand i 3843052 20253020 13844039354923906 else
 if i.lo=5480 then lastBand i 3843052 20067924 13808193557871474 else
 if i.lo=5570 then lastBand i 3843052 19918794 13780382570888034 else
 if i.lo=5650 then lastBand i 3843052 19783121 13750637774879570 else
 if i.lo=5720 then lastBand i 3843052 19729156 13744398261140290 else
 if i.lo=5780 then lastBand i 3843052 19682854 13735170523904834 else
 if i.lo=5830 then lastBand i 3843052 19599790 13717856436992818 else
 if i.lo=5870 then lastBand i 3843052 19570701 13715633791417138 else
 if i.lo=5910 then lastBand i 3843052 19478529 13695189747088162 else
 if i.lo=5940 then lastBand i 3843052 19478529 13695189747088162 else
 if i.lo=5970 then lastBand i 3843052 19439226 13689505357871906 else
 if i.lo=5987 then lastBand i 3843052 19439226 13689505357871906 else
 if i.lo=6004 then lastBand i 3843052 19337316 13665699427891986 else
 if i.lo=6021 then lastBand i 3843052 19337316 13665699427891986 else
 if i.lo=6038 then lastBand i 3843052 19337316 13665699427891986 else
 if i.lo=6055 then lastBand i 3843052 19280416 13654050402843410 else
 if i.lo=6072 then lastBand i 3843052 19280416 13654050402843410 else
 if i.lo=6089 then lastBand i 3843052 19280416 13654050402843410 else
 if i.lo=6106 then lastBand i 3843052 19224024 13648011678825218 else
 if i.lo=6123 then lastBand i 3843052 19224024 13648011678825218 else
 if i.lo=6140 then lastBand i 3843052 19224024 13648011678825218 else
 if i.lo=6160 then lastBand i 3843052 19130323 13622641307007746 else
 if i.lo=6190 then lastBand i 3843052 19130323 13622641307007746 else
 if i.lo=6220 then lastBand i 3843052 19054698 13610028061801202 else
 if i.lo=6250 then lastBand i 3843052 18978621 13597211879389922 else
 if i.lo=6280 then lastBand i 3843052 18978621 13597211879389922 else
 if i.lo=6300 then lastBand i 3843052 18889175 13579814040615634 else
 if i.lo=6320 then lastBand i 3843052 18889175 13579814040615634 else
 if i.lo=6340 then lastBand i 3843052 18889175 13579814040615634 else
 if i.lo=6360 then lastBand i 3843052 18791812 13554280460040914 else
 if i.lo=6380 then lastBand i 3843052 18791812 13554280460040914 else
 if i.lo=6400 then lastBand i 3843052 18716297 13542749546592962 else
 if i.lo=6420 then lastBand i 3843052 18716297 13542749546592962 else
 if i.lo=6440 then lastBand i 3843052 18716297 13542749546592962 else
 if i.lo=6460 then lastBand i 3843052 18625918 13526110843288242 else
 if i.lo=6480 then lastBand i 3843052 18625918 13526110843288242 else
 if i.lo=6500 then lastBand i 3843052 18525642 13506032944921250 else
 if i.lo=6520 then lastBand i 3843052 18525642 13506032944921250 else
 if i.lo=6545 then lastBand i 3843052 18525642 13506032944921250 else
 if i.lo=6570 then lastBand i 3843052 18346554 13455244956646034 else
 if i.lo=6600 then lastBand i 3843052 18070072 13376521427335778 else
 if i.lo=6630 then lastBand i 3843052 18070072 13376521427335778 else
 if i.lo=6660 then lastBand i 3843052 17789191 13295785705847346 else
 if i.lo=6700 then lastBand i 3843052 17503830 13212985178831362 else
 if i.lo=6760 then lastBand i 3843052 17503830 13212985178831362 else
 if i.lo=6820 then lastBand i 3843052 16987908 13064834576923042 else
 if i.lo=6880 then lastBand i 3843052 16987908 13064834576923042 else
 if i.lo=6920 then lastBand i 3843052 16486589 12919891241843010 else
 if i.lo=6960 then lastBand i 3843052 16486589 12919891241843010 else
 if i.lo=7000 then lastBand i 3843052 16486589 12919891241843010 else
 if i.lo=7100 then lastBand i 3843052 15748714 12708767829440674 else
 if i.lo=7250 then lastBand i 3843052 14689447 12409920783759250 else
 if i.lo=7500 then lastBand i 3843052 13161503 11991701564536210 else
 if i.lo=7800 then lastBand i 3843052 10596270 11337662870958162 else
 lastBand i 0 0 0
theorem limits0:Limits 11912438 0 Interval.bill0:=by
 have h:(Settlement.lane 0).all (fun i=>limitTest 11912438 i Interval.bill0 (atEnd0 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd0 i,List.all_eq_true.mp h i hi⟩
def atEnd1(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 3892699 26455599 53688186074977495251663390515063104308197793134929807561792564498787697558 else
 if i.lo=2500 then lastBand i 3892699 25727053 870561563593051453114816846419589506779810500 else
 if i.lo=3700 then lastBand i 3892699 22969135 14834381503970418 else
 if i.lo=4500 then lastBand i 3892699 20774470 14188555861605282 else
 if i.lo=5000 then lastBand i 3892699 19306468 13758250604411634 else
 if i.lo=5400 then lastBand i 3892699 18064918 13394888854977090 else
 if i.lo=5700 then lastBand i 3892699 17073326 13109539817765266 else
 if i.lo=6000 then lastBand i 3892699 16027096 12812775831222450 else
 if i.lo=6300 then lastBand i 3892699 14898857 12496285059889042 else
 if i.lo=6600 then lastBand i 3892699 13687392 12159052817741346 else
 if i.lo=6900 then lastBand i 3892699 12255521 11783700593357762 else
 if i.lo=7200 then lastBand i 3892699 10326162 11313447845343010 else
 if i.lo=7500 then lastBand i 3892699 6365225 10685409810028834 else
 lastBand i 0 0 0
theorem limits1:Limits 12176043 1 Interval.bill1:=by
 have h:(Settlement.lane 1).all (fun i=>limitTest 12176043 i Interval.bill1 (atEnd1 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd1 i,List.all_eq_true.mp h i hi⟩
def atEnd2(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 4022479 21996617 14598917438159826 else
 if i.lo=2500 then lastBand i 4022479 18670195 13627271281752642 else
 if i.lo=3700 then lastBand i 4022479 16750838 13079517996366050 else
 if i.lo=4500 then lastBand i 4022479 15292935 12671207266695042 else
 if i.lo=5000 then lastBand i 4022479 14251573 12387411933902402 else
 if i.lo=5400 then lastBand i 4022479 13320483 12141529351173346 else
 if i.lo=5700 then lastBand i 4022479 12523191 11935127181570946 else
 if i.lo=6000 then lastBand i 4022479 11666457 11720036293128642 else
 if i.lo=6300 then lastBand i 4022479 10641424 11481825595731730 else
 if i.lo=6600 then lastBand i 4022479 9250723 11194225995655714 else
 if i.lo=6900 then lastBand i 4022479 6293591 10837348573091442 else
 lastBand i 0 0 0
theorem limits2:Limits 12559854 2 Interval.bill2:=by
 have h:(Settlement.lane 2).all (fun i=>limitTest 12559854 i Interval.bill2 (atEnd2 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd2 i,List.all_eq_true.mp h i hi⟩
def atEnd3(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 3859392 22555396 14470544086907986 else
 if i.lo=2500 then lastBand i 3859392 21759065 14344121724550162 else
 if i.lo=3700 then lastBand i 3859392 21230972 14266543877766114 else
 if i.lo=4500 then lastBand i 3859392 20222973 14015645846977394 else
 if i.lo=5000 then lastBand i 3859392 18810145 13600171111856834 else
 if i.lo=5400 then lastBand i 3859392 17622104 13251820273121810 else
 if i.lo=5700 then lastBand i 3859392 16670517 12977584463788386 else
 if i.lo=6000 then lastBand i 3859392 15668294 12693279103629442 else
 if i.lo=6300 then lastBand i 3859392 14578196 12387057599100770 else
 if i.lo=6600 then lastBand i 3859392 13457887 12079690412045810 else
 if i.lo=6900 then lastBand i 3859392 12302419 11772722656949266 else
 if i.lo=7200 then lastBand i 3859392 10874203 11415223537873138 else
 if i.lo=7500 then lastBand i 3859392 8572332 10927038227654834 else
 lastBand i 0 0 0
theorem limits3:Limits 12113000 3 Interval.bill3:=by
 have h:(Settlement.lane 3).all (fun i=>limitTest 12113000 i Interval.bill3 (atEnd3 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd3 i,List.all_eq_true.mp h i hi⟩
def atEnd4(i:Bin):CoarseRows:=
 lastBand i 3154263 4428357 0x21f275d8018f92
theorem limits4:Limits 13706000 4 Interval.bill4:=by
 have h:(Settlement.lane 4).all (fun i=>limitTest 13706000 i Interval.bill4 (atEnd4 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd4 i,List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate.Tangent
open Iris71.Motion
section
variable{n:ℕ}{a T g ρ X₀ k L:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
def force(n:ℕ)(a T k:ℚ):ℚ:=
 T*((n:ℚ)+1+((n:ℚ)-1)*k^2)-2*n*k*a
theorem boundary(hn:n=2∨n=3)(hx:0<X₀)(hk:0<k)(hu:k≤1)
  (ht:0≤T)(hρ:X₀*(X₀*(1-k^2))^n≤ρ)
  (h₁:0≤force n a T k)(h₂:force n a T k≤((n:ℚ)+1)*(T*(X₀*(1-k^2))))
  (hg:if n=2 then 4*g≤3*X₀+1 else g≤X₀)
  (hp:a*(1-X₀)+T*X₀*k≤L):
  ∃α β,Face n ρ a T g L X₀ 1 (X₀*(1-k^2)) k α β:=by
 let m:=X₀*(1-k^2)
 let w:ℚ:=2*n*k
 have hn':0<(n:ℚ):=by rcases hn with rfl|rfl<;>norm_num
 have hw:0<w:=by unfold w;positivity
 have hm:0≤ m:=mul_nonneg hx.le (sub_nonneg.mpr (pow_le_one₀ hk.le hu))
 let α:=force n a T k/w
 let β:=T*m/w
 have ha:0≤α:=div_nonneg h₁ hw.le
 have hb:0≤β:=div_nonneg (mul_nonneg ht hm) hw.le
 have hα:w*α=force n a T k:=mul_div_cancel₀ _ hw.ne'
 have hβ:w*β=T*m:=mul_div_cancel₀ _ hw.ne'
 have hab:α≤((n:ℚ)+1)*β:=by
  apply le_of_mul_le_mul_left _ hw
  rw[hα,mul_left_comm w,hβ]
  exact h₂
 have hc:(if n=2 then capThree α β g else capFour α β g)≤α*X₀+β:=by
  rcases hn with rfl|rfl
  · rw[if_pos rfl] at hg ⊢
    norm_num at hab
    unfold capThree
    apply le_trans (min_le_right ..)
    apply le_trans (min_le_right ..)
    rw[max_eq_right (by linarith only[hab]:0≤3*β-α)]
    linarith only[mul_le_mul_of_nonneg_left hg ha]
  rw[if_neg (by decide:¬(3:ℕ)=2)] at hg ⊢
  norm_num at hab
  unfold capFour
  rw[max_eq_left (by linarith only[hab]:α-4*β≤0),zero_mul]
  linarith only[mul_le_mul_of_nonneg_left hg ha]
 refine⟨α,β,hn,hx,by norm_num,hm,by rw[mul_one];exact hρ,hk,ha,hb,?_,?_,?_⟩
 · change _≤w*α
   rw[hα,force,motionSlope]
   field_simp
   exact le_of_eq (by ring)
 · rw[div_one]
   exact hβ.ge
 have hy:w*(a+ (α*X₀+β)-L)≤((n:ℚ)+2)*T*m:=by
  rw[mul_sub,mul_add,mul_add,←mul_assoc w α,hα,hβ]
  unfold w force m
  linarith only[mul_le_mul_of_nonneg_left hp hw.le]
 exact(mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl) hw.le).trans hy
end
section
variable{n N i S a T g z x k:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
def boundaryTest(n N i S a T g z x k:ℕ):Bool:=
 let h:=S^2-k^2
 let d:=T*((n+1)*S^2+(n-1)*k^2)
 let b:=2*n*k*a*S
 decide (0<x∧x≤S∧0<k∧k≤S∧g≤S ∧
  N*x*(x*h)^n≤ i*S*(S^3)^n∧b≤d∧d*S≤b*S+(n+1)*T*x*h ∧
  (if n=2 then 4*g≤3*x+S else g≤x)∧a*(S-x)*S+T*x*k≤z*S*S)
theorem boundaryTest.sound(hn:n=2∨n=3)(hN:0<N)(hs:0<S)
  (h:boundaryTest n N i S a T g z x k=true):
  rat S g≤1∧ ∃X₀ U m k α β,Face n (strip N i) (rat S a) (rat S T) (rat S g)
   (rat S z) X₀ U m k α β:=by
 simp only[boundaryTest,decide_eq_true_eq] at h
 obtain⟨hx,hx',hk,hk',hg,hr,hd,hu,hb,hp⟩:=h
 have h₀:(0:ℚ)<S:=by exact_mod_cast hs
 have h₁:(0:ℚ)<x:=by exact_mod_cast hx
 have h₂:(0:ℚ)<k:=by exact_mod_cast hk
 have h₃:(0:ℚ)<N:=by exact_mod_cast hN
 have hw:k^2≤S^2:=Nat.pow_le_pow_left hk' _
 have h₄:1≤n:=by omega
 refine⟨(div_le_one h₀).mpr (by exact_mod_cast hg),rat S x,1,rat S x*(1-(rat S k)^2),rat S k,?_⟩
 apply boundary hn (div_pos h₁ h₀) (div_pos h₂ h₀)
  ((div_le_one h₀).mpr (by exact_mod_cast hk')) (rat_nonneg _ _)
 · have u:(N:ℚ)*x*(x*((S:ℚ)^2-(k:ℚ)^2))^n≤ i*(S:ℚ)*((S:ℚ)^3)^n:=by
    exact_mod_cast show N*x*(x*(S^2-k^2))^n≤ i*S*(S^3)^n from hr
   unfold strip
   rw[show(x:ℚ)/S*(1-((k:ℚ)/S)^2)=x*((S:ℚ)^2-(k:ℚ)^2)/(S:ℚ)^3 by field_simp,div_pow]
   field_simp
   linarith only[u]
 · have u:2*(n:ℚ)*k*a*S≤T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2):=by
    exact_mod_cast hd
   unfold force rat
   field_simp
   linarith only[u]
 · have u:T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2)*S ≤
     2*(n:ℚ)*k*a*S*S+((n:ℚ)+1)*T*x*((S:ℚ)^2-(k:ℚ)^2):=by
    exact_mod_cast hu
   unfold force rat
   field_simp
   linarith only[u]
 · split<;>rename_i he
   · rw[if_pos he] at hb
     have u:4*(g:ℚ)≤3*x+S:=by exact_mod_cast hb
     unfold rat
     field_simp
     linarith only[u]
   rw[if_neg he] at hb
   exact(rat_le hs).mpr hb
 have u:(a:ℚ)*((S:ℚ)-x)*S+T*x*k≤(z:ℚ)*S*S:=by exact_mod_cast hp
 unfold rat
 field_simp
 linarith only[u]
end
section
variable{n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃:ℕ}{Q:ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
/-- A zero U selects the analytic boundary, all other values use the full plane. -/
def boundaryLine(n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u:ℕ):Bool:=
 if U=0 then decide (z≤Z₀) && timedLimit N S t s δ b v r Z₀ g p₂ p₃ i &&
  boundaryTest n N i S a T g (Z₀-z) X₀ k
 else clockLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u
theorem boundaryLine.sound(hn:n=2∨n=3)(hN:0<N)(hS:S=100000000)
  (hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)(hQ:rat r v≤Q)
  (h:boundaryLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u=true):
  ClockRoute n (rat S t) (rat S s) (rat S δ) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀):=by
 unfold boundaryLine at h
 by_cases hu:U=0
 · rw[if_pos hu] at h
   simp only[Bool.and_eq_true,decide_eq_true_eq] at h
   obtain⟨⟨hz,hc⟩,hf⟩:=h
   have hp:0<S:=by omega
   obtain⟨hg,X₁,Y₁,m',k',α',β',f⟩:=boundaryTest.sound hn hN hp hf
   refine⟨rat_nonneg _ _,rat S g,X₁,Y₁,m',k',α',β',hg,
    fun hR hw P hP=>timedLimit.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
   rwa[←rat_sub hz]
 rw[if_neg hu] at h
 exact clockLine.sound hn hN hS hs hδ hδs hb hr hQ h
end
end Iris71.Certificate.Tangent
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
/-- A strip uses a clock width directly, or a supporting plane. The clock is
    tested after the proposed exit time only. -/
structure Ray72 where
 x:ℕ
 g:ℕ
 y:ℕ
 v:ℕ
 «X» : ℕ
 U:ℕ
 m:ℕ
 k:ℕ
 α:ℕ
 β:ℕ
 u:ℕ
def Ray72.test(r:Ray72)(d:ℕ)(i:Bin)(a T z j cap:ℕ):Bool:=
 if cap≤r.x then true else
  Tangent.boundaryLine d 1024 j 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200
   a T z r.x r.g r.y r.v r.«X» r.U r.m r.k r.α r.β r.u
def pass72 (r : ℕ → Ray72) (d M : ℕ) (i : Bin) (a T z : ℕ) («X» : ℕ → ℕ) : Bool :=
 decide (sumN 1024 (fun j=>(r j).x)<1024*M) &&
 allN 1024 (fun j => (r j).test d i a T z j (cell «X» j))
def Witnesses (r : Sequence72) (d M limit : ℕ) (i : Bin) («X» : ℕ → ℕ) : Prop :=
 ∀j≤r.last,r.w j≤limit→ ∃f:ℕ→Ray72,
  pass72 f d M i (r.a j) (r.T j) (r.z (j+1)) «X» = true
variable{M G C k:ℕ}{E:ℚ}{D:Interval.Terms E}{L:Layers (value M)}{i j:Bin}
variable {F : Motion} {mode d limit : ℕ} {«X» : ℕ → ℕ} {cut : ℚ} {r : Sequence72} {cfg : DualRate}
variable{ι:Type}{I:Finset ι}{w t N':ι→ℚ}
theorem Witnesses.ready
  (H:F.Timed cut mode L I w t N' (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo))
  (hD:d=if mode=3 then 2 else 3)
  (hX : PayTable L 1024 100000000 «X»)
  (hi:i.check=true)(hC:cfg.Valid F 100000000 cut)
  (ok:r.checked i cfg=true)(cap:(∑l∈I,w l)≤value limit)
  (paths : Witnesses r d M limit i «X») : r.toRows.Ready 100000000 215000 i.stop I w t := by
 have hs₀:0<100000000:=by decide
 apply Rows.ready hs₀ ok
 intro b hb hrate
 by_cases hh:r.w b≤limit
 · obtain⟨f,hf⟩:=paths b hb hh
   simp only[pass72,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hf
   have rate:=DualRate.check.sound hs₀ hC hrate
   obtain⟨hs,hδ,ht,hu⟩:=clock_range hi
   have hδ':0< i.stop-215000:=by
    by_contra! h
    rw[show i.stop-215000=0 by omega] at hδ
    norm_num[value,rat] at hδ
   have hs':0< i.gap:=by
    by_contra! h
    rw[show i.gap=0 by omega] at hs
    norm_num[value,rat] at hs
   intro J hJ hp hw
   by_contra! hz
   have hl:(1024:ℚ)*value M≤ ∑u∈range 1024,value (f u).x:=by
    have main (u:ℕ) (hu':u<1024):
      L.RelaxedWidth 1024 (strip 1024 u) (value (f u).x):=by
     have hit:=hf.2 u hu'
     unfold Ray72.test at hit
     by_cases hu₀ : cell «X» u ≤ (f u).x
     · have v:=hX.width.bound u hu'
       have he : value (cell «X» u) ≤ value (f u).x := (rat_le hs₀).mpr hu₀
       exact⟨rat_nonneg _ _,v.2.imp (fun z=>z.trans he) (fun z=>Layers.Width.mono L z he)⟩
     rw[if_neg hu₀] at hit
     have hd:d=2∨d=3:=by rw[hD];split<;>simp
     obtain⟨hv,g,x,y,m,v,α,β,hg,hc,hface⟩:=Tangent.boundaryLine.sound hd (by decide) rfl
      hs' hδ' (Dual.val_le.mp (ht.trans hu)) (by decide) (by decide) le_rfl hit
     exact(H.width rate hJ hw hz.le (strip_nonneg _ _) hD hg hv hc hface).relax
    exact_mod_cast L.integrate_relaxed (by decide:0<1024) main
   have hsum:=rat_lt hs₀ hf.1
   rw[rat_sum] at hsum
   apply hsum.not_ge
   refine le_trans ?_ hl
   unfold value rat
   push_cast
   exact le_of_eq (by ring)
 intro J hJ _ hw
 have hu:(∑l∈J,w l)≤ ∑l∈I,w l:=
  sum_le_sum_of_subset_of_nonneg hJ (fun l hl _=>H.nonneg l hl)
 exact(hh ((rat_le hs₀).mp (hw.trans (hu.trans cap)))).elim
end
section
variable{N:Net Ω (Fin 5)}{M G C k:ℕ}{E:ℚ}{D:Interval.Terms E}{L:Layers (value M)}{i j:Bin}
variable{pool:Finset (Ideal R)}{row:Ideal R→Dual.Entry}{b:Ideal R→Bool}
variable{cost:ℕ→ℕ→ Prop}{l:List Bin}{d:Docket}
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
theorem first_half(A:Ideal R)(axis:Bool)(he:0<E)(hp:Parent A axis):
  (multiplier axis E*degreeG A)/2≤firstProjection.actual E axis A:=by
 change multiplier axis E*degreeG A/2 ≤
  multiplier axis E*(degreeG A/2+firstProjection.I A/(4*firstProjection.β))
 rw[mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
 have hi:0≤firstProjection.I A:=div_nonneg
  (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) hp.size.le) (by norm_num)
 exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) firstProjection.β_pos).le)
theorem total_gh(cert:Limits M k D)(hi:i∈Settlement.lane k)
  (sv:WindowSurvey N G C E L)(src:FourSources D N C L i pool row)
  (reg:Register N C E i pool b row):
  (∑P∈pool,(row P).g)≤value 292000000000 ∧
  (∑P∈pool,(row P).h)≤value 146000000000:=by
 have base:=cert.bound hi src.B reg.stop
 constructor
 · have hg:∀P∈pool,(row P).g≤2*(row P).H:=by
    intro P hp
    have h₀:0≤(row P).H:=src.B.nonneg P hp
    unfold Dual.Entry.g
    split
    · rename_i h
      by_cases he:P= ⊥
      · rw[(reg.idle P hp he).1] at h
        contradiction
      have hhalf:=first_half P _ sv.scale.large (reg.parent P hp he)
      rw[reg.jet P hp he,reg.first P hp he]
      linarith only[hhalf]
    exact mul_nonneg (by norm_num) h₀
   apply le_trans (sum_le_sum hg)
   rw[←mul_sum]
   norm_num[value,rat]
   linarith only[base]
 have hh:∀P∈pool,(row P).h≤(row P).H:=by
  intro P hp
  unfold Dual.Entry.h
  split
  · exact le_rfl
  exact src.B.nonneg P hp
 exact(sum_le_sum hh).trans (base.trans_eq (by norm_num[value,rat]))
def Docket.Complete(d:Docket)(k M:ℕ)(i:Bin):Prop:=
 (Docket.needed k i 0=true→ Witnesses d.jet 2 M 292000000000 i (d.parcel.cap i)) ∧
 (Docket.needed k i 1=true→ Witnesses d.front 3 M 146000000000 i (d.parcel.cap i))
theorem Docket.Complete.receipt(h:d.Complete k M i)(ok:d.ok k M i D=true)
  (cert:Limits M k D)(hi:i∈Settlement.lane k)
  (sv:WindowSurvey N G C E L)(loc:Located N C L cost l i j)
  (src:FourSources D N C L i pool row)(reg:Register N C E i pool b row)
  (a:Lot)(ha:a∈(fees k i).lots)(hs:WindowRows.serves k i a.slot=false):
  GridBound pool row a:=by
 simp only[Docket.ok,Bool.and_eq_true] at ok
 obtain⟨⟨⟨hc,hg⟩,hh⟩,hfees⟩:=ok
 have cap:=total_gh cert hi sv src reg
 have paid:=WindowRows.pay (p:=d.parcel) sv loc hc
 have good:a.affords (d.get a.slot).toRows=true:=by
  have he:=List.all_eq_true.mp hfees a ha
  simpa only[hs,Bool.false_eq_true,if_false] using he
 have need:Docket.needed k i a.slot=true:=by
  unfold Docket.needed
  rw[hs,Bool.and_eq_true,List.any_eq_true]
  exact⟨rfl,a,ha,by simp⟩
 refine⟨(d.get a.slot).last,fun j=>value ((d.get a.slot).w j),
  fun j=>value ((d.get a.slot).z j),value 215000,value i.stop,?_,?_,Lot.cost good⟩
 · match he:a.slot with
   | 0=>
    rw[he] at need
    rw[ite_eq_left need] at hg
    exact Witnesses.ready src.jet rfl paid loc.valid D.gv hg cap.1 (h.1 need)
   | 1=>
    rw[he] at need
    rw[ite_eq_left need] at hh
    exact Witnesses.ready src.plane rfl paid loc.valid D.hv hh cap.2 (h.2 need)
   | s+2=>
    rw[he] at hs
    contradiction
 refine⟨?_,reg.time,reg.stop⟩
 match a.slot with
 | 0=>exact src.jet.nonneg
 | 1=>exact src.plane.nonneg
 | 2=>exact src.B.nonneg
 | _+3=>exact src.J.nonneg
end
end Iris71.Certificate.Corridor.Auction
end
section
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
open Auction
variable{τ:ℚ}{M G k f:ℕ}{L:Layers (value M)}{J P:Ideal R}
variable{a:Certificate.Interval.Terms E}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem sheet_charge(hp:Surface J)(he:0<E)(hm:E≤20)
  (ht:value 900000<τ):
  surfaceLoss J≤50000000000*secondProjection.payment E (value 170000)
   (τ-value 215000) J 1:=by
 change surfaceN J+800000*surfaceJ J≤50000000000*((τ-value 215000)*
  ((surfaceJ J+Settlement.A*surfaceN J)/(4*Settlement.A*Dual.V*E)))
 have hv:0<Settlement.A:=by norm_num[Settlement.A]
 have hw:=Dual.V_pos
 have h₂:=surfaceN_nn hp.size.le
 have h₃:=surfaceJ_nn hp.size.le
 have hz:685/100000≤τ-value 215000:=by norm_num[value,rat] at ht ⊢;linarith
 rw[←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)]
 apply le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left hm (show 0≤4*Settlement.A*Dual.V by positivity)) (by positivity))
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
  (add_nonneg h₃ (mul_nonneg hv.le h₂))) (by norm_num))
 norm_num[Settlement.A,Dual.V]
 linarith only[h₂,h₃]
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
theorem heights(s:Selection N G C E L f (Settlement.lane k) i j)
  (h:Limits M k a):
  (∑P∈sponsors N C i Δ cut,posted firstProjection E P)≤1460 ∧
  (∑P∈sponsors N C i Δ cut,posted secondProjection E P)≤1460:=by
 have reg:=q.register E (fun _=> .base) s.located.gap
 exact⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
   s.survey.left reg.first (fun P hp he=>(reg.idle P hp he).2.1)) reg.stop,
  h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
   s.survey.right reg.second (fun P hp he=>(reg.idle P hp he).2.2)) reg.stop⟩
theorem charge_nn(he:0<E)(P:Ideal R)(hP:P∈sponsors N C i Δ cut):0≤chargedAt N C i E Δ cut P:=by
 have hadj (A) (hA:A∈kids Δ cut):0≤adjustment N C i A:=by
  obtain⟨hp,h₁,h₂,hc⟩:=q.kid hA
  have ht:=(seated N C i A).low q.time hp h₂
  unfold adjustment
  split
  · exact surfaceLoss_nn h₂
  next hf=>
   have hd:dim A≤1:=by unfold rankKid at hf;omega
   have hu:0≤timeL (closeTime i N C (seating N C i A)):=by
    unfold timeL lastAt
    norm_num[value,rat] at ht
    linarith only[ht]
   have hR:0≤lineR A:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hd
   have hN:=lineN_nn hd
   have hH:=lineH_nn hd
   unfold lineError
   positivity
 have hpost (p:Projection):0≤posted p E P:=by
  unfold posted
  split
  · exact le_rfl
  next hn=>exact p.actual_nn he (q.sponsor hP hn).1
 exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hpost _))
  (mul_nonneg (by norm_num) (hpost _))) (sum_nonneg fun _ h=>hadj _ (mem_filter.mp h).1)
theorem child_adjustments(s:Selection N G C E L f (Settlement.lane k) i j)
  (h:Limits M k a)(hm:E≤20):
  (∑A∈kids Δ cut,adjustment N C i A)≤2025000000000 +
   lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A)):=by
 let R:=kids Δ cut
 have hx:=(max_lt_iff.mp (q.children.both s)).2.le.trans (h.prices s.located.row)
 have he:=s.survey.scale.large
 have ht (A) (ha:A∈R):=(seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
 unfold lineBill curvePart
 rw[sum_filter]
 apply le_trans _ (add_le_add
  (show 50000000000*q.children.due secondProjection E≤2025000000000 by linarith only[hx]) le_rfl)
 unfold Children.due
 rw[mul_sum]
 change (∑A∈R,adjustment N C i A) ≤
  (∑A∈R,50000000000*secondProjection.payment E (value 170000)
   (closeTime i N C (seating N C i A)-value 215000) A (rankKid A))+_
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro A ha
 have hc:=(q.kid ha).2.2.2
 unfold adjustment
 by_cases hf:rankKid A=1
 · rw[if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
   exact sheet_charge ((hc.resolve_left (fun z=>by have:=z.1;omega)).2) he hm (ht A ha)
 rw[if_neg hf,if_pos hf]
 exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
  (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))
theorem sum_charged(s:Selection N G C E L f (Settlement.lane k) i j)
  (h:Limits M k a)(hm:E≤20):
  (∑P∈sponsors N C i Δ cut,chargedAt N C i E Δ cut P) ≤
   lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A))+940/1000*Settlement.scale:=by
 have seats:∀A∈kids Δ cut,seating N C i A∈sponsors N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
 unfold chargedAt reserveAt mine
 rw[sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
 obtain⟨h₁,h₂⟩:=q.heights s h
 unfold Settlement.scale
 linarith only[h₁,h₂,q.child_adjustments s h hm]
theorem net_total(s:Selection N G C E L f (Settlement.lane k) i j)
  (h:Limits M k a)(hm:E≤20)(pick:Ideal R→Family):
  (Δ.card:ℚ) ≤
   (∑P∈sponsors N C i Δ cut,(registerRow N C i E Δ cut pick P).N)*Settlement.scale +
   (lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A))+940/1000*Settlement.scale):=by
 apply le_trans _ (add_le_add le_rfl (q.sum_charged s h hm))
 rw[←q.count_bags,Finset.sum_mul,←sum_add_distrib]
 exact sum_le_sum fun P hp=>netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Finset Iris71.Geo Iris71.Certificate.Data
variable{ι:Type}{pool:Finset ι}{w t:ι→ℚ}
variable{M k:ℕ}{E:ℚ}{i:Bin}{L:Layers (value M)}
variable{a:Interval.Terms E}
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
def peakLimitTest(M:ℕ)(i:Bin)(a:Interval.Terms E)(r:CoarseRows):Bool:=
 decide (i.hi≤8420∧M≤100000000∧r.w r.last≤153200000000) &&
  r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
   (unbounded 1024 100000000) cumU cumV
def PeakLimits(M:ℕ)(a:Interval.Terms E):Prop:=
 ∀i∈(bp0 :: peakLane), ∃r,peakLimitTest M i a r=true
theorem PeakLimits.prices(h:PeakLimits M a)(hi:i∈(bp0 :: peakLane)):rat 200 i.hi≤421/10:=by
 obtain⟨_,h⟩:=h i hi
 have u:=(of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
 exact((rat_le (by decide:0<200)).mpr u).trans (by norm_num[rat])
theorem PeakLimits.bound(h:PeakLimits M a)(hi:i∈(bp0 :: peakLane))
  (h₀:CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
  (ht:∀P∈pool,t P≤value i.stop):(∑P∈pool,w P)≤1532:=by
 obtain⟨r,hr⟩:=h i hi
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hr
 obtain⟨_,hm,hf⟩:=of_decide_eq_true hc
 have he:a.g.E*a.g.V=E*Dual.V:=by rw[a.gc.heavy,a.gc.volume]
 rw[←he] at h₀
 have hl:value M≤1:=(Dual.val_le.mpr hm).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hg:=CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
 have hu:=(Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
 rw[filter_true_of_mem ht] at hu
 exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num[Dual.val,Dual.unit,rat]))
def peakBand(i:Bin)(T r p:ℕ):CoarseRows:=
 ⟨⟨0,fun _=>153200000000,fun b=>if b=0 then 215000 else i.stop+1⟩,
  fun _=>T,fun _=>r,fun _=>p⟩
def atPeak(i:Bin):CoarseRows:=
 if i.lo=0 then peakBand i 3622004 10070394 10183008158068882 else
 if i.lo=1250 then peakBand i 3622004 9675336 10092879343103842 else
 if i.lo=2602 then peakBand i 3622004 9574123 10145297271467778 else
 if i.lo=4072 then peakBand i 3622004 9199612 10149522445544898 else
 if i.lo=4832 then peakBand i 3622004 8688310 10066690780015554 else
 if i.lo=5067 then peakBand i 3622004 8710716 10125784161299410 else
 if i.lo=5190 then peakBand i 3622004 8569972 10099060874783538 else
 if i.lo=5294 then peakBand i 3622004 8449261 10073621783489202 else
 if i.lo=5408 then peakBand i 3622004 8468312 10111791157848770 else
 if i.lo=5504 then peakBand i 3622004 8342388 10086890011208242 else
 if i.lo=5544 then peakBand i 3622004 8285888 10075390236273138 else
 if i.lo=5591 then peakBand i 3622004 8332797 10110038811191842 else
 if i.lo=5640 then peakBand i 3622004 8262805 10095874009049554 else
 if i.lo=5693 then peakBand i 3622004 8183409 10080654792436082 else
 if i.lo=5738 then peakBand i 3622004 8116849 10070889110546706 else
 if i.lo=5788 then peakBand i 3622004 8147027 10098386564917570 else
 if i.lo=5830 then peakBand i 3622004 8131409 10110585345780002 else
 if i.lo=5878 then peakBand i 3622004 8052657 10095177150605506 else
 if i.lo=5936 then peakBand i 3622004 7954405 10077270358206530 else
 if i.lo=5997 then peakBand i 3622004 7935524 10096345381709858 else
 if i.lo=6066 then peakBand i 3622004 7807097 10073911693780850 else
 if i.lo=6137 then peakBand i 3622004 7774088 10094701482977090 else
 if i.lo=6216 then peakBand i 3622004 7687488 10100715510933186 else
 if i.lo=6270 then peakBand i 3622004 7560170 10080446486521346 else
 if i.lo=6297 then peakBand i 3622004 7561791 10097797080655378 else
 if i.lo=6331 then peakBand i 3622004 7464034 10084199214196082 else
 if i.lo=6379 then peakBand i 3622004 7362318 10075674777855186 else
 if i.lo=6404 then peakBand i 3622004 7345211 10086254356047026 else
 if i.lo=6424 then peakBand i 3622004 7283042 10075790741972050 else
 if i.lo=6463 then peakBand i 3622004 7260201 10094160317096994 else
 if i.lo=6554 then peakBand i 3622004 7080294 10087300180583154 else
 if i.lo=6658 then peakBand i 3622004 6836385 10088744363335970 else
 if i.lo=6769 then peakBand i 3622004 6424548 10056272263093714 else
 if i.lo=6883 then peakBand i 3622004 6006832 10038937775086066 else
 if i.lo=6999 then peakBand i 3622004 6045585 10057196754803282 else
 if i.lo=7115 then peakBand i 3622004 6084842 10075633975663282 else
 if i.lo=7240 then peakBand i 3622004 6133203 10096056545155890 else
 if i.lo=7293 then peakBand i 3622004 6159117 10107701275237234 else
 if i.lo=7351 then peakBand i 3622004 6182338 10119834557848482 else
 if i.lo=7443 then peakBand i 3622004 6226350 10138491895782418 else
 peakBand i 0 0 0
theorem peak_limits:PeakLimits 11168834 Interval.billPeak:=by
 have h:(bp0::peakLane).all (fun i=>peakLimitTest 11168834 i Interval.billPeak (atPeak i))=true:=by decide+kernel
 exact fun i hi=>⟨atPeak i,List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
open Auction
variable{τ:ℚ}{M G k f:ℕ}{L:Layers (value M)}{J P:Ideal R}
variable{a:Certificate.Interval.Terms E}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
theorem peak_heights(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a):
  (∑P∈sponsors N C i Δ cut,posted firstProjection E P)≤1532 ∧
  (∑P∈sponsors N C i Δ cut,posted secondProjection E P)≤1532:=by
 have reg:=q.register E (fun _=> .base) s.located.gap
 exact⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
   s.survey.left reg.first (fun P hp he=>(reg.idle P hp he).2.1)) reg.stop,
  h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
   s.survey.right reg.second (fun P hp he=>(reg.idle P hp he).2.2)) reg.stop⟩
theorem peak_child_adjustments(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a)(hm:E≤20):
  (∑A∈kids Δ cut,adjustment N C i A)≤2105000000000 +
   lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A)):=by
 let R:=kids Δ cut
 have hx:q.children.due secondProjection E≤421/10:=by
  let c:=q.children
  have u:c.due secondProjection E<rat 200 i.hi:=
   s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop
  exact u.le.trans (h.prices s.located.row)
 have he:=s.survey.scale.large
 have ht (A) (ha:A∈R):=(seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
 unfold lineBill curvePart
 rw[sum_filter]
 apply le_trans _ (add_le_add
  (show 50000000000*q.children.due secondProjection E≤2105000000000 by linarith only[hx]) le_rfl)
 unfold Children.due
 rw[mul_sum]
 change (∑A∈R,adjustment N C i A) ≤
  (∑A∈R,50000000000*secondProjection.payment E (value 170000)
   (closeTime i N C (seating N C i A)-value 215000) A (rankKid A))+_
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro A ha
 have hc:=(q.kid ha).2.2.2
 unfold adjustment
 by_cases hf:rankKid A=1
 · rw[if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
   exact sheet_charge ((hc.resolve_left (fun z=>by have:=z.1;omega)).2) he hm (ht A ha)
 rw[if_neg hf,if_pos hf]
 exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
  (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))
theorem peak_sum_charged(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a)(hm:E≤20):
  (∑P∈sponsors N C i Δ cut,chargedAt N C i E Δ cut P) ≤
   lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A))+965/1000*Settlement.scale:=by
 have seats:∀A∈kids Δ cut,seating N C i A∈sponsors N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
 unfold chargedAt reserveAt mine
 rw[sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
 obtain⟨h₁,h₂⟩:=q.peak_heights s h
 unfold Settlement.scale
 linarith only[h₁,h₂,q.peak_child_adjustments s h hm]
theorem peak_net_total(s:Selection N G C E L f (bp0 :: peakLane) i j)
  (h:PeakLimits M a)(hm:E≤20)(pick:Ideal R→Family):
  (Δ.card:ℚ) ≤
   (∑P∈sponsors N C i Δ cut,(registerRow N C i E Δ cut pick P).N)*Settlement.scale +
   (lineBill (kids Δ cut) (fun A=>closeTime i N C (seating N C i A))+965/1000*Settlement.scale):=by
 apply le_trans _ (add_le_add le_rfl (q.peak_sum_charged s h hm))
 rw[←q.count_bags,Finset.sum_mul,←sum_add_distrib]
 exact sum_le_sum fun P hp=>netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
/- AtlasGraphPower71 -/
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
theorem power_colon(h:NZ P F)(n:ℕ):
  (P⊔Ideal.span {F^(n+1)}).colon {F}=P⊔Ideal.span {F^n}:=by
 ext x
 rw[Submodule.mem_colon_singleton]
 constructor
 · intro hx
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
   obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
   have hu':x-y*F^n∈P:=by
    apply h
    rw[show F*(x-y*F^n)=u by rw[pow_succ] at he;linear_combination -he]
    exact hu
   simpa using Submodule.add_mem_sup hu' (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩:y*F^n∈Ideal.span {F^n})
 intro hx
 obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hx
 obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
 rw[smul_eq_mul,add_mul,mul_assoc,←pow_succ]
 exact Submodule.add_mem_sup (P.mul_mem_right _ hu) (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩)
theorem power_nested(P:Ideal R)(F:R)(n:ℕ):
  P⊔Ideal.span {F^(n+1)}⊔Ideal.span {F}=P⊔Ideal.span {F}:=by
 rw[sup_assoc]
 congr 1
 apply sup_eq_right.mpr
 apply Ideal.span_le.mpr
 apply Set.singleton_subset_iff.mpr
 rw[pow_succ]
 exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F)
theorem power_lower(hf:NZ P F)(hl:ProperList L)(hd:dim P≤L.length+1)(hn:0<n):
  (n:ℚ)*mixed (P⊔Ideal.span {F}) L≤ mixed (P⊔Ideal.span {F^n}) L:=by
 induction n,hn using Nat.le_induction with
 | base=>simp
 | succ n hn ih=>
  have hh:=symbol_split hl ((hf.pow (n+1)).cut_dim hd) F
  rw[power_colon hf,power_nested] at hh
  have he:mixed (P⊔Ideal.span {F}) L+mixed (P⊔Ideal.span {F^n}) L ≤
    mixed (P⊔Ideal.span {F^(n+1)}) L:=by
   unfold mixed
   exact_mod_cast hh
  push_cast
  linarith only[he,ih]
theorem power_compare(hf:NZ P F)(hl:ProperList L)(hd:dim P≤L.length+1)
  (hn:0<n)(h:F^n-H∈P)(hu:Good U)(hv:H∈U):
  (n:ℚ)*mixed (P⊔Ideal.span {F}) L≤ mixed P (U::L):=by
 have hq:NZ P H:=by
  intro x hx
  apply hf.pow n
  have hx':=P.mul_mem_right x h
  rw[sub_mul] at hx'
  simpa using P.add_mem hx' hx
 have hh:P⊔Ideal.span {F^n}=P⊔Ideal.span {H}:=by
  apply le_antisymm<;>apply sup_le le_sup_left<;>apply Ideal.span_le.mpr <;>
   apply Set.singleton_subset_iff.mpr
  · simpa using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self H)
  simpa using Submodule.add_mem_sup (P.neg_mem h) (Ideal.mem_span_singleton_self (F^n))
 refine(power_lower hf hl hd hn).trans ?_
 rw[hh]
 exact hq.mixed_cut hl hd hu hv
end
/- AtlasGraphFloor71 -/
section
theorem solid_standard(hp:P≠ ⊤)(hd:dim P=d):
  (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω)≤area5 P d:=by
 have h:=degree_power_sub P (full_simplex 14448 le_rfl)
 rw[hd] at h
 rw[div_pow,div_mul_eq_mul_div,area5]
 exact div_le_div_of_nonneg_right h (by positivity)
theorem solid_floor(hp:P≠ ⊤)(hd:dim P=d):
  (14448/88024:ℚ)^d≤area5 P d:=by
 let D:=standard (Fin 5) Ω
 have hh:0<deg P D:=deg_positive hp (standard_good ..) (standard_ample _ _)
 have h:1≤deg P D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol P (List.replicate (dim P) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) D) by omega)
 exact le_trans (le_mul_of_one_le_right (by positivity) h) (solid_standard hp hd)
def edgeCost(U:System)(P:Ideal R)(d:ℕ):=
 mixed P (U::List.replicate d stageBox)/88024^d
theorem edge_nn(hu:Good U)(hd:dim P=d+1):0≤edgeCost U P d:=
 div_nonneg (mixed_nonneg ((ProperList.replicate (padded_good ..) _).cons hu) (by simp[hd]))
  (by positivity)
theorem graph_minimum(hp:P.IsPrime)(hd:dim P=d+1)(hs:Nonconstant P 3)
  (he:pEquation∈P)(hm:P≤ stamp g w₀ z₀):
  p7000*(14448/88024:ℚ)^d≤edgeCost T P d:=by
 let F:=shiftCoord 3 (point g w₀ z₀)
 let H:=shiftCoord 4 (point g w₀ z₀)
 have hn:F∉P:=hs _
 have hf:NZ P F:=fun x h=>(hp.mem_or_mem h).resolve_left hn
 have h₁:P⊔Ideal.span {F}≤ stamp g w₀ z₀:=
  sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
 have h₂:=stamp_prime g w₀ z₀
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₃:dim D₀+1=dim P:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:dim (P⊔Ideal.span {F})=d:=
  le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
 have h₅:=solid_floor (show P⊔Ideal.span {F}≠ ⊤ from fun e=>h₂.ne_top (top_unique (e ▸ h₁))) h₄
 have hx:F^p7000-H∈P:=by
  let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  unfold F H shiftCoord
  rw[sub_pow_char,←map_pow,←(show point g w₀ z₀ 4=point g w₀ z₀ 3^p7000 from seeds_eq g w₀ z₀),show ∀a b c:R,a-b-(c-b)=a-c by intros;ring]
  exact he
 have hh:H∈T:=by
  apply T.sub_mem
  · rw[T_varied];exact Submodule.subset_span (by simp)
  exact Submodule.one_le.mpr T_good.1 (Submodule.mem_one.mpr ⟨point g w₀ z₀ 4,rfl⟩)
 have hv:=power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) d)
  (by simp[hd]) (show 0<p7000 by decide) hx T_good hh
 refine(mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg p7000)).trans ?_
 rw[area5,deg,h₄,←mul_div_assoc,edgeCost]
 exact div_le_div_of_nonneg_right hv (by positivity)
end
/- AtlasEdgeCost71 -/
section
theorem edge_low(hu:Good U)(hv:Good V)(h:stageBox=U*V^n)(hd:dim P=d+1):
  ((n:ℚ)/88024)*edgeCost V P d≤area5 P (d+1):=by
 have hl:=ProperList.replicate (show Good stageBox from padded_good ..) d
 have hv':n*mixed P (V::List.replicate d stageBox)≤deg P stageBox:=by
  rw[deg,hd,List.replicate_succ]
  conv_rhs=>arg 2;lhs;rw[h]
  rw[mixed_plus hl (by simp[hd]) hu hv]
  exact le_add_of_nonneg_left (mixed_nonneg (hl.cons hu) (by simp[hd]))
 rw[edgeCost,area5,pow_succ]
 convert div_le_div_of_nonneg_right hv' (show(0:ℚ)≤88024^d*88024 by positivity) using 1
 ring
theorem edge_t(hd:dim P=d+1):
  Settlement.B*edgeCost T P d≤area5 P (d+1):=by
 have hh:=edge_low (jet_good.mul (S_good.pow _)) T_good full_face hd
 push_cast at hh
 exact hh
theorem other_face : stageBox = «Y» * T^276800 * S^3120000 := by
 rw[full_face,mul_right_comm]
theorem edge_s(hd:dim P=d+1):
  Settlement.A*edgeCost S P d≤area5 P (d+1):=by
 have hh:=edge_low (jet_good.mul (T_good.pow _)) S_good other_face hd
 push_cast at hh
 exact hh
theorem edge_square(hp:P.IsPrime)(hd:dim P=3)(hs:Nonconstant P 3)(hu:Good U):
  mixed P [S,U,S]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hm:=generic_dimension slotsS hp (independent_slotsS hp hs)
 rw[hd,Fintype.card_fin] at hm
 have hj:dim (P.map (generic slotsS Ω))≤2:=by omega
 have h₁:=hu.change_system (Generic 1) (generic slotsS Ω)
 have he:=mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) U])
  (by simpa[ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[mixed_perm (I:=P) ((repeat_pair hu S_good).cons S_good) hd.le ((List.Perm.swap S U []).cons S),
  mixed_slotsS hp hs (repeat_pair S_good hu) (by simp[hd]),List.map_cons,List.map_cons,
  List.map_nil,S_image,he]
end
/- AtlasEdgeTriple71 -/
section
theorem edge_expand(hp:P.IsPrime)(hd:dim P=3)(hs:Nonconstant P 3)
  (hu:Good U)(n:ℕ):
  mixed P [S,U*S^n,U*S^n]=mixed P [U,U,S] ∧
  3*n*mixed P [S,U*S^n,U*S^n]≤ mixed P [U*S^n,U*S^n,U*S^n]:=by
 have hh:=hu.mul (S_good.pow n)
 have h₁:mixed P [U,S,S]=0:=(mixed_perm ((repeat_pair S_good S_good).cons hu) hd.le
  (List.Perm.swap S U [S])).trans (edge_square hp hd hs hu)
 have h₃:=mixed_nonneg (I:=P) ((repeat_pair hu hu).cons hu) hd.le
 rw[mixed_plus (J:=P) (repeat_pair hh hh) hd.le hu S_good,
  full_seed (J:=P) S_good hu S_good hd,full_seed (J:=P) hu hu S_good hd,h₁,
  edge_square hp hd hs S_good,edge_square hp hd hs hu]
 constructor
 · ring
 linarith only[h₃]
theorem edge_three(hp:P.IsPrime)(hd:dim P=3)(hs:Nonconstant P 3):
  3*Settlement.A*edgeCost S P 2≤area5 P 3 ∧
  2*Settlement.B*degreeG P≤edgeCost S P 2:=by
 have hh:=edge_expand hp hd hs (jet_good.mul (T_good.pow 276800)) 3120000
 rw[←other_face] at hh
 have hh':=hh.1
 have he:=hh.2
 have hw : mixed P [«Y»*T^276800,«Y»*T^276800,S] = mixed P [S,«Y»*T^276800,«Y»*T^276800] :=
  mixed_perm ((repeat_pair (jet_good.mul (T_good.pow _)) S_good).cons
   (jet_good.mul (T_good.pow _))) hd.le
   (((List.Perm.swap S _ []).cons _).trans (List.Perm.swap S _ [_]))
 rw[hw,full_seed S_good jet_good T_good hd] at hh'
 have h₁:=mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons jet_good) hd.le
 have h₂:=mixed_nonneg (I:=P) ((repeat_pair S_good T_good).cons T_good) hd.le
 rw[area5,deg,hd,edgeCost,degreeG,Settlement.A,Settlement.B]
 simp only[List.replicate_succ,List.replicate_zero]
 push_cast at hh' he
 constructor<;>linarith only[hh',he,h₁,h₂]
end
end Iris71.Certificate.Corridor.Section
end
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R
open MvPolynomial (aeval)
open Iris71.Height
variable{v:K}
theorem stamp_le_of_coord(h:∀i,shiftCoord i (point g w₀ v)∈J):
  stamp g w₀ v≤J:=by
 have he:Ideal.Quotient.mkₐ Ω J =
   (Algebra.ofId Ω (R ⧸ J)).comp (aeval (R:=Ω) (point g w₀ v)):=by
  apply MvPolynomial.algHom_ext
  intro i
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X]
  exact Ideal.Quotient.eq.mpr (h i)
 intro F hF
 change aeval (R:=Ω) (point g w₀ v) F=0 at hF
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw[←Ideal.Quotient.mkₐ_eq_mk Ω,he,AlgHom.comp_apply,hF,map_zero]
theorem two_coords(hp:P.IsPrime)(hd:dim P=2)
  (hz:P≤ stamp g w₀ v):
  ∃i≠(2:Fin 5),shiftCoord i (point g w₀ v)∉P:=by
 by_contra! h
 let F:=shiftCoord 2 (point g w₀ v)
 have hm:stamp g w₀ v≤P⊔Ideal.span {F}:=by
  apply stamp_le_of_coord
  intro i
  by_cases hi:i=2
  · subst i
    exact(le_sup_right:Ideal.span {F}≤P⊔Ideal.span {F})
     (Ideal.subset_span (Set.mem_singleton _))
  exact(le_sup_left:P≤P⊔Ideal.span {F}) (h i hi)
 have hu:P⊔Ideal.span {F}≤ stamp g w₀ v:=
  sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
 have hn:F∉P:=by
  intro ha
  have h₀:=dim_anti (hm.trans (sup_le le_rfl
   (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))))
  rw[stamp_dim] at h₀
  omega
 have h₂:=stamp_prime g w₀ v
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le hu
 have h₃:dim D₀+1=dim P:=
  MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:=dim_anti (hm.trans h₀.le)
 rw[stamp_dim] at h₄
 omega
theorem strong_axis(i:Fin 5)(hi:i≠2)(y:Fin 5→Ω)(r:ℕ)(hr:r≤28896):
  shiftCoord i y^r∈stageBox:=by
 have hh:(varied Ω (MvPolynomial.X i:R))^r≤ stageBox:=by
  apply varied_le
  intro n hn
  rw[stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff,
   MvPolynomial.support_X_pow]
  intro m hm
  simp only[Finset.mem_coe,Finset.mem_singleton] at hm
  subst m
  let u:=Finsupp.single i n
  change u 0+u 1+u 2≤88024∧u 1+2*u 2≤28896∧_
  have h₀ (j:Fin 5):u j≤n:=by
   rw[show u=Finsupp.single i n from rfl,Finsupp.single_apply]
   split<;>omega
  have hz:u 2=0:=Finsupp.single_eq_of_ne hi.symm
  refine⟨by have:=h₀ 0;have:=h₀ 1;omega,by have:=h₀ 1;omega,?_⟩
  intro k
  fin_cases k
  · change u 3≤3120000;exact(h₀ _).trans (by omega)
  change u 4≤276800;exact(h₀ _).trans (by omega)
 refine hh (Submodule.pow_mem_pow _ ?_ r)
 refine Submodule.sub_mem _ (varied_var _) ?_
 exact Submodule.one_le.mpr (varied_good _).1 (Submodule.mem_one.mpr ⟨y i,rfl⟩)
theorem marked_surface(hp:P.IsPrime)(hd:dim P=2)(hz:P≤ stamp g w₀ v):
  (28896*14448:ℚ)≤ mixed P (List.replicate 2 stageBox):=by
 obtain⟨i,hi,hn⟩:=two_coords hp hd hz
 let F:=shiftCoord i (point g w₀ v)
 have hf:NZ P F:=fun x h=>(hp.mem_or_mem h).resolve_left hn
 have h₁:P⊔Ideal.span {F}≤ stamp g w₀ v:=
  sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
 have h₂:=stamp_prime g w₀ v
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₃:dim D₀+1=dim P:=
  MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:dim (P⊔Ideal.span {F})=1:=
  le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
 have h₅:=solid_floor (show P⊔Ideal.span {F}≠ ⊤ from fun e=>h₂.ne_top (top_unique (e ▸ h₁))) h₄
 have hx (r:ℕ) (hr:0<r) (hr':r≤28896):=
  power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) 1)
   (by simp[hd]) hr (show F^r-F^r∈P from by rw[sub_self];exact zero_mem _)
   (show Good stageBox from padded_good ..) (strong_axis i hi (point g w₀ v) r hr')
 have hv:=hx 28896 (by decide) le_rfl
 rw[area5,deg,h₄] at h₅
 norm_num[List.replicate_succ] at hv h₅ ⊢
 linarith only[hv,h₅]
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
/- AtlasSeedSingle71 -/
section
theorem single_s(hz:On g w₀ J Γ)(hv:¬ Nonconstant J 3):
  (Γ.card:ℚ)≤1:=by
 obtain⟨c,hc⟩:=not_forall_not.mp hv
 have he (z:K) (hx:z∈Γ):point g w₀ z 3=c:=by
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hz z hx _ hc
 suffices Γ.card≤1 by exact_mod_cast this
 exact Finset.card_le_one.mpr fun x hx y hy=>
  seed_injective g w₀ ((he x hx).trans (he y hy).symm)
theorem single_t(hz:On g w₀ J Γ)(hv:¬ Nonconstant J 4):
  (Γ.card:ℚ)≤1:=by
 let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
 obtain⟨c,hc⟩:=not_forall_not.mp hv
 have he (z:K) (hx:z∈Γ):point g w₀ z 3^p7000=c:=by
  rw[←(show point g w₀ z 4=point g w₀ z 3^p7000 from seeds_eq g w₀ z)]
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hz z hx _ hc
 suffices Γ.card≤1 by exact_mod_cast this
 exact Finset.card_le_one.mpr fun x hx y hy=>seed_injective g w₀
  (frobenius_inj Ω p7000 ((he x hx).trans (he y hy).symm))
theorem seed_rise(hp:P.IsPrime)(hj:J.IsPrime)(hi:P≤J)
  (hd:seedIdeal P≠ ⊥)(hf:pEquation∉P)(hg:pEquation∈J):
  dim (seedIdeal J)=0:=by
 let f:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 0^p7000-MvPolynomial.X 1
 have he (D₀:Ideal R):f∈seedIdeal D₀↔pEquation∈D₀:=by
  rw[seedIdeal,Ideal.mem_comap]
  unfold f
  rw[map_sub,map_pow,MvPolynomial.rename_X,MvPolynomial.rename_X]
  rfl
 have hs:seedIdeal P<seedIdeal J:=
  lt_of_le_not_ge (Ideal.comap_mono hi) fun h=>hf ((he P).mp (h ((he J).mpr hg)))
 have ht:(seedIdeal P).IsPrime:=hp.comap _
 have hu:=dim_strict ht hs (show(seedIdeal J).IsPrime from hj.comap _).ne_top
 have hv:=dim_strict (show(⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
  (bot_lt_iff_ne_bot.mpr hd) ht.ne_top
 rw[dim_zero_ideal,Fintype.card_fin] at hv
 omega
theorem seed_constant(hj:J.IsPrime)(hd:dim (seedIdeal J)=0)
  (hm:J≤ stamp g w₀ z₀):¬ Nonconstant J 3:=by
 have ht:(seedIdeal J).IsPrime:=hj.comap _
 have hs:(seedIdeal (stamp g w₀ z₀)).IsPrime:=(stamp_prime ..).comap _
 have he:=prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by rw[hd];exact Nat.zero_le _)
 let f:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 0-MvPolynomial.C (point g w₀ z₀ 3)
 have hv (D₀:Ideal R):f∈seedIdeal D₀↔shiftCoord 3 (point g w₀ z₀)∈D₀:=by
  rw[seedIdeal,Ideal.mem_comap]
  unfold f
  rw[map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
  rfl
 exact fun h=>h _ ((hv J).mp (he.symm ▸ (hv _).mpr (shiftCoord_in _ _)))
end
/- AtlasSeedCount71 -/
section
theorem edge_charge(hp:P.IsPrime)(hd:dim P=d+1)(hi:seedIdeal P≠ ⊥)
  (hf:pEquation∉P)(hz:On g w₀ P Γ):
  (14448/88024:ℚ)^d*Γ.card≤p7000*edgeCost S P d+edgeCost T P d:=by
 obtain⟨D₀,hq⟩:=proper_cut hp hf hd
 have hh:=div_sum hq hp hd hf hz (fun z _=>pEquation_zero g w₀ z)
  (show(0:ℚ)≤14448^d by positivity) (price:=fun J=>mixed J (List.replicate d stageBox))
  (by
   intro J hJ δ hδ hv
   obtain⟨hj,hle,hf',hd'⟩:=hq.has J hJ
   have ho:(δ.card:ℚ)≤1:=by
    rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
    · simp
    exact single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
     (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hv z hz' _ h))
   have he:=area5_floor hj hd'
   rw[div_pow,area5,deg,hd'] at he
   exact(mul_le_of_le_one_right (by positivity) ho).trans
    ((div_le_div_iff_of_pos_right (by positivity)).mp he))
 have hl:=ProperList.replicate (show Good stageBox from padded_good ..) d
 have hk (n:ℕ) {D:List (Ideal R)}
   (q:Divisor P (MvPolynomial.X 3^n-MvPolynomial.X 4) d D):
   (D.map (fun J=>mixed J (List.replicate d stageBox))).sum ≤
   n*mixed P (S::List.replicate d stageBox)+mixed P (T::List.replicate d stageBox):=by
  have he:=q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
  rw[mixed_mul hl (by simp[hd]) (S_good.pow n) T_good,mixed_pow hl (by simp[hd]) S_good] at he
  exact he
 rw[edgeCost,edgeCost,div_pow,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
 exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
theorem surface_charge(hp:P.IsPrime)(hd:dim P=2+1)(hi:seedIdeal P≠ ⊥)
  (hf:pEquation∉P)(hz:On g w₀ P Γ):
  ((28896*14448:ℚ)/88024^2)*Γ.card≤p7000*edgeCost S P 2+edgeCost T P 2:=by
 obtain⟨D₀,hq⟩:=proper_cut hp hf hd
 have hh:=div_sum hq hp hd hf hz (fun z _=>pEquation_zero g w₀ z)
  (show(0:ℚ)≤28896*14448 by positivity) (price:=fun J=>mixed J (List.replicate 2 stageBox))
  (by
   intro J hJ δ hδ hv
   obtain⟨hj,hle,hf',hd'⟩:=hq.has J hJ
   rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
   · have he:=area5_floor hj hd'
     rw[div_pow,area5,deg,hd'] at he
     rw[Finset.card_empty,Nat.cast_zero,mul_zero]
     exact le_trans (by positivity) ((div_le_div_iff_of_pos_right (by positivity)).mp he)
   have ho:=single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
     (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hv z hz' _ h))
   have he:=marked_surface hj hd' (g:=g) (w₀:=w₀) (v:=z) (fun _ h=>hv z hz' _ h)
   exact(mul_le_of_le_one_right (show(0:ℚ)≤28896*14448 by positivity) ho).trans he)
 have hl:=ProperList.replicate (show Good stageBox from padded_good ..) 2
 have hk (n:ℕ) {D:List (Ideal R)}
   (q:Divisor P (MvPolynomial.X 3^n-MvPolynomial.X 4) 2 D):
   (D.map (fun J=>mixed J (List.replicate 2 stageBox))).sum ≤
   n*mixed P (S::List.replicate 2 stageBox)+mixed P (T::List.replicate 2 stageBox):=by
  have he:=q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
  rw[mixed_mul hl (by simp[hd]) (S_good.pow n) T_good,mixed_pow hl (by simp[hd]) S_good] at he
  exact he
 rw[edgeCost,edgeCost,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
 exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
end
end
end Iris71.Certificate.Corridor.Section
end
end
section
/- AtlasTrace71 -/
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable{d₀ w₁ a₁ m:ℕ}{Q₁ Q₂:Raw}{q:ℚ}{I₁:Finset K}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
def seedCap(a:ℕ):Fin 2→ℕ:= ![a,0]
structure Trace(g:Decoders) (w₀:K) (Γ:Finset K) (k d w a:ℕ) (q:ℚ) where
 e:(Fin 3 ⊕ Fin k) ≃ Fin (3+k)
 b:Fin k→ℕ
 pos:∀i,0<b i
 J:Ideal (MvPolynomial (Fin (3+k)) Ω)
 prime:J.IsPrime
 size:dim J=1
 x:K→Fin (3+k)→Ω
 inj:Set.InjOn x ↑Γ
 on:∀z∈Γ,x z∈MvPolynomial.zeroLocus Ω J
 bound:mixed J [boxSpace e Ω d w b]≤q
 lift:∀{n F},F∈tile slots d w (seedCap a) n →
  ∃f,f∈tile e d w b n∧ ∀z,eval (x z) f=eval (point g w₀ z) F
namespace Trace
variable(tr:Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem proper(hs:Γ'⊆Γ)(hF:Bound Q₁ d w₁ (seedCap a₁))
  (hz:∀z∈Γ',eval (physicalPoint g w₀ z) Q₁=0)
  (hv:∃z∈Γ,eval (physicalPoint g w₀ z) Q₁≠0):(Γ'.card:ℚ)≤q:=by
 have h:includeRaw Q₁∈tile slots d w₁ (seedCap a₁) 1:=by
  simpa[tile] using bound_raw.mp hF
 obtain⟨f,hf,he⟩:=tr.lift h
 have he' (z:K):aeval (tr.x z) f =
   algebraMap BaseField Ω (eval (physicalPoint g w₀ z) Q₁):=by
  rw[MvPolynomial.aeval_eq_eval,he,←MvPolynomial.aeval_eq_eval,raw_eval]
 have hn:f∉tr.J:=by
  intro hh
  obtain⟨z,hz',hv⟩:=hv
  have h₀:=tr.on z hz' f hh
  exact hv ((map_eq_zero_iff _ (algebraMap BaseField Ω).injective).mp ((he' z).symm.trans h₀))
 have hh:=Height.point_cut (u:=Γ'.attach) (z:=fun z=>tr.x z) tr.prime tr.size.le
  (box_good tr.e Ω d w₁ tr.b) hn (by simpa[tile] using hf)
  (fun i j h=>Subtype.ext (tr.inj (hs i.property) (hs j.property) h))
  (fun z _ a ha=>tr.on z (hs z.property) a ha)
  (fun z _=>by rw[he',hz _ z.property,map_zero])
 simpa using hh.trans tr.bound
end Trace
end
/- AtlasTracePrice71 -/
section
namespace Trace
variable(tr:Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem doubled{F:R}(hF:F∈tile slots (2*d) (2*w₁) (fun i=>2*seedCap a₁ i) n):
  ∃f,f∈tile tr.e (2*d) (2*w₁) (fun i=>2*tr.b i) n ∧
   ∀z,eval (tr.x z) f=eval (point g w₀ z) F:=by
 simp only[tile,←mul_assoc] at hF ⊢
 exact tr.lift (n:=n*2) hF
theorem regular(hw:1≤w₁)(hd:w₁≤d)(hm:w₁=2*m)
  (hs:Γ'⊆Γ)(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5566)(hΓ:Γ⊆Δ)
  (hF:Bound Q₁ d w₁ (seedCap a₁))
  (hz:∀z∈Γ',eval (physicalPoint g w₀ z) Q₁=0)
  (hv:∀z∈Γ',eval (physicalPoint g w₀ z) (pderiv 2 Q₁)≠0):
  (Γ'.card:ℚ)≤264012*q:=by
 have hx:∀z∈Γ',aeval (point g w₀ z) (includeRaw Q₁)=0:=
  fun z h=>by rw[raw_eval,hz z h,map_zero]
 have hr:∀z∈Γ',eval (point g w₀ z) (includeRaw (implicitMotor Q₁).B)≠0:=by
  intro z h
  apply(implicit_sep _).mpr
  rw[includeRaw,MvPolynomial.pderiv_map]
  change aeval (point g w₀ z) (includeRaw (pderiv 2 Q₁))≠0
  rw[raw_eval,ne_eq,map_eq_zero_iff _ (algebraMap BaseField Ω).injective]
  exact hv z h
 have hc:=nbs1 hx hr
 have hd':=implicit_speed hF hw hd
 obtain⟨A₀,hA,he⟩:=tr.doubled hd'.tile_B
 choose G₀ hg he' using fun i=>tr.doubled (hd'.tile_G i)
 have hu:Ruling.Tuned.Coverage tr.J tr.e (2*d) (2*w₁) (fun i=>2*tr.b i):=
  Ruling.Tuned.Coverage.of_coordinates hd'.positive (hd'.positive.trans hd'.range)
   (fun i=> .inl (Nat.mul_pos (by decide) (tr.pos i)))
 have h₁:(Γ'.card:ℚ)≤66003^1*mixed tr.J (List.replicate 1
   (tile tr.e (2*d) (2*w₁) (fun i=>2*tr.b i) 2)):=by
  refine hu.price hd'.range hA (fun i _=>hg i) pk hh (hs.trans hΓ) ?_ ?_
   (tr.inj.mono (Finset.coe_subset.mpr hs)) tr.prime le_rfl tr.size
   (fun z h=>tr.on z (hs h))
  · intro z h i hi
    rw[he,he']
    exact hc z h i hi
  intro z h
  rw[he];exact hr z h
 have h₂:tile tr.e (2*d) (2*w₁) (fun i=>2*tr.b i) 2 =
   boxSpace tr.e Ω d w₁ tr.b^4:=by
  subst w₁
  rw[tile,box_power_eq tr.e (by omega:2*m≤d)]
  simp only[←mul_assoc]
  rfl
 rw[List.replicate_one,h₂,mixed_pow (l:=[]) (by simp[ProperList]) tr.size.le (box_good ..)] at h₁
 norm_num at h₁
 linarith only[tr.bound,h₁]
end Trace
end
/- AtlasTraceGrant71 -/
section
def grantSize(d m a:ℕ):=(m+1)^2*(d-m+1)*(a+1)
def Grant(g:Decoders)(w₀:K)(Γ:Finset K)(d w a:ℕ)(H:Raw):Prop:=
 H≠0∧Bound H d w (seedCap a)∧ ∀z∈Γ,eval (physicalPoint g w₀ z) H=0
theorem obtain_grant(g:Decoders)(w₀:K)(hd:2*m≤d)
  (hc:Γ.card<grantSize d m a₁):
  ∃H:Raw,Grant g w₀ Γ d (2*m) a₁ H:=by
 let D₀:=boxSpace slots BaseField d (2*m) (seedCap a₁)
 let T₀:D₀ →ₗ[BaseField] (Γ→BaseField):=LinearMap.pi fun z=>
  (aeval (R:=BaseField) (physicalPoint g w₀ z)).toLinearMap.comp D₀.subtype
 have hm:=boxSpace_rank slots BaseField hd (seedCap a₁) 1
 rw[pow_one] at hm
 have he:Module.finrank BaseField D₀=grantSize d m a₁:=by
  simpa[seedCap,grantSize,Fin.prod_univ_two,D₀] using hm
 by_contra! hn
 have hi:Function.Injective T₀:=by
  apply(injective_iff_map_eq_zero T₀).mpr
  intro H hH
  apply Subtype.ext
  by_contra ht
  refine hn H ⟨ht,H.property,fun z hz=> ?_⟩
  rw[←MvPolynomial.aeval_eq_eval]
  exact congrFun hH ⟨z,hz⟩
 have h₁:=LinearMap.finrank_le_finrank_of_injective hi
 rw[he] at h₁
 simp only[Module.finrank_pi,Fintype.card_coe] at h₁
 omega
theorem Trace.grant(tr:Trace g w₀ Γ k d w₁ a₁ q)(hd:2*m≤d)(hw:2*m≤w₁)
  (hq:0≤q)(hn:q+1<grantSize d m a₁)(hc:q<Γ.card):
  ∃H:Raw,Grant g w₀ Γ d (2*m) a₁ H:=by
 have h₀: ⌊q⌋₊+1≤Γ.card:=Nat.succ_le_of_lt (Nat.floor_lt hq |>.mpr hc)
 have h₁: ⌊q⌋₊+1<grantSize d m a₁:=by
  exact_mod_cast (add_le_add_left (Nat.floor_le hq) (1:ℚ)).trans_lt hn
 obtain⟨δ,hδ,hδ'⟩:=Finset.exists_subset_card_eq h₀
 obtain⟨H,hH,hB,hz⟩:=obtain_grant g w₀ hd (Γ:=δ) (a₁:=a₁) (by omega)
 refine⟨H,hH,hB,?_⟩
 by_contra! he
 have hk:=tr.proper hδ (hB.mono_idx hw) hz he
 rw[hδ',Nat.cast_add,Nat.cast_one] at hk
 exact(Nat.lt_floor_add_one q).not_ge hk
theorem Grant.least(hG:∃H:Raw,Grant g w₀ Γ d w₁ a₁ H):
  ∃H:Raw,Grant g w₀ Γ d w₁ a₁ H ∧
   ∀F:Raw,Grant g w₀ Γ d w₁ a₁ F→H.totalDegree≤F.totalDegree:=by
 let Z₁:=fun n=> ∃H:Raw,Grant g w₀ Γ d w₁ a₁ H∧H.totalDegree=n
 have hex:∃n,Z₁ n:=by obtain⟨H,h⟩:=hG;exact⟨_,H,h,rfl⟩
 obtain⟨H,hH,hn⟩:=Nat.find_spec hex
 exact⟨H,hH,fun F hF=>hn.le.trans (Nat.find_min' hex ⟨F,hF,rfl⟩)⟩
end
/- AtlasTraceSeed71 -/
section
theorem Grant.seed_only(hG:Grant g w₀ Γ d w₁ a₁ Q₁)
  (h₀:degreeOf 0 Q₁=0)(h₁:degreeOf 1 Q₁=0)(h₂:degreeOf 2 Q₁=0):
  Γ.card≤a₁:=by
 have hb:Bound Q₁ 0 0 (seedCap a₁):=by
  apply bound_iff.mpr
  intro e he
  have hx:=degreeOf_le_iff.mp h₀.le _ he
  have hy:=degreeOf_le_iff.mp h₁.le _ he
  have hz:=degreeOf_le_iff.mp h₂.le _ he
  exact⟨by omega,by omega,(bound_iff.mp hG.2.1 e he).2.2⟩
 have he:includeRaw Q₁∈(varied Ω (MvPolynomial.X 3:R))^a₁:=by
  rw[←S_varied,S,seeds_pow]
  have hh:(fun i:Fin 2=>a₁*(![1,0] i))=seedCap a₁:=by
   funext i;fin_cases i<;>simp[seedCap]
  rw[hh]
  exact bound_raw.mp hb
 let π:=Polynomial.aeval (R:=Ω) (MvPolynomial.X 3:R)
 let W:=(Polynomial.degreeLE Ω a₁).map π.toLinearMap
 have hh:(varied Ω (MvPolynomial.X 3:R))^a₁≤W:=by
  apply Height.varied_le
  intro i hi
  exact⟨Polynomial.X^i,Polynomial.mem_degreeLE.mpr (by simpa using hi),Polynomial.aeval_X_pow _⟩
 obtain⟨f,hf,hf'⟩:=hh he
 change Polynomial.aeval (MvPolynomial.X 3:R) f=includeRaw Q₁ at hf'
 have hn:f≠0:=by
  intro h
  rw[h,map_zero] at hf'
  exact hG.1 (raw_injective (hf'.symm.trans (map_zero _).symm))
 have hc:Γ.image (fun z=>point g w₀ z 3)⊆f.roots.toFinset:=by
  intro y hy
  obtain⟨z,hz,rfl⟩:=mem_image.mp hy
  rw[Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
  have hv:=congrArg (aeval (R:=Ω) (point g w₀ z)) hf'
  rw[←Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X,raw_eval,hG.2.2 _ hz,map_zero] at hv
  simpa only[Polynomial.coe_aeval_eq_eval] using hv
 have hc':=Finset.card_le_card hc
 rw[Finset.card_image_of_injective _ (seed_injective g w₀)] at hc'
 exact hc'.trans ((Multiset.toFinset_card_le _).trans
  ((Polynomial.card_roots' _).trans (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hf))))
end
/- AtlasTraceTurn71 -/
section
theorem raw_partial(h:Bound Q₁ d w₁ (seedCap a₁))(j:Fin 5):
  Bound (pderiv j Q₁) d w₁ (seedCap a₁):=by
 apply bound_iff.mpr
 intro e he
 obtain⟨h₀,h₁,h₂,h₃⟩:=bound_iff.mp h _ (support_partial he)
 simp only[Finsupp.add_apply] at *
 exact⟨by omega,by omega,by omega,by omega⟩
theorem Grant.usable(h:Grant g w₀ Γ d w₁ a₁ Q₁)
  (hm:∀F:Raw,Grant g w₀ Γ d w₁ a₁ F→Q₁.totalDegree≤F.totalDegree)
  (hd:d<p7000)(hj:i₀=0∨i₀=1∨i₀=2)(hv:degreeOf i₀ Q₁≠0):
  ∃z∈Γ,eval (physicalPoint g w₀ z) (pderiv i₀ Q₁)≠0:=by
 have hx:degreeOf i₀ Q₁<p7000:=by
  apply lt_of_le_of_lt _ hd
  apply degreeOf_le_iff.mpr
  intro e he
  have ht:=(bound_iff.mp h.2.1 _ he).1
  rcases hj with rfl | rfl | rfl<;>omega
 have hn:pderiv i₀ Q₁≠0:=by
  apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
  rw[Ne,CharP.cast_eq_zero_iff BaseField p7000]
  exact fun hh=>hx.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hh)
 by_contra! hh
 exact(partial_smaller hn).not_ge (hm _ ⟨hn,raw_partial h.2.1 _,hh⟩)
theorem drift_steps(hv:degreeOf 1 Q₁=0)(hw:degreeOf 2 Q₁=0):
  degreeOf 2 (Flow.move Q₁)=0∧pderiv 1 (Flow.move Q₁)=pderiv 0 Q₁:=by
 have hd {F:Raw} (h:degreeOf 1 F=0):pderiv 1 F=0:=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 have hx (j:Fin 5):degreeOf j (pderivX Q₁)≤degreeOf j Q₁:=
  degreeOf_le_iff.mpr fun _ h=>degreeOf_le_iff.mp le_rfl _ (support_pderivX_subset Q₁ h)
 rw[Flow.move,Flow.slope,hd hv,mul_zero,mul_zero,add_zero,Flow.drift]
 constructor
 · apply Nat.eq_zero_of_le_zero
   apply(MvPolynomial.degreeOf_add_le _ _ _).trans
   apply max_le ((hx _).trans hw.le)
   apply(MvPolynomial.degreeOf_mul_le _ _ _).trans
   have hh:=(deriv_degree 2 0 Q₁).trans hw.le
   simpa[MvPolynomial.degreeOf_X] using hh
 rw[map_add,hd (Nat.eq_zero_of_le_zero ((hx _).trans hv.le)),MvPolynomial.pderiv_mul,
  hd (Nat.eq_zero_of_le_zero ((deriv_degree 1 0 Q₁).trans hv.le)),pderiv_X_self]
 simp
theorem doubled_nonzero{z:K}(h:eval (physicalPoint g w₀ z) Q₁≠0):
  eval (physicalPoint g w₀ z) (2*Q₁)≠0:=by
 have hn:((2:ℕ):BaseField)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff BaseField p7000]
  decide
 rw[map_mul,map_ofNat]
 exact mul_ne_zero (by simpa using hn) h
end
/- AtlasTraceMotion71 -/
section
theorem Grant.use_move(hG:Grant g w₀ Γ d w₁ a₁ Q₁)(hv:degreeOf 2 Q₁=0)
  (z:K)(hz:z∈Γ):eval (physicalPoint g w₀ z) (Flow.move Q₁)=0:=by
 rw[move_eval _ _ _ _ hv,hG.2.2 _ hz,dX_zero]
theorem grant_motion(hg:∃Q:Raw,Grant g w₀ Γ d w₁ a₁ Q)
  (hc:a₁<Γ.card)(hd:d<p7000):
  ∃F:Raw,Bound F d (w₁+2) (seedCap a₁) ∧
   (∀z∈Γ,eval (physicalPoint g w₀ z) F=0) ∧
   ∃z∈Γ,eval (physicalPoint g w₀ z) (pderiv 2 F)≠0:=by
 obtain⟨H,hH,hm⟩:=Grant.least hg
 by_cases hw:degreeOf 2 H=0
 · by_cases hv:degreeOf 1 H=0
   · have h₀:degreeOf 0 H≠0:=fun e=>hc.not_ge (hH.seed_only e hv hw)
     obtain⟨z,hz,hz'⟩:=hH.usable hm hd (.inl rfl) h₀
     obtain⟨hu,hv'⟩:=drift_steps hv hw
     refine⟨Flow.move (Flow.move H),hH.2.1.move.move,fun i hi=> ?_,z,hz,?_⟩
     · rw[move_eval _ _ _ _ hu,hH.use_move hw _ hi,dX_zero]
     rw[active_slope hu,Flow.slope,hv']
     exact doubled_nonzero hz'
   obtain⟨z,hz,hz'⟩:=hH.usable hm hd (.inr (.inl rfl)) hv
   refine⟨Flow.move H,hH.2.1.move.mono_idx (by omega),hH.use_move hw,z,hz,?_⟩
   rw[active_slope hw,Flow.slope]
   exact doubled_nonzero hz'
 exact⟨H,hH.2.1.mono_idx (by omega),hH.2.2,hH.usable hm hd (.inr (.inr rfl)) hw⟩
theorem Trace.payment(tr:Trace g w₀ Γ k d (2*m+2) a₁ q)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5566)(hΓ:Γ⊆Δ)
  (hd:2*m+2≤d)(hl:d<p7000)(hq:0≤q)
  (hn:q+1<grantSize d m a₁)(hc:a₁<Γ.card):
  (Γ.card:ℚ)≤264013*q:=by
 by_cases ht:(Γ.card:ℚ)≤q
 · linarith
 obtain⟨H,hH,hz,hv⟩:=grant_motion (tr.grant (m:=m) (by omega) (by omega) hq hn (lt_of_not_ge ht)) hc hl
 let δ:=Γ.filter (fun z=>eval (physicalPoint g w₀ z) (pderiv 2 H)=0)
 have hs:δ⊆Γ:=Finset.filter_subset ..
 have h₁:=tr.proper hs (raw_partial hH 2) (fun z h=>(mem_filter.mp h).2) hv
 have h₂:=tr.regular (by omega) hd (by omega:2*m+2=2*(m+1))
  (Finset.sdiff_subset (s:=Γ) (t:=δ)) pk hh hΓ hH
  (fun i hi=>hz i (mem_sdiff.mp hi).1)
  (fun i hi he=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
 have he:((Γ \ δ).card:ℚ)+δ.card=Γ.card:=by exact_mod_cast card_sdiff_add_card_eq_card hs
 linarith only[h₁,h₂,he]
end
/- AtlasTraceJet71 -/
section
theorem jet_trace(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ):
  Nonempty (Trace g w₀ Γ 0 11003 3612 0 (11003*jetMass P)):=by
 refine⟨threeSlots,(fun _=>0),fun i=>Fin.elim0 i,jetIdeal P,hp.comap _,hd,
  jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
 · intro z h' f hf
   rw[MvPolynomial.aeval_eq_eval,jets_eval,←MvPolynomial.aeval_eq_eval]
   exact hz z h' (fromJet f) hf
 · let D:=boxSpace threeSlots Ω 11003 3612 (fun _=>0)
   have hd':Good D:=box_good ..
   have he:D^8=jetBox:=by
    unfold D jetBox paddedBox
    rw[show 3612=2*1806 from rfl,box_power_eq threeSlots (by decide:2*1806≤11003)]
    congr 1
    funext i
    exact Fin.elim0 i
   rw[jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
   exact le_of_eq (by simp only[D];norm_num;ring)
 intro n F hF
 obtain⟨f,hf,rfl⟩:=pull_jet (d:=11003) (w:=3612) (n:=n) hF
 exact⟨f,hf,fun z=>jets_eval ..⟩
theorem jet_count(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5566)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ)(hc:jetMass P≤2600000):
  (Γ.card:ℚ)≤2904935039*jetMass P:=by
 have hx:=jetMass_nn P
 rcases Γ.eq_empty_or_nonempty with rfl | h₀
 · simp only[card_empty,Nat.cast_zero]
   exact mul_nonneg (by norm_num) hx
 obtain⟨tr⟩:=jet_trace pk hs hp hd hz
 have hm:11003*jetMass P+1<grantSize 11003 1805 0:=by
  norm_num[grantSize];linarith only[hc]
 have hu:=Trace.payment (m:=1805) tr pk hh hs (by decide) (by decide)
  (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
 linarith only[hu,hx]
/-- On the forward side the larger edge bound requires more interpolation slots.
Here the fourth power of the test box is the full jet box. -/
theorem jet_trace_four(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ):
  Nonempty (Trace g w₀ Γ 0 22006 7224 0 (22006*jetMass P)):=by
 refine⟨threeSlots,(fun _=>0),fun i=>Fin.elim0 i,jetIdeal P,hp.comap _,hd,
  jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
 · intro z h' f hf
   rw[MvPolynomial.aeval_eq_eval,jets_eval,←MvPolynomial.aeval_eq_eval]
   exact hz z h' (fromJet f) hf
 · let D:=boxSpace threeSlots Ω 22006 7224 (fun _=>0)
   have hd':Good D:=box_good ..
   have he:D^4=jetBox:=by
    unfold D jetBox paddedBox
    rw[show 7224=2*3612 from rfl,box_power_eq threeSlots (by decide:2*3612≤22006)]
    congr 1
    funext i
    exact Fin.elim0 i
   rw[jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
   exact le_of_eq (by simp only[D];norm_num;ring)
 intro n F hF
 obtain⟨f,hf,rfl⟩:=pull_jet (d:=22006) (w:=7224) (n:=n) hF
 exact⟨f,hf,fun z=>jets_eval ..⟩
theorem jet_count_four(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5566)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ)(hc:jetMass P≤3160590):
  (Γ.card:ℚ)≤5809870078*jetMass P:=by
 have hx:=jetMass_nn P
 rcases Γ.eq_empty_or_nonempty with rfl | h₀
 · simp only[card_empty,Nat.cast_zero]
   exact mul_nonneg (by norm_num) hx
 obtain⟨tr⟩:=jet_trace_four pk hs hp hd hz
 have hm:22006*jetMass P+1<grantSize 22006 3611 0:=by
  norm_num[grantSize];linarith only[hc]
 have hu:=Trace.payment (m:=3611) tr pk hh hs (by decide) (by decide)
  (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
 linarith only[hu,hx]
end
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{h:ℕ}{J:Ideal R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
structure Interval(z τ μ E:ℚ):Prop where
 live:0≤τ
 order:τ<z
 limit:∃m,z< m∧m<μ ∧
  house*E^2*(1673/10000)≤40000000*(m-z+1673/10000*(z-τ))*(z-τ)
theorem Quick.small(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)
  (sd:Interval z τ (value M) E):area5 P 3≤40000000:=by
 obtain⟨hs,hg,m,hz,hu,hc⟩:=sd
 have hh:=speed (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
  (by simpa using hf) (by simp)
 simp only[sum_singleton,sum_empty,mul_zero,add_zero,fiveCost] at hh
 have hp:=house_pos
 have he:=ss.scale.large
 have ht:=sub_pos.mpr hg
 have hm:=sub_pos.mpr hz
 have hv:0<(m-z+1673/10000*(z-τ))*(z-τ):=by positivity
 apply le_of_mul_le_mul_left _ hv
 have h₀:house*E^(5-3-divLevel P)≤house*E^2:=by
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  unfold divLevel
  split
  · simp only[show 5-3-1=1 from rfl,pow_one]
    have hh:=ss.scale.ratio
    have h₁:1≤E:=by
     have hw:C≤G:=by
      have h₀:=ss.weights.high 3
      rw[ss.weights.first] at h₀
      exact h₀
     have h₀:(C:ℚ)≤G:=by exact_mod_cast hw
     rw[hh] at h₀
     have hpos:(0:ℚ)<C:=by exact_mod_cast ss.scale.pos
     nlinarith only[hpos,h₀]
    nlinarith
  exact le_rfl
 have hpos:0<house*E^(5-3-divLevel P):=by positivity
 rw[show area5 P 3/(house*E^(5-3-divLevel P))*(z-τ) =
  area5 P 3*(z-τ)/(house*E^(5-3-divLevel P)) by ring,←mul_div_assoc] at hh
 have h₁:=(div_le_iff₀ hpos).mp hh
 linarith only[h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num:(0:ℚ)≤1673/10000)]
theorem Quick.axis_light(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hd:dim (jetIdeal P)=3):TwoLight P:=by
 by_contra hn
 have h:=jet_cost hf.prime hn (hf.dimP.trans hd.symm)
 rw[jetMass_top hf.prime hd,hf.dimP] at h
 have he:=h.trans (hf.small ss sd)
 norm_num[p7000,Dual.V] at he
theorem Quick.linked_light(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hd:dim (jetIdeal P)=2):OneLight P:=by
 by_contra hn
 have h:=double_seed_price hf.prime hf.dimP hd hn
 have he:=(mul_le_mul_of_nonneg_left (jetMass_floor hf.prime)
  (mul_nonneg (mul_nonneg (by norm_num) (show 0≤Settlement.B by norm_num[Settlement.B])) (Nat.cast_nonneg _))).trans
  (h.trans (hf.small ss sd))
 norm_num[hd,p7000,Settlement.B] at he
theorem Quick.is_parent(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hs:seedIdeal P= ⊥)(hv:Nonconstant P 0)(hd:dim (jetIdeal P)≠1):
  ∃axis,Parent P axis:=by
 have hh:=jet_dimension hf.prime
 have he:=hf.dimP
 have:dim (jetIdeal P)=2∨dim (jetIdeal P)=3:=by omega
 rcases this with h | h
 · exact⟨false,hf.prime,he,hs,hv,h,hf.linked_light ss sd h⟩
 exact⟨true,hf.prime,he,hs,hv,h,hf.axis_light ss sd h⟩
theorem Quick.nograph(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hs:Nonconstant P 3)(hm:P≤ stamp g w₀ z₀):pEquation∉P:=by
 intro he
 have h₀:area5 P 3≤42468807:=by
  exact(hf.small ss sd).trans (by norm_num)
 have h:=graph_minimum (d:=2) hf.prime hf.dimP hs he hm
 have hh:=(mul_le_mul_of_nonneg_left h (show 0≤Settlement.B by norm_num[Settlement.B])).trans
  ((edge_t hf.dimP).trans h₀)
 norm_num[p7000,Settlement.B] at hh
theorem Quick.dependent_count(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hi:seedIdeal P≠ ⊥)(hs:Nonconstant P 3)(hz:On g w₀ P Γ):
  (Γ.card:ℚ)≤371882391*area5 P 3:=by
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · simpa using mul_nonneg (show(0:ℚ)≤371882391 by norm_num)
    ((show(0:ℚ)≤(14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
 have he:=hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hz z hz' _ h)
 have hh:=surface_charge hf.prime hf.dimP hi he hz
 have hl:=(edge_three hf.prime hf.dimP hs).1
 have ht:=edge_t (d:=2) hf.dimP
 norm_num[p7000,Settlement.A,Settlement.B] at hh hl ht
 linarith only[hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem mass_two_extra(hp:P.IsPrime)(hd:dim P=3)(ht:dim (jetIdeal P)=1):
  jetMass P≤degreeG P:=by
 have hm:=jet_steps hp 3
 rw[first_base] at hm
 have hb:dim (base (n:=4) P)=2:=by have:=base_step (n:=4) hp;omega
 have he:base (n:=3) (base (n:=4) P)=jetIdeal P:=by rw[←first_base,extra_base]
 have hp':(base (n:=4) P).IsPrime:=hp.comap _
 have h₁:=cylinder_bound (n:=3) hp' (by rw[he,hb,ht])
  (l:=[jetBox]) (by simpa[ProperList] using jet_box_good) (by rw[he,ht];rfl)
 rw[he,List.map_cons,List.map_nil] at h₁
 have hl:ProperList [ray Ω 3,carry (incl Ω 3) jetBox]:=by
  apply ProperList.cons
  · simpa[ProperList] using carry_good (incl Ω 3) jet_box_good
  exact varied_good _
 have h₂:=cylinder_bound (n:=4) hp (by rw[hd,hb]) hl (by rw[hb];rfl)
 have hs:=carry_ray 3
 rw[projectVar_s,segment,←S_varied] at hs
 have hy:=carry_jet 3
 rw[projectVar_s] at hy
 rw[List.map_cons,List.map_cons,List.map_nil,hs,hy,show ray Ω 4=T from T_varied.symm] at h₂
 have hv : mixed P [T,S,«Y»] = mixed P [«Y»,S,T] :=
  mixed_perm ((repeat_pair S_good jet_good).cons T_good) hd.le
   (((List.Perm.swap «Y» S []).cons T).trans ((List.Perm.swap «Y» T [S]).trans
    ((List.Perm.swap S T []).cons «Y»)))
 rw[jetMass,ht,deg,ht,List.replicate_one,pow_one,degreeG,←hv]
 exact div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)
theorem Quick.jet_min(hf:Quick N C z τ P)(ht:dim (jetIdeal P)=1)(hs:Nonconstant P 3):
  600*jetMass P≤area5 P 3:=by
 have h:=mass_two_extra hf.prime hf.dimP ht
 obtain⟨h₁,h₂⟩:=edge_three hf.prime hf.dimP hs
 norm_num[Settlement.A,Settlement.B] at h₁ h₂
 linarith only[h₁,h₂,h,jetMass_nn P]
theorem two_one(hv:TwoLight P):OneLight P:=by
 by_contra hn
 obtain⟨F,hF,H,_,hh⟩:=hv
 obtain⟨h₀,h₁⟩:=one_free hn hF
 exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))
theorem fixed_at_zero(hz:On g w₀ P Γ)(hu:¬ Nonconstant P 0)
  (p:Ruling.Tuned.Agreement g w₀ Δ h)(hΓ:Γ⊆Δ):
  (Γ.card:ℚ)≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=p
 obtain⟨c,hc⟩:=not_forall_not.mp hu
 have he (z) (hx:z∈Γ):point g w₀ z 0=c:=by
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hz z hx _ hc
 suffices Γ.card≤1 by exact_mod_cast this
 apply Finset.card_le_one.mpr
 intro x hx y hy
 exact hp.inj (hΓ hx) (hΓ hy) (Ruling.Tuned.embed_injective ((he x hx).trans (he y hy).symm))
theorem Quick.others(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(ht:Span72 h)(hs:Γ⊆Δ)(hz:On g w₀ P Γ)
  (hb:¬ ∃axis,Parent P axis):(Γ.card:ℚ)≤extra3 P:=by
 have h₀:=area5_floor hf.prime hf.dimP
 have h₁:0≤area5 P 3:=by linarith only[h₀]
 have h₂:6700000*area5 P 3≤extra3 P:=by
  unfold extra3
  split<;>linarith only[h₁]
 have h₃:1≤extra3 P:=by linarith only[h₀,h₂]
 by_cases hv:Nonconstant P 0
 case neg=>exact(fixed_at_zero hz hv pk hs).trans h₃
 by_cases ha:Nonconstant P 3
 case neg=>exact(single_s hz ha).trans h₃
 by_cases hj:dim (jetIdeal P)=1
 · have h₄:=hf.jet_min hj ha
   have h₅:=hf.small ss sd
   have h₆:=jet_count pk ht.high hs hf.prime hj hz (by linarith only[h₄,h₅])
   linarith only[h₄,h₆,h₁,h₂]
 have hn:seedIdeal P≠ ⊥ := fun he=>hb (hf.is_parent ss sd he hv hj)
 have h₄:=hf.dependent_count ss sd hn ha hz
 have ho:OneLight P:=by
  have hl:=jet_dimension hf.prime
  have hd:=hf.dimP
  have he:dim (jetIdeal P)=2∨dim (jetIdeal P)=3:=by omega
  exact he.elim (hf.linked_light ss sd) (fun h=>two_one (hf.axis_light ss sd h))
 rw[extra3,if_pos ho]
 linarith only[h₁,h₄]
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem Late.threeJets(hl:Late N C z P 1 τ)(q:Weigh N G C):
  Nonempty (Probe N whole P 5 (normal5 1 G C 1)):=by
 let:=hl.prime.comap whole
 obtain⟨v,hv,hsize,_⟩:=Solves.complete p7000
  (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _=>q.high i)
  (by rw[ker_geomPoint];change dim P≤_;simp[hl.dimP])
 rw[ker_geomPoint] at hsize
 have hh:v.card=1:=hsize.trans hl.dimP
 obtain⟨i,he⟩:=card_eq_one.mp hh
 refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _=>q.high i) hsize.ge
  (r:=0) rfl (Fintype.card_fin _) ?_
 rw[hsize,Nat.sub_self,pow_zero,mul_one,he]
 exact scale_one q i
variable{j₁ i₁:Bin}{cost e h:ℕ}{D:Settlement.Frame}
theorem uniform(ss:WindowSurvey N G C D.slope rows)(s:D.safe cost)(hm:D.mass<value M)
  (hd:d≤2)(hb:d+b₁≤5)
  (hl:∀i∈A₀,Late N C D.gate i d median)
  (hp:∀i∈A₀,Nonempty (Probe N whole i 5 (normal5 b₁ G C d))):
  (∑i∈A₀,area5 i d)≤house*D.slope^(5-d-b₁)*D.blend (markAt d)/width5 D.cut d median:=by
 have hg:D.cut<D.gate:=(Settlement.Frame.ordered s).2.1
 have hc:median<D.cut:=by
  rw[show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]]
  exact s.2.2.1.trans s.2.2.2.1
 have hz:=hc.trans hg
 have ht:=s.2.2.2.2.1
 have hv:=mark_le hz hd
 have hn:0≤ markAt d:=by
  have h₀:=lastAt_pos.le
  have h₁:=h₀.trans last_lt.le
  interval_cases d<;>first | exact le_rfl | exact h₀ | exact h₁
 have hh:=Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=markAt d)
  (z:=fun _=>markAt d) (q:=fun i=>fiveCost b₁ D.slope i d)
  (k:=fun _=>d) (y₀:=fun _=>stair D.gate median)
  (ℓ:=fun i=>fiveCost b₁ D.slope i d*width5 D.gate d median) (fun _=>0) ss.five
  (fun i hi j hj h=>prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
   (by rw[(hl i hi).dimP,(hl j hj).dimP]))
  (fun a _ i hi=>(hl i hi).site ss.scale hb (hp i hi) a)
  (fun _ ha _ _=>reach hz hd le_rfl ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ _ _ j _ _ hj=>under hz hz.le j hj)
  (fun _ _=>Or.inl rfl) hn hv
  (fun i _=>mul_nonneg (fiveCost_nn s.1) (width5_pos hz le_rfl d).le)
  (fun _ _=>le_rfl) ht hm
  (fun a ha i _=>by rw[mul_zero,add_zero];exact(stair_eq hz hd hz.le ha _).le)
 simp only[sum_const_zero,mul_zero,add_zero,fiveCost,←sum_mul,←sum_div] at hh
 have hx:0<D.mass-D.gate+1673/10000*(D.gate-markAt d):=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
 have hu:=(le_div_iff₀ hx).mpr (by rw[mul_comm];exact hh:
   ((∑i∈A₀,area5 i d)/(house*D.slope^(5-d-b₁))*width5 D.gate d median) *
    (D.mass-D.gate+1673/10000*(D.gate-markAt d))≤1673/10000)
 have hw:width5 D.cut d median≤width5 D.gate d median:=by
  have hp:=lastAt_pos
  have hq:=hp.trans last_lt
  have hr:=hq.trans begin_lt
  have h₁:=sub_pos.mpr last_lt
  have h₂:=sub_pos.mpr (last_lt.trans begin_lt)
  have h₃:=sub_pos.mpr begin_lt
  interval_cases d<;>simp only[width5] <;>
   apply mul_le_mul_of_nonneg_left<;>first | positivity | linarith only[hg]
 apply(le_div_iff₀ (width5_pos hc le_rfl _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _=>area5_nn i d)))
 rw[div_mul_eq_mul_div] at hu
 rw[mul_comm (house*_)]
 exact(div_le_iff₀ (mul_pos house_pos (pow_pos s.1 _))).mp hu
theorem line_limit(ss:WindowSurvey N G C D.slope rows)(s:D.safe cost)(hm:D.mass<value M)
  (hl:∀i∈A₀,Late N C D.gate i 1 median):
  (∑i∈A₀,area5 i 1)≤D.lines:=by
 have hh:=uniform ss s hm (by decide:1≤2) (by decide:1+1≤5) hl
  (fun i hi=>(hl i hi).threeJets ss.weights)
 simp only[width5,markAt,show lastAt=Settlement.last by norm_num[lastAt,Settlement.last],
  show beginAt=Settlement.start by norm_num[beginAt,Settlement.start,value,rat],
  show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]] at hh
 exact hh
theorem surface_limit(ss:WindowSurvey N G C D.slope rows)(s:D.safe cost)(hm:D.mass<value M)
  (hl:∀i∈A₀,Late N C D.gate i 2 median):
  (∑i∈A₀,area5 i 2)≤D.surfaces:=by
 have hh:=uniform ss s hm (by decide:2≤2) (by decide:2+0≤5) hl
  (fun i hi=>(hl i hi).raw ss.weights (by decide))
 simp only[width5,markAt,
  show beginAt=Settlement.start by norm_num[beginAt,Settlement.start,value,rat],
  show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]] at hh
 exact hh
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{j₁ i₁:Bin}{cost e h:ℕ}{D:Settlement.Frame}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem jet_low_dim(hp:P.IsPrime)(hv:Nonconstant P 0)(hm:P≤ stamp g w₀ z₀):
  1≤dim (jetIdeal P):=by
 have ht:(jetIdeal P).IsPrime:=hp.comap _
 have hs:(jetIdeal (stamp g w₀ z₀)).IsPrime:=(stamp_prime ..).comap _
 by_contra! hd
 have he:=prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by omega)
 let f:JetRing:=MvPolynomial.X 0-MvPolynomial.C (point g w₀ z₀ 0)
 have hw (D₀:Ideal R):f∈jetIdeal D₀↔shiftCoord 0 (point g w₀ z₀)∈D₀:=by
  rw[jetIdeal,Ideal.mem_comap]
  unfold f
  rw[map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
  rfl
 exact hv _ ((hw P).mp (he.symm ▸ (hw _).mpr (shiftCoord_in _ _)))
theorem Late.line_others(hl:Late N C D.gate P 1 median)(ss:WindowSurvey N G C D.slope rows)
  (s:D.safe cost)(hm:D.mass<value M)(pk:Ruling.Tuned.Agreement g w₀ Δ h)(ht:Span72 h)(hs:Γ⊆Δ)
  (hz:On g w₀ P Γ)(hb:¬ Line P):(Γ.card:ℚ)≤61/10*area5 P 1:=by
 have h₀:=area5_floor hl.prime hl.dimP
 have h₁:1≤61/10*area5 P 1:=by linarith only[h₀]
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · exact le_trans (by simp) h₁
 by_cases hv:Nonconstant P 0
 case neg=>exact(fixed_at_zero hz hv pk hs).trans h₁
 by_cases h₃:Nonconstant P 3
 case neg=>exact(single_s hz h₃).trans h₁
 by_cases h₄:Nonconstant P 4
 case neg=>exact(single_t hz h₄).trans h₁
 have hn:¬TwoLight P:=fun h=>hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
 have hv':=jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hz z hz' _ h)
 have hd:=le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
 have hu:=jet_cost hl.prime hn (hl.dimP.trans hd.symm)
 rw[hl.dimP] at hu
 have h₂:area5 P 1≤8700000000000:=by
  have hh:=line_limit (A₀:={P}) ss s hm (by simpa using hl)
  simp only[sum_singleton] at hh
  obtain⟨_,_,_,_,_,_,_,_,_,hs,_⟩:=s
  norm_num[Settlement.scale] at hs
  linarith only[hh,hs]
 norm_num[p7000] at hu
 have hc:=jet_count pk ht.high hs hl.prime hd hz (by linarith only[hu,h₂])
 linarith only[h₀,hu,hc]
theorem Assignment.lines(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)
  (ss:WindowSurvey N G C (e/1000) rows)(s:(Settlement.mkFrame M e i₁ j₁).safe cost)
  (pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h):
  ((failsLine Γ cut).card:ℚ)≤33/1000*Settlement.scale:=by
 let D:=Settlement.mkFrame M e i₁ j₁
 have hgate:median<D.gate:=by
  rw[show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]]
  exact s.2.2.1.trans (Settlement.Frame.ordered s).2.2.1
 have hm:=Settlement.Frame.mass_upper s
 let B₀:=failsLine Γ cut
 let R₀:=B₀.image cut
 have hh (P) (hP:P∈R₀):Late N C D.gate P 1 median∧ ¬Line P:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hd,hb⟩:=mem_filter.mp hz
  have h:=(sel.has z hz).late hgate (by omega)
  rw[hd] at h
  exact⟨h,hb⟩
 have hl:=line_limit (A₀:=R₀) ss s hm (fun i hi=>(hh i hi).1)
 rw[←fiber_sum (I₀:=R₀) B₀ cut (fun i hi=>mem_image_of_mem _ hi)]
 have hs:B₀⊆Γ:=Finset.filter_subset ..
 calc
  _≤ ∑i∈R₀,61/10*area5 i 1:=sum_le_sum fun i hi=>
   (hh i hi).1.line_others ss s hm pk ht (fun _ hz=>hs (fiber_mem.mp hz).1)
    (sel.fiber_on hs) (hh i hi).2
  _≤_:=by
   rw[←mul_sum]
   obtain⟨_,_,_,_,_,_,_,_,_,hs,_⟩:=s
   exact(mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end Iris71.Certificate.Corridor.Section
end
end
section
/- AtlasTraceFour71 -/
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable{d₀ w₁ a₁ m:ℕ}{Q₁ Q₂:Raw}{q:ℚ}{I₁:Finset K}
open Atlas71.Last
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
variable{m₀:Fin 4 →₀ ℕ}
theorem cast_mem(f:Ring4)(d w a:ℕ):
  incl Ω 4 f∈boxSpace slots Ω d w (seedCap a)↔
  f∈boxSpace fourSlots Ω d w (fun _=>a):=by
 rw[incl,boxSpace,boxSpace,MvPolynomial.mem_restrictSupport_iff,MvPolynomial.mem_restrictSupport_iff,
  MvPolynomial.support_rename_of_injective (Fin.castSucc_injective _)]
 have hh (m:Fin 4 →₀ ℕ):Finsupp.mapDomain Fin.castSucc m∈box slots d w (seedCap a)↔
   m∈box fourSlots d w (fun _=>a):=by
  let r:=Finsupp.mapDomain Fin.castSucc m
  have h₀:r 0=m 0:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 0
  have h₁:r 1=m 1:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 1
  have h₂:r 2=m 2:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 2
  have h₃:r 3=m 3:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 3
  have h₄:r 4=0:=Finsupp.mapDomain_of_notMem_range _ _ (by
   rintro ⟨i,h⟩;fin_cases i<;>contradiction)
  change (r 0+r 1+r 2≤d∧r 1+2*r 2≤w∧_)↔
   (m 0+m 1+m 2≤d∧m 1+2*m 2≤w∧_)
  rw[h₀,h₁,h₂]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro hs i
    fin_cases i
    exact h₃.ge.trans (hs 0)
  intro hs i
  fin_cases i
  · exact h₃.le.trans (hs 0)
  exact h₄.le
 constructor
 · exact fun h m hm=>(hh m).mp (h (mem_image.mpr ⟨m,hm,rfl⟩))
 intro h m hm
 obtain⟨t,ht,rfl⟩:=mem_image.mp hm
 exact(hh t).mpr (h ht)
theorem lift_cast(hf:F∈tile slots d w₁ (seedCap a₁) n):
  ∃f,f∈tile fourSlots d w₁ (fun _=>a₁) n∧incl Ω 4 f=F:=by
 have he:(fun i=>n*seedCap a₁ i)=seedCap (n*a₁):=by
  funext i;fin_cases i<;>simp[seedCap]
 rw[tile,he] at hf
 have hx:=((box_mem slots).mp hf).2.2 1
 rw[seed_wt] at hx
 have h₀:degreeOf 4 F=0:=Nat.eq_zero_of_le_zero hx
 have hh:∃f:Ring4,incl Ω 4 f=F:=by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
  intro i hi
  fin_cases i
  · exact⟨0,rfl⟩
  · exact⟨1,rfl⟩
  · exact⟨2,rfl⟩
  · exact⟨3,rfl⟩
  exact(mem_vars_iff_degreeOf_ne_zero.mp hi h₀).elim
 obtain⟨f,rfl⟩:=hh
 exact⟨f,(cast_mem f _ _ _).mp hf,rfl⟩
end
/- AtlasTraceCounts71 -/
section
theorem trace_area(hp:P.IsPrime)(hd:dim P=2)(ht:dim (jetIdeal P)=1)
  (hi:dim (removeOne i₀ P)=2)(hs:i₀=3∨i₀=4):
  jetMass P≤edgeCost (segment i₀) P 1:=by
 have hu:Good (segment i₀):=varied_good _
 have hh:=seed_deg hp (by rw[hd,ht]) (hd.trans hi.symm) hs (n:=1) (.inl rfl)
 rw[ht,List.replicate_one,Nat.cast_one,one_mul] at hh
 have hv:Good stageBox:=padded_good ..
 have hx:=mixed_mono (I:=P) (l:=[segment i₀]) (by simpa[ProperList] using hu)
  hd.le jet_good hv jet_wide
 rw[mixed_perm (repeat_pair jet_good hu) hd.le (List.Perm.swap ..),
   mixed_perm (repeat_pair hv hu) hd.le (List.Perm.swap ..)] at hx
 rw[jetMass,ht,edgeCost,List.replicate_one]
 exact div_le_div_of_nonneg_right (hh.trans hx) (by positivity)
theorem trace_reverse(hp:P.IsPrime)(hd:dim P=2)(ht:dim (jetIdeal P)=1)
  (hi:dim (removeOne 3 P)≠2):
  dim (base (n:=4) P)=1∧14448/88024≤edgeCost T P 1:=by
 have hm:=jet_steps hp 3
 obtain h|h:=select_seed hp (by omega)
 · omega
 have he:=trace_area hp hd ht (i₀:=4) (by omega) (.inr rfl)
 rw[segment,←T_varied] at he
 have hx:=jetMass_floor hp
 rw[ht,pow_one] at hx
 rw[←first_base]
 exact⟨by omega,hx.trans he⟩
theorem larger_room{d m a₁ n r:ℕ}(hd:2*m+2≤d)
  (h₀:n*d≤88024)(h₁:n*(2*m+2)≤28896)(h₂:n*a₁≤3120000+r):
  carry (incl Ω 4) ((boxSpace fourSlots Ω d (2*m+2) (fun _=>a₁))^n)≤ stageBox*S^r:=by
 rw [full_face,mul_right_comm _ (T^276800),mul_assoc «Y»,←pow_add,←seedBox]
 rw[show 2*m+2=2*(m+1) by omega,box_power_eq fourSlots (by omega:2*(m+1)≤d)]
 rintro _ ⟨f,hf,rfl⟩
 have hh:=(cast_mem f _ _ _).mpr (show f∈boxSpace fourSlots Ω (n*d) (n*(2*(m+1)))
  (fun _=>n*a₁) from hf)
 apply box_incl slots _ _ _ hh
 · exact h₀
 · rw[show 2*(m+1)=2*m+2 by omega];exact h₁
 intro i
 fin_cases i
 · exact h₂
 exact Nat.zero_le _
theorem broad_bound(hp:P.IsPrime)(hd:dim P=2)(hb:dim (base (n:=4) P)=1)
  {U:Submodule Ω Ring4}(hu':Good U){u r:ℕ}(hr:carry (incl Ω 4) (U^u)≤ stageBox*S^r)
  (hn:0<u){q:ℚ}(hy:88024*edgeCost T P 1 +
   (r:ℚ)*(88024/276800)*edgeCost S P 1≤(u:ℚ)*q):
  mixed (base P) [U]≤q:=by
 have hl:ProperList [U^u]:=by
  simpa[ProperList] using hu'.pow u
 have hh:=cylinder_bound (n:=4) hp (by rw[hb,hd]) hl (by simp[hb])
 rw[List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp[ProperList]) hb.le hu',
  show ray Ω 4=T from T_varied.symm] at hh
 have hv:=carry_good (incl Ω 4) (hu'.pow u)
 have hu:Good stageBox:=padded_good ..
 have step (r:ℕ) (h:carry (incl Ω 4) (U^u)≤ stageBox*S^r):
   mixed P [T,carry (incl Ω 4) (U^u)]≤ mixed P [T,stageBox]+r*mixed P [S,T]:=by
  have h₁:=mixed_mono (I:=P) (l:=[T]) (by simpa[ProperList] using T_good)
   hd.le hv (hu.mul (S_good.pow r)) h
  rw[mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
    mixed_plus (J:=P) (L:=[T]) (by simpa[ProperList] using T_good) hd.le hu S_good r,
    mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
  exact h₁
 have h₁:=step r hr
 have h₂:=mixed_nonneg (I:=P) (repeat_pair (jet_good.mul (S_good.pow 3120000)) S_good) hd.le
 have h₃:276800*mixed P [S,T]≤ mixed P [S,stageBox]:=by
  rw[mixed_perm (repeat_pair S_good T_good) hd.le (List.Perm.swap ..),
   mixed_perm (repeat_pair S_good hu) hd.le (List.Perm.swap ..),full_face,
   mixed_plus (J:=P) (L:=[S]) (by simpa[ProperList] using S_good) hd.le
    (jet_good.mul (S_good.pow 3120000)) T_good 276800]
  push_cast
  linarith only[h₂]
 simp only[edgeCost,List.replicate_one] at hy
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<u by exact_mod_cast hn)
 linarith only[hh,h₁,hy,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) r)]
theorem broad_local(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5566)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim P=2)(hb:dim (base (n:=4) P)=1) (hz:On g w₀ P Γ)
  (u m d a₁ r:ℕ)(q:ℚ)(hd':2*m+2≤d)(hc:d<p7000)
  (h₀:u*d≤88024)(h₁:u*(2*m+2)≤28896)(h₂:u*a₁≤3120000+r)
  (ha:0<a₁)(hn:0<u)(hi:a₁<Γ.card)
  (hy:88024*edgeCost T P 1+(r:ℚ)*(88024/276800)*edgeCost S P 1≤(u:ℚ)*q)
  (hx:0≤q)(hm:q+1<grantSize d m a₁):
  (Γ.card:ℚ)≤264013*q:=by
 have bound:=broad_bound hp hd hb (box_good ..) (larger_room hd' h₀ h₁ h₂) hn hy
 suffices Nonempty (Trace g w₀ Γ 1 d (2*m+2) a₁ q) by
  exact Trace.payment this.some pk hh hs hd' hc hx hm hi
 refine⟨fourSlots,(fun _=>a₁),fun i=>ha,base (n:=4) P,hp.comap _,hb,
  fun z=>point g w₀ z ∘ Fin.castSucc,?_,?_,bound,?_⟩
 · intro z _ y _ he
   exact seed_injective g w₀ (congrFun he 3)
 · intro z h f hf
   rw[MvPolynomial.aeval_eq_eval,←MvPolynomial.eval_rename,←MvPolynomial.aeval_eq_eval]
   exact hz z h _ hf
 intro n F hF
 obtain⟨f,hf,rfl⟩:=lift_cast hF
 exact⟨f,hf,fun z=>(MvPolynomial.eval_rename ..).symm⟩
set_option maxHeartbeats 10000000 in
theorem broad_fee(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5566)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim P=2)(ht:dim (jetIdeal P)=1)(hi:dim (removeOne 3 P)≠2)
  (hz:On g w₀ P Γ)(hc:edgeCost T P 1≤35650000):
  (Γ.card:ℚ)≤14860000000*edgeCost S P 1+29300000*edgeCost T P 1:=by
 have h₂:=edge_nn (d:=1) S_good hd
 obtain⟨hb,h₀⟩:=trace_reverse hp hd ht hi
 by_cases hΓ:200000<Γ.card
 case neg=>
  have h₃:(Γ.card:ℚ)≤200000:=by exact_mod_cast (not_lt.mp hΓ)
  linarith only[h₃,h₀,h₂]
 have step (u m d a₁ r:ℕ) (q:ℚ):=broad_local pk hh hs hp hd hb hz u m d a₁ r q
 by_cases hR:4359823*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 247 57 356 12631 0 (356372470/1000000*edgeCost T P 1+0/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤4359823*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1976106*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 481 29 183 68870 30006470 (183002080/1000000*edgeCost T P 1+19838317896/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1976106*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1416899*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 602 23 146 103967 59468134 (146219270/1000000*edgeCost T P 1+31413970696/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1416899*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1188348*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 656 21 134 120349 75828944 (134182927/1000000*edgeCost T P 1+36759211143/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1188348*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1051668*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 687 20 128 130259 86367933 (128128094/1000000*edgeCost T P 1+39978896552/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1051668*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:951652*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 687 20 128 124870 82665690 (128128094/1000000*edgeCost T P 1+38265163401/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤951652*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:840001*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 721 19 122 139743 97634703 (122085992/1000000*edgeCost T P 1+43062967984/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤840001*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:655571*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 758 18 116 156420 115446360 (116126650/1000000*edgeCost T P 1+48433522164/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤655571*edgeCost T P 1:=(lt_of_not_ge hR).le
 have hv:=step 794 17 110 170388 132168072 (110861461/1000000*edgeCost T P 1+52934774400/1000000*edgeCost S P 1)
   Dp Dp Dp Dp Dp Dp Dp (by omega)
   (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
   (by norm_num[grantSize];linarith only[hc,h₀,hL])
 linarith only[hv,h₀,h₂]
theorem trace_forward(hp:P.IsPrime)(hd:dim P=2)(ht:dim (jetIdeal P)=1)
  (hi:dim (removeOne 3 P)=2):jetMass P≤edgeCost S P 1:=by
 have he:=trace_area hp hd ht hi (.inl rfl)
 rwa[segment,←S_varied] at he
end
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{h:ℕ}{D:Settlement.Frame}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem still_static(hp:P.IsPrime)(hd:dim (jetIdeal P)=2)
  (hz:On g w₀ P Γ)(hs:Γ⊆Δ)(hx:jetMass P<11)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(hn:264940000000000000=Δ.card)(ht:Span72 h):
  (Γ.card:ℚ)≤Ruling.Tuned.trimRate 84443*jetMass P^3:=by
 obtain⟨f,hf,he⟩:=prime_view hp jet_inj
  (show dim (jetIdeal P)+1=Fintype.card (Fin 3) by rw[hd,Fintype.card_fin])
 change Prime (fromJet f) at hf
 change jetIdeal P=Ideal.span {f} at he
 have hv:fromJet f∈P:=by
  change f∈jetIdeal P
  rw[he];exact Ideal.mem_span_singleton_self _
 have hnz:f≠0:=fun h=>hf.ne_zero (by rw[h,map_zero])
 have hh:jetMass P=staticFee slots (fromJet f):=by
  rw[jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
 rw[hh] at hx ⊢
 exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h=>hz z h _ hv)
theorem defective(hp:P.IsPrime)(hd:dim P=2)(hm:¬ TwoLight P)
  (hj:dim (jetIdeal P)=2)
  (hz:On g w₀ P Γ)(hs:Γ⊆Δ)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(hn:264940000000000000=Δ.card)(ht:Span72 h)
  (h₁:area5 P 2≤D.surfaces)(h₂:D.surfaces<11*Settlement.p):
  (Γ.card:ℚ)≤D.rate*area5 P 2:=by
 have hm':=jet_cost hp hm (hd.trans hj.symm)
 rw[hd] at hm'
 have hx:=jetMass_nn P
 have hp₀:0<Settlement.p:=by norm_num[Settlement.p]
 have he:jetMass P≤D.surfaces/Settlement.p:=by
  apply(le_div_iff₀ hp₀).mpr
  rw[mul_comm]
  exact hm'.trans h₁
 have hy:jetMass P<11:=he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
 have hv:=still_static hp hj hz hs hy pk hn ht
 have hb:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
 rw[←pow_succ] at hb
 have hr:16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p≤D.rate:=
  le_max_right _ _
 have hc:Ruling.Tuned.trimRate 84443≤16/10000*Settlement.scale:=by
  norm_num[Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
 calc
  _≤_:=hv
  _≤_:=mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
  _≤_:=mul_le_mul_of_nonneg_left hb (by norm_num[Settlement.scale]:(0:ℚ)≤16/10000*Settlement.scale)
  _=(16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P):=by field_simp
  _≤_:=mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
   ((show(0:ℚ)≤14175 by norm_num).trans (le_max_left _ _))
def includeSide(P:Ideal R):Prop:=Nonconstant P 3∧Nonconstant P 4∧OneLight P
def bothFees(J:Ideal R):=14860000000*edgeCost S J 1+29300000*edgeCost T J 1
def budgetSide(D:Settlement.Frame)(J:Ideal R):=
 D.rate*area5 J 2+if includeSide J then bothFees J else 0
theorem surplus(hp:P.IsPrime)(hd:dim P=2)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(ht:Span72 h)(hn:264940000000000000=Δ.card)
  (hs:Γ⊆Δ)(hz:On g w₀ P Γ)(hb:¬ Surface P)
  (ha:area5 P 2≤D.surfaces)(hc:D.surfaces<11*Settlement.p)
  (h₅:includeSide P→edgeCost S P 1≤3160590)
  (h₆:includeSide P→edgeCost T P 1≤35650000):
  (Γ.card:ℚ)≤budgetSide D P:=by
 have h₀:=area5_floor hp hd
 have h₃':=area5_nn P 2
 have ht':=edge_nn (d:=1) T_good hd
 have hs':=edge_nn (d:=1) S_good hd
 have h₁:D.rate*area5 P 2≤budgetSide D P:=by
  apply le_add_of_nonneg_right
  split
  · unfold bothFees;positivity
  exact le_rfl
 have h₄':14175*area5 P 2≤D.rate*area5 P 2:=mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
 have h₂:1≤budgetSide D P:=by norm_num at h₀;linarith only[h₀,h₁,h₄']
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · exact le_trans (by simp) h₂
 by_cases hv:Nonconstant P 0
 case neg=>exact(fixed_at_zero hz hv pk hs).trans h₂
 by_cases h₃:Nonconstant P 3
 case neg=>exact(single_s hz h₃).trans h₂
 by_cases h₄:Nonconstant P 4
 case neg=>exact(single_t hz h₄).trans h₂
 have hh₀:P≤ stamp g w₀ z:=fun _ h=>hz z hz' _ h
 have he:=jet_low_dim hp hv hh₀
 have hj:=(jet_dimension hp).1.trans hd.le
 by_cases hh:TwoLight P
 · have hi:includeSide P:=⟨h₃,h₄,two_one hh⟩
   have h₇:seedIdeal P≠ ⊥ := fun h=>hb ⟨hp,hd,h,hv,hh⟩
   have hf:pEquation∉P:=by
    intro he
    have hx:=(graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
    norm_num[p7000] at hx
   have hu:=edge_charge (d:=1) hp hd h₇ hf hz
   rw[budgetSide,if_pos hi,bothFees]
   norm_num[p7000] at hu
   linarith only[hu,ht',hs',h₄',h₃']
 by_cases hf:dim (jetIdeal P)=2
 · exact(defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
 have h₈:dim (jetIdeal P)=1:=by omega
 by_cases hL:OneLight P
 case neg=>
  have hy:=seed_price (n:=p7000) hp (by rw[hd,h₈]) (.inr ⟨rfl,hL⟩)
  rw[hd] at hy
  norm_num[p7000,Settlement.B] at hy
  norm_num[Settlement.p] at hc
  have ht':=jet_count pk ht.high hs hp h₈ hz (by linarith only[ha,hc,hy])
  linarith only[hy,ht',h₄',h₁,h₃']
 have hi:includeSide P:=⟨h₃,h₄,hL⟩
 rw[budgetSide,if_pos hi,bothFees]
 by_cases hI:dim (removeOne 3 P)=2
 · have hv':=trace_forward hp hd h₈ hI
   have hu:=jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
   linarith only[hu,h₄',h₃',hv',ht',hs']
 have hu:=broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
 linarith only[hu,h₄',h₃']
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{l₀:Projection}{j₁:Bin}
open MvPolynomial (pderiv)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
namespace Projected
variable(l₀)
variable{s r₁:ℚ}{n:ℕ}
theorem surface_probe(q:Weigh N G C)(hp:P.IsPrime)(hi:independent l₀.e P)
  (hd:dim P=2)(h:OneLight P):Nonempty (Probe N l₀.π (l₀.image P) 4 (C*G^2)):=by
 letI:=(l₀.prime hp hi).comap l₀.π
 obtain⟨f,hf,hg⟩:=h
 obtain⟨i,hi',hw⟩:∃i,pderiv i f∉P∧N.w i=C:=by
  rcases hg with ht|ht
  · exact⟨3,ht,q.first⟩
  · exact⟨4,ht,q.second⟩
 have he:(univ.erase i).card=4:=by simp
 have hc:=l₀.center hp hi
 refine get_probe (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
  (fun j _=>q.high j) (by rw[he,hc,hd];decide) (r:=1) (by rw[hc];exact l₀.dimension hp hi) rfl ?_
 · apply exp_one (f:=f) N.bound
   · rwa[ker_geomPoint,hc]
   · rwa[ker_geomPoint,hc]
 erw [exp_erase N.w (mem_univ i)]
 rw[he,hc,hd,hw,show normalProduct N.w univ=1 by simp[normalProduct],one_mul]
theorem surface_depth{M₁:Ideal (MvPolynomial (Fin 4) (Generic 1))}
  (hp:P.IsPrime)(hi:independent l₀.e P)(hd:dim P=2)
  (ht:Later N C P 1 z s b r₁)(a:ℚ)
  (hm:M₁.IsPrime)(h:M₁<l₀.image P)(hu:dim M₁<4):
  childFloor a z s r₁ (dim M₁)≤height N l₀.π (unitC C) M₁:=by
 have hl:=l₀.lift_strict hp hi h
 have hh:=dim_strict (hm.comap l₀.π) hl hp.ne_top
 rw[hd,l₀.shift hm] at hh
 have h₀:2≤dim M₁:=by omega
 interval_cases he:dim M₁
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[l₀.shift hm,he])
 exact ht.2.1 _ (hm.comap _) hl (by rw[l₀.shift hm,he])
theorem edge_eq(hp:P.IsPrime)(hi:independent l₀.e P)(hd:dim P=2)
  (hw : stageBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
  deg (l₀.image P) l₀.D=88024*edgeCost l₀.u P 1:=by
 have he:=l₀.dimension hp hi
 rw[hd] at he
 have hj:dim (l₀.image P)=1:=Nat.succ.inj he
 have hf:=jet_good.mul (l₀.gv.pow l₀.m)
 have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
 rw[deg,hj,Projection.D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
 rw[mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
  mixed_plus (L:=[l₀.u]) (by simpa[ProperList] using l₀.gu) hd.le hf l₀.gu,
  hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
 unfold Projection.image
 ring
end Projected
def sideCost(l:Projection)(E:ℚ)(P:Ideal R):=edgeCost l.u P 1/(4*l.β*Dual.V*E^2)
def sideRent(l:Projection)(E:ℚ)(P:Ideal R):=(median-beginAt)*sideCost l E P
structure Side(N:Net Ω (Fin 5)) (C:ℕ) (j₁:Bin) (l:Projection) (P:Ideal R):Prop where
 pick:Pick N C (gateTime j₁) P
 size:dim P=2
 light:OneLight P
 free:independent l.e P
 edge:deg (l.image P) l.D=88024*edgeCost l.u P 1
theorem side_left(h:Pick N C (gateTime j₁) P)(hd:dim P=2)(hs:Nonconstant P 3)
  (hh:OneLight P):Side N C j₁ firstProjection P:=by
 have hi:independent firstProjection.e P:=independent_slotsS h.prime hs
 exact⟨h,hd,hh,hi,Projected.edge_eq firstProjection h.prime hi hd (n:=3120000) other_face (first_square h.prime hd hs)⟩
theorem side_right(h:Pick N C (gateTime j₁) P)(hd:dim P=2)(hs:Nonconstant P 4)
  (hh:OneLight P):Side N C j₁ secondProjection P:=by
 have hi:independent secondProjection.e P:=independent_slotsT h.prime hs
 exact⟨h,hd,hh,hi,Projected.edge_eq secondProjection h.prime hi hd (n:=276800) full_face (T_square h.prime hd hs)⟩
namespace Side
variable(q₀:Side N C j₁ l₀ P)
include q₀
theorem cost_nn(he:0<E):0≤ sideCost l₀ E P:=by
 have:=l₀.β_pos
 have:=Dual.V_pos
 exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn(he:0<E):0≤ sideRent l₀ E P:=
 mul_nonneg (sub_nonneg.mpr begin_lt.le) (q₀.cost_nn he)
theorem price_eq(hs:ScaleEq G C E):
  sideCost l₀ E P*(l₀.W:ℚ)/unitC C^(4-1)*(↑(C*G^2:ℕ):ℚ) =
   deg (l₀.image P) l₀.D:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have he:=hs.large
 have hb:=l₀.β_pos
 have hv:=Dual.V_pos
 rw[q₀.edge,l₀.W_expr,sideCost,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio]
 field_simp
theorem site(q:Weigh N G C)(hs:ScaleEq G C E)(a:ℚ):
  Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime beginAt (value 170000) 1)
   (sideCost l₀ E P) 1 (childFloor a beginAt (value j₁.gap) (median-beginAt)):=by
 have ht:=q₀.pick.later (by rw[q₀.size];decide) q₀.size.le (q₀.pick.over 3 (by decide))
 rw[rankKid,q₀.size,show 2-1=1 from rfl] at ht
 have hp:=q₀.pick.prime
 exact⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
  ⟨_,Projected.surface_probe l₀ q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
  (l₀.height_eq hp q₀.free).le.trans ht.1,fun _=>Projected.surface_depth l₀ hp q₀.free q₀.size ht a⟩
end Side
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{ls:List Bin}{limit:ℕ}
variable{i j:Bin}{k f:ℕ}{p₁:Projection}{L:Layers (value M)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem clock_control(s:Selection N G C E L f ls i j)
  (hp:p₁=firstProjection∨p₁=secondProjection)
  (hF:Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
  (I₀:Finset (Ideal R))(u ℓ:Ideal R→ℚ)
  (hn:∀a∈I₀,Pick N C (gateTime j) a∧independent p₁.e a∧rankKid a≤1)
  (hq:∀a∈I₀, ∀t:ℚ,Site N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
   (baseTime beginAt (value 170000) (rankKid a)) (u a) (rankKid a) (childFloor t beginAt (value j.gap) (ℓ a)))
  (hh:∀a∈I₀,0≤ℓ a∧ℓ a≤value (i.stop-215000)):
  (∑a∈I₀,share (value 170000) (rankKid a) (ℓ a) (u a))<rat 200 i.hi:=by
 obtain⟨hg,hc,h₁,h₂⟩:=clock_range s.located.valid'
 have hmon:value (i.stop-215000)≤value (j.stop-215000):=
  Dual.val_le.mpr (Nat.sub_le_sub_right s.located.stop _)
 have hw:p₁.PaidClock N C L beginAt (value j.gap) (value (j.stop-215000)) (value 170000)
   (∑a∈I₀,share (value 170000) (rankKid a) (ℓ a) (u a)):=by
  let pay:p₁.ClockSites N C beginAt (value j.gap) (value (j.stop-215000)) (value 170000):=
   ⟨Ideal R,I₀,id,rankKid,u,ℓ,hF.clock,hg,hc,(h₁.trans h₂),(Dual.val_nn _),
    (fun a ha b hb h=>(hn a ha).1.antichain (hn b hb).1
     (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h)),
    hq,fun a ha=>(hn a ha).2.2,fun a ha=>(hh a ha).1,fun a ha=>(hh a ha).2.trans hmon⟩
  exact Projection.ClockSites.actual p₁ pay
 by_contra! hu
 apply s.located.upper
 have hw':=hw.weaken hg hc hu
 rcases hp with rfl|rfl
 · exact Or.inl hw'
 exact Or.inr hw'
theorem span_stop(ht:median<value i.stop):median-beginAt≤value (i.stop-215000):=by
 have hc:215000≤ i.stop:=Dual.val_le.mp (begin_lt.trans ht).le
 refine(sub_le_sub ht.le le_rfl).trans ?_
 unfold beginAt value rat
 rw[Nat.cast_sub hc,sub_div]
theorem side_receipt(s:Selection N G C E L f ls i j)
  (ht:median<value i.stop)(hp:p₁=firstProjection∨p₁=secondProjection)
  (hF:Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
  (hs:∀a∈A₀,Side N C j p₁ a):
  (∑a∈A₀,sideRent p₁ E a)<rat 200 i.hi:=by
 have he (a) (ha:a∈A₀):rankKid a=1:=by rw[rankKid,(hs a ha).size]
 have hc:=clock_control s hp hF A₀ (sideCost p₁ E) (fun _=>median-beginAt)
  (fun a ha=>⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
  (fun a ha t=>by rw[he a ha];exact(hs a ha).site s.survey.weights s.survey.scale t)
  (fun _ _=>⟨sub_nonneg.mpr begin_lt.le,span_stop ht⟩)
 apply lt_of_eq_of_lt _ hc
 apply sum_congr rfl
 intro a ha
 rw[he a ha]
 rfl
theorem side_total(s:Selection N G C E L f ls i j)
  (ht:median<value i.stop)(hp:p₁=firstProjection∨p₁=secondProjection)
  (hF:Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
  (hs:∀a∈A₀,Side N C j p₁ a):
  (∑a∈A₀,edgeCost p₁.u a 1)≤rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-beginAt):=by
 have hh:=(side_receipt s ht hp hF hs).le
 simp only[sideRent,sideCost,←mul_sum,←sum_div,←mul_div_assoc] at hh
 have hu:=(div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.V_pos)
  (pow_pos s.survey.scale.large _))).mp hh
 rw[mul_comm] at hu
 exact(le_div_iff₀ (sub_pos.mpr begin_lt)).mpr hu
theorem Regular.joined(reg:Regular N C i j g w₀ Γ Δ cut)(s:Selection N G C E L f ls i j)
  (hs:∀a∈A₀,Side N C j firstProjection a)(hn:∀a∈A₀, ¬ Surface a):
  reg.children.due firstProjection E+(∑a∈A₀,sideRent firstProjection E a)<rat 200 i.hi:=by
 let J₀:=kids Δ cut
 let R₀:=J₀ ∪ A₀
 let ℓ (a:Ideal R):=if a∈A₀ then median-beginAt else reg.children.hours a
 let y (a:Ideal R):=if a∈A₀ then sideCost firstProjection E a else firstProjection.cost E a (rankKid a)
 have he (a) (ha:a∈A₀):rankKid a=1:=by rw[rankKid,(hs a ha).size]
 have hdis:Disjoint J₀ A₀:=by
  apply Finset.disjoint_left.mpr
  intro a ha hx
  have h:=(reg.kid ha).2.2.2
  rw[he a hx] at h
  exact hn a hx ((h.resolve_left (by omega)).2)
 have hq (a) (ha:a∈R₀):Pick N C (gateTime j) a∧independent firstProjection.e a∧rankKid a≤1:=by
  rcases mem_union.mp ha with h|h
  · have hh:=(reg.kid h).2.2.2
    exact⟨(reg.kid h).1,firstProjection.child_ind hh,hh.small⟩
  exact⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
 have hℓ (a) (ha:a∈R₀):0≤ℓ a∧ℓ a≤value (i.stop-215000):=by
  unfold ℓ
  split<;>rename_i h
  · exact⟨sub_nonneg.mpr begin_lt.le,span_stop reg.time⟩
  have ht:=(mem_union.mp ha).resolve_right h
  exact⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
 have hh:=clock_control s (p₁:=firstProjection) (Or.inl rfl) s.survey.left R₀ y ℓ hq (by
  intro a ha t
  by_cases h:a∈A₀
  · simp only[ℓ,y,if_pos h,he a h]
    exact(hs a h).site s.survey.weights s.survey.scale t
  simp only[ℓ,y,if_neg h]
  have ht:=(mem_union.mp ha).resolve_right h
  exact firstProjection.site_child s.survey.weights s.survey.scale (reg.kid ht).2.2.2
   (reg.children.later a ht) t) hℓ
 apply lt_of_eq_of_lt _ hh
 rw[show R₀=J₀ ∪ A₀ from rfl,sum_union hdis]
 congr 1
 · unfold Auction.Children.due
   apply sum_congr (show reg.children.nodes=J₀ from rfl)
   intro a ha
   have hn:=Finset.disjoint_left.mp hdis ha
   simp only[ℓ,y,if_neg hn]
   rfl
 apply sum_congr rfl
 intro a ha
 simp only[ℓ,y,if_pos ha,he a ha]
 rfl
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def screen(d:Settlement.Frame):=
 house*d.slope^2*(1673/10000) ≤
  40000000*(d.mass-d.gate+1673/10000*(d.gate-d.stop))*(d.gate-d.stop)∧d.surfaces<11*Settlement.p
instance (d:Settlement.Frame):Decidable (screen d):=by unfold screen;infer_instance
def checkList(ls:List Bin)(M e:ℕ):=
 ls.all fun i=>ls.all fun j=>
  if i.lo=j.lo∨i.hi=j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def check(k M e:ℕ):=checkList (lane k) M e
theorem certified0:check 0 11912438 15959=true :=Kq
theorem certified1:check 1 12176043 16374=true :=Kq
theorem certified2:check 2 12559854 17484=true :=Kq
theorem certified3:check 3 12113000 16095=true :=Kq
theorem certified4:check 4 13706000 10751=true :=Kq
open Atlas71.Physical.Mixed.Numeric (band panel)
theorem certified(h m:ℕ):check (band h m) (panel h m).mass (panel h m).slope=true:=by
 unfold Atlas71.Physical.Mixed.Numeric.band Atlas71.Physical.Mixed.Numeric.panel
 split_ifs
 · exact certified0
 · exact certified1
 · exact certified2
 · exact certified3
 · exact certified4
variable{k e f:ℕ}{i j:Bin}{L:Layers (value M)}
variable{ls:List Bin}{limit:ℕ}
theorem envelope(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true):
  (mkFrame M e i j).surfaces<11*Settlement.p:=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
 have he:i.lo=j.lo∨i.hi=j.lo:=s.located.adjacent.imp (fun h=>congrArg Bin.lo h) id
 have hw:screen (mkFrame M e i j):=by simpa only[ite_eq_left he,decide_eq_true_eq] using h
 exact hw.2
theorem pay_interval(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true):
  Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000):=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
 have he:i.lo=j.lo∨i.hi=j.lo:=s.located.adjacent.imp (fun h=>congrArg Bin.lo h) id
 have hw:screen (mkFrame M e i j):=by simpa only[ite_eq_left he,decide_eq_true_eq] using h
 obtain⟨_,_,h₀,h₁,_⟩:=Frame.ordered hs
 exact⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩
def jobs(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(Γ:Finset K)(cut:K→Ideal R):=
 lineBill (kids (keepOnly N C i Γ cut) cut) (fun a=>closeTime i N C (seating N C i a))
def paid(d:Settlement.Frame):=d.j*d.blend 0+d.reserve*d.blend d.stop
theorem cost_bound(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (sel:Assignment N C (gateTime j) g w Γ cut){h:ℕ}
  (u:Ruling.Tuned.Agreement g w Γ h)(hh:Span72 h)
  (hn:264940000000000000=Γ.card)(loss:ℚ)
  (hl:(mkFrame M e i j).trim≤loss)
  (hw:TagShadow N C (gateTime j) (304/100)→ceilingFee (mkFrame M e i j)≤loss):
  ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
   paid (mkFrame M e i j)+loss:=by
 let d:=mkFrame M e i j
 have hd:d.safe limit:=hs
 have hwin:=pay_interval s hs ok
 have hs₀:median<value i.stop:=by
  have h₀:=hd.2.2.1
  change mid<value i.stop at h₀
  exact lt_of_eq_of_lt (by norm_num[median,mid,value,rat]) h₀
 have hsg:value i.stop<gateTime j:=hwin.order
 have hgd:gateTime j<d.mass:=hd.2.2.2.2.1
 have hμ:d.mass<value M:=Frame.mass_upper hs
 have h₀:house*d.slope^3/(lastAt*beginAt*median*gateTime j)≤d.j*scale:=by
  have hx:lastAt=Settlement.last:=by norm_num[lastAt,Settlement.last]
  have hy:beginAt=Settlement.start:=by norm_num[beginAt,Settlement.start,value,rat]
  have hz:median=Settlement.mid:=by norm_num[median,Settlement.mid,value,rat]
  rw[hx,hy,hz]
  exact Frame.points_allow hd
 have h₁:2*(house*d.slope^2*710000000/(gateTime j-lastAt))≤d.j*scale:=by
  rw[show lastAt=Settlement.last by norm_num[lastAt,Settlement.last]]
  exact Frame.curves_allow hd
 have hx:=(sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
  (p₁:=d.firstPay) (by
   change d.firstPay*scale≤d.j*scale*((d.mass-d.gate)/d.mass)
   unfold Frame.firstPay
   exact le_of_eq (by ring)) (Frame.blend_first hd)
 obtain⟨hₐ,hb,hc⟩:=Frame.reserve_allow hd
 have hy:=sel.quick_bill s.survey hsg.le
  (fun _ hP ha _ ht hz=>hP.others s.survey hwin u hh ht hz ha)
  hgd hμ hₐ hb hc (w:=d.secondPay) (by
   change d.secondPay≤d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
   unfold Frame.secondPay
   exact le_of_eq (by ring)) (Frame.blend_second hd)
 have hz:=divisor_total s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
 rw[div_le_iff₀ Frame.scale_pos] at hz ⊢
 change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
  d.j*d.blend 0*scale at hx
 change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
  d.reserve*d.blend d.stop*scale at hy
 change ((divisors Γ cut).card:ℚ)≤(d.pay*loadFour Γ cut d.slope+loss)*scale at hz
 change _≤(paid d+loss)*scale
 unfold paid
 unfold Frame.pay at hz
 linarith only[hx,hy,hz]
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{ls:List Bin}{limit:ℕ}
variable{i j:Bin}{k f h e:ℕ}{L:Layers (value M)}{I₀:Finset (Ideal R)}{box:Ideal R→Finset K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def supplement(I₀:Finset (Ideal R)):=I₀.filter includeSide
structure Irregular(N:Net Ω (Fin 5)) (C:ℕ) (j:Bin) (I₀:Finset (Ideal R)):Prop where
 pick:∀J∈I₀,Pick N C (gateTime j) J
 dimP:∀J∈I₀,dim J=2
 non:∀J∈I₀, ¬ Surface J
namespace Irregular
variable(q₀:Irregular N C j I₀)
include q₀
theorem left(h:J∈supplement I₀):Side N C j firstProjection J:=by
 obtain⟨h,hs,hv,ht⟩:=mem_filter.mp h
 exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right(h:J∈supplement I₀):Side N C j secondProjection J:=by
 obtain⟨h,hs,hv,ht⟩:=mem_filter.mp h
 exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late(sd:median<gateTime j)(h:J∈I₀):Late N C (gateTime j) J 2 median:=by
 have he:=(q₀.pick J h).late sd (q₀.dimP J h).le
 rwa[q₀.dimP J h] at he
theorem toll(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hd:(Settlement.mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h)(hn:264940000000000000=Γ.card)
  (hs:∀J∈I₀,box J⊆Γ)(hz:∀J∈I₀,On g w₀ J (box J)):
  (∑J∈I₀,((box J).card:ℚ)) ≤
   ((∑i'∈supplement I₀,sideRent firstProjection ((e:ℚ)/1000) i') +
    (Settlement.mkFrame M e i j).irregular)*Settlement.scale:=by
 let D:=Settlement.mkFrame M e i j
 have hc:=envelope s hd ok
 have hdt:D.safe limit:=hd
 have h₀:median=Settlement.mid:=by norm_num[median,value,rat,Settlement.mid]
 have h₁:beginAt=Settlement.start:=by norm_num[beginAt,value,rat,Settlement.start]
 have h₂:firstProjection.β=Settlement.B:=by norm_num[firstProjection,Projection.β,Settlement.B]
 have h₃:secondProjection.β=Settlement.A:=by norm_num[secondProjection,Projection.β,Settlement.A]
 have h₄:median<value i.stop:=lt_of_eq_of_lt h₀ hd.2.2.1
 have h₅:median<gateTime j:=h₄.trans (Settlement.Frame.ordered hd).2.2.1
 have hx:(∑i∈supplement I₀,edgeCost S i 1)≤D.left:=by
  have hu:=side_total (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
   s.survey.left (fun _ h=>q₀.left h)
  rw[h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
  exact hu
 have hy:(∑i∈supplement I₀,edgeCost T i 1)≤D.right:=by
  have hu:=side_total (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
   s.survey.right (fun _ h=>q₀.right h)
  rw[h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
  exact hu
 have he:(∑J∈I₀,area5 J 2)≤D.surfaces:=
  surface_limit s.survey hd (Settlement.Frame.mass_upper hd) (fun _ h=>q₀.late h₅ h)
 obtain⟨_,_,_,_,_,_,hl,hr,_⟩:=hdt
 have hs' (J) (hJ:J∈I₀) (hi:includeSide J):J∈supplement I₀:=mem_filter.mpr ⟨hJ,hi⟩
 have hh:(∑J∈I₀,((box J).card:ℚ))≤ ∑J∈I₀,budgetSide D J:=by
  apply sum_le_sum
  intro a ha
  apply surplus (q₀.pick a ha).prime (q₀.dimP a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
   ((single_le_sum (f:=fun J=>area5 J 2) (fun _ _=>area5_nn ..) ha).trans he) hc
  · exact fun h=>(single_le_sum (f:=fun J=>edgeCost S J 1)
     (fun _ hj=>edge_nn S_good (q₀.left hj).size) (hs' a ha h)).trans (hx.trans hl)
  exact fun h=>(single_le_sum (f:=fun J=>edgeCost T J 1)
    (fun _ hj=>edge_nn T_good (q₀.right hj).size) (hs' a ha h)).trans (hy.trans hr)
 have hy':=mul_le_mul_of_nonneg_left he (show 0≤D.rate from
  (show(0:ℚ)≤14175 by norm_num).trans (le_max_left ..))
 let coeff:=(Settlement.mid-Settlement.start)*Settlement.scale/(4*Settlement.B*Settlement.V*D.slope^2)
 have hpay:(∑a∈supplement I₀,sideRent firstProjection D.slope a)*Settlement.scale =
   coeff * ∑a∈supplement I₀,edgeCost S a 1:=by
  simp only[sideRent,sideCost,←mul_sum,←sum_div,h₀,h₁,h₂]
  change (Settlement.mid-Settlement.start)*((∑a∈supplement I₀,edgeCost S a 1)/
   (4*Settlement.B*Settlement.V*D.slope^2))*Settlement.scale=_
  unfold coeff;ring
 have hnon:0≤ ∑a∈supplement I₀,edgeCost S a 1:=
  sum_nonneg fun a ha=>edge_nn S_good (q₀.left ha).size
 have hex:(14860000000-coeff)*(∑a∈supplement I₀,edgeCost S a 1)≤D.extra:=
  mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
 simp only[budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum] at hh
 change _≤((∑a∈supplement I₀,sideRent firstProjection D.slope a)+D.irregular)*Settlement.scale
 rw[add_mul,hpay,Settlement.Frame.irregular,div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne']
 unfold supplement at *
 linarith only[hh,hy',hex,hy]
end Irregular
def spill(Γ:Finset K)(cut:K→Ideal R)(E:ℚ):=
 ∑a∈supplement ((failsSurface Γ cut).image cut),sideRent firstProjection E a
theorem Assignment.irregular(sel:Assignment N C (gateTime j) g w₀ Γ cut):
  Irregular N C j ((failsSurface Γ cut).image cut):=by
 have hh (P) (hP:P∈(failsSurface Γ cut).image cut):
   Pick N C (gateTime j) P∧dim P=2∧ ¬Surface P:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hd,hb⟩:=mem_filter.mp hz
  exact⟨sel.has z hz,hd,hb⟩
 exact⟨fun i h=>(hh i h).1,fun i h=>(hh i h).2.1,fun i h=>(hh i h).2.2⟩
theorem Assignment.surfaces(sel:Assignment N C (gateTime j) g w₀ Γ cut)
  (s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hd:(Settlement.mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h)(hn:264940000000000000=Γ.card):
  ((failsSurface Γ cut).card:ℚ) ≤
   (spill Γ cut (e/1000)+(Settlement.mkFrame M e i j).irregular)*Settlement.scale:=by
 let B₀:=failsSurface Γ cut
 have hs:B₀⊆Γ:=Finset.filter_subset ..
 rw[←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi=>mem_image_of_mem _ hi)]
 exact sel.irregular.toll s hd ok pk ht hn (fun _ _ _ hz=>hs (fiber_mem.mp hz).1)
  (fun _ _=>sel.fiber_on hs)
theorem Regular.net_credit(reg:Regular N C i j g w₀ Γ Δ cut)
  (s:Selection N G C E L f ls i j):
  0≤ spill Γ cut E∧reg.children.due firstProjection E+spill Γ cut E<rat 200 i.hi:=by
 have h:=reg.toAssignment.irregular
 exact⟨sum_nonneg (fun _ hx=>(h.left hx).rent_nn s.survey.scale.large),
  reg.joined s (fun _ hx=>h.left hx) (fun a hx=>h.non a (mem_filter.mp hx).1)⟩
end Iris71.Certificate.Corridor.Section
end
end
end
