import ProximityPrize.SubmissionLower.BrView18
import ProximityPrize.SubmissionLower.AnglePrefix18
import ProximityPrize.SubmissionLower.YSteps18
import ProximityPrize.SubmissionLower.AngularView18
import ProximityPrize.SubmissionLower.FluxRuns18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Simultaneous capacity from a relation with ordinary width at most seven. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Seam18
open Finset Module Contact Census Plane Pool Gauge Deck MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{K E Φ:Type} [Field E][Field K][Field Φ][Algebra K Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y:Φ}{s t i j c d a w:ℕ}
 {f h:Polynomial Φ}
def scale(i:Coord):ℕ:=if i=2∨i=3 then 1 else 0
theorem scale_eq(ν:Shape):Finsupp.weight scale ν=ν 2+ν 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
def value(x y:Φ)(s t:ℕ):Fin (s+1) ⊕ Fin (t+1)→Φ:=
 Sum.elim (fun r=>x^(r.val%2)*y^(r.val/2)) (fun r=>x^r.val)
def rows(K:Type)[Field K][Algebra K Φ](x y:Φ)(s t:ℕ):=
 Submodule.span K (Set.range (value x y s t))
instance:Module.Finite K (rows K x y s t):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem count(K:Type)[Field K][Algebra K Φ](x y:Φ)(s t:ℕ):
  finrank K (rows K x y s t)≤ s+t+2:=by
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 refine(Fintype.card_range_le _).trans ?_
 simp
 omega
theorem row(h:Lead K x y 2 3 7 2 1)(hs:i+2*j≤s)(ht:i+j≤t):
  x^i*y^j∈rows K x y s t:=by
 suffices hh:∀n i j,i+2*j≤s→i+j≤t→2*i+3*j=n→x^i*y^j∈rows K x y s t from
  hh _ i j hs ht rfl
 intro n
 induction n using Nat.strong_induction_on with
 | ind n hn=>
  intro i j hi hj he
  by_cases hc:i<2
  · refine Submodule.subset_span ⟨Sum.inl ⟨i+2*j,Nat.lt_succ_of_le hi⟩,?_⟩
    change x^((i+2*j)%2)*y^((i+2*j)/2)=_
    rw[show(i+2*j)%2=i by omega,show(i+2*j)/2=j by omega]
  by_cases hd:j=0
  · subst j
    rw[pow_zero,mul_one]
    exact Submodule.subset_span ⟨Sum.inr ⟨i,by omega⟩,rfl⟩
  let L:=LinearMap.mul K Φ (x^(i-2)*y^(j-1))
  have hh:Lower K x y 2 3 2 1≤(rows K x y s t).comap L:=by
   refine Submodule.span_le.mpr ?_
   rintro _ ⟨u,v,hp,rfl⟩
   change x^(i-2)*y^(j-1)*(x^u*y^v)∈rows K x y s t
   rw[mul_mul_mul_comm,←pow_add,←pow_add]
   unfold Prior at hp
   exact hn _ (by omega) _ _ (by omega) (by omega) rfl
  have hm:x^(i-2)*y^(j-1)*(x^2*y^1)∈rows K x y s t:=hh h.lower
  rwa[mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel (by omega:2≤ i),
   Nat.sub_add_cancel (by omega:1≤j)] at hm
theorem angular(ν:Shape):Finsupp.weight Angle18.scale ν=ν 2+2*ν 3:=
 Angle18.tail_eq ν
theorem ordinary(ν:Shape):Finsupp.weight Banner.scale ν=2*ν 2+3*ν 3:=
 Banner.tail_eq ν
theorem project(hl:Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 2 1)
  (hx:x∈sheet φ Angle18.scale scale s t):
  x∈rows (base φ 2) (axis φ 2) (axis φ 3) s t:=by
 obtain⟨P,hP,hQ,rfl⟩:=hx
 rw[as_sum P,map_sum]
 refine Submodule.sum_mem _ fun ν hν=> ?_
 obtain⟨k,hk⟩:=split_axis φ (show(2:Coord)≠3 by decide) ν (P.coeff ν)
 have he:=congrArg Prod.fst hk
 simp only[Prod.smul_fst,dot] at he
 rw[he]
 exact Submodule.smul_mem _ _ (row hl ((angular ν).symm.le.trans (hP ν hν))
  ((scale_eq ν).symm.le.trans (hQ ν hν)))
theorem capacity{J:Type} [Fintype J]{u:J→Φ}
  (hc:Cut φ 2 Banner.scale 7)(hi:LinearIndependent (base φ 2) u)
  (hu:∀j,u j∈sheet φ Angle18.scale scale s t):Fintype.card J≤s+t+6:=by
 obtain⟨c,d,hl⟩:=hc.leads
 change Lead _ _ _ 2 3 7 c d at hl
 have hf:=hl.fits
 by_cases he:2*c+3*d≤6
 · have hc':Cut φ 2 Banner.scale 6:=
    ⟨hc.diff,hc.pos₁,hc.pos₂,c,d,⟨by change c*2+d*3≤6;omega,hl.lower⟩⟩
   have hm:∀j,u j∈sheet φ Banner.scale Banner.scale (s+t) (s+t):=by
    intro j
    obtain⟨P,hP,hQ,h⟩:=hu j
    have hp:WeightCap Banner.scale (s+t) P:=by
     intro ν hν
     have ha:=hP ν hν
     have hb:=hQ ν hν
     rw[angular] at ha
     rw[scale_eq] at hb
     rw[ordinary]
     omega
    exact⟨P,hp,hp,h⟩
   have h:=hc'.capacity hi hm
   change Fintype.card J*(2*3)≤6*(s+t+2*3) at h
   omega
 obtain⟨rfl,rfl⟩:c=2∧d=1:=by omega
 have hs:Submodule.span (base φ 2) (Set.range u) ≤
   rows (base φ 2) (axis φ 2) (axis φ 3) s t:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact project hl (hu j)
 have h:=(Submodule.finrank_mono hs).trans (count ..)
 rw[finrank_span_eq_card hi] at h
 omega
theorem multiplicity(hφ:Fractions φ.toRingHom)(hc:Cut φ 2 Banner.scale 7)
  (hh:h≠0)(hf:f∈parts h)(hx:Transcendental (base φ 2) (f.coeff i))
  (hu:cloud E h≤ sheet φ Angle18.scale scale s t)
  {r:ℕ}{u:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) u):
  r*copies h f≤s+t:=by
 obtain⟨y,c,hy,hs⟩:=asymptotic_spread hφ hh hu
 obtain⟨a,v,hv,_,ht⟩:=clears (w₁:=Angle18.scale) (w₂:=scale) hφ
  (S:=Submodule.span E (Set.range u)) (Submodule.fg_span (Set.finite_range _))
 apply natural_coeff (c:=2*(a+c)+6)
 intro n
 have hi':=independent_times (trans_block hx hi (n*copies h f))
  (mul_ne_zero hv (mul_ne_zero hy (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh))))
 have he:=capacity (s:=a+(n*s+c)) (t:=a+(n*t+c)) hc hi' (fun j=>by
  rw[mul_mul_mul_comm,mul_assoc y]
  exact combine (ht _ (Submodule.subset_span (Set.mem_range_self j.1)))
   (hs n _ (factor_member E hh hf i n j.2.val j.2.isLt.le)))
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
 convert he using 1<;>ring
end Aster71.Banner.Seam18
end
end
section
/-! A simultaneous cutoff in i+2j and i+j. Subtract the part of each
angular slice that lies strictly beyond the second cutoff. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Seam18
open Finset Contact Slope18
open scoped Classical
variable{a w s t n:ℕ}
noncomputable def strip(a w s t:ℕ):=
 (Contact.entries a w w).filter fun x=>grade 2 x≤s∧x 2+x 3≤t
noncomputable def beyond(a w t n:ℕ):=
 (Contact.entries a w w).filter fun x=>grade 2 x<t+1+n∧t<x 2+x 3
noncomputable def fringe(a w t n:ℕ):=
 (slice 2 a w (t+1+n)).filter fun x=>t<x 2+x 3
theorem beyond_succ(a w t n:ℕ):
  (beyond a w t (n+1)).card=(beyond a w t n).card+(fringe a w t n).card:=by
 have he:beyond a w t (n+1)=beyond a w t n ∪ fringe a w t n:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp only[beyond,fringe,slice,mem_filter,mem_union,hx,true_and,false_and,or_self]<;>try omega
 rw[he,card_union_of_disjoint]
 refine disjoint_left.mpr ?_
 intro x hx hy
 simp only[beyond,fringe,slice,mem_filter] at hx hy
 omega
def clipped(a w t n:ℕ):Finset Slots:=
 (Ico (lo 2 w (t+1+n)) (n+1)).sigma fun j=>
  (range (span 2 w (t+1+n) j)).sigma fun k=>range (height 2 a (t+1+n) j k)
private noncomputable def make(t n:ℕ)(k:Slots):Shape:=
 Finsupp.equivFunOnFinite.symm ![k.2.2,k.2.1,t+1+n-2*k.1,k.1]
theorem fringe_card(a w t n:ℕ)(hs:t+1+n≤2*t):
  (fringe a w t n).card= ∑j∈Ico (lo 2 w (t+1+n)) (n+1),
   ∑k∈range (span 2 w (t+1+n) j),height 2 a (t+1+n) j k:=by
 have he:(fringe a w t n).card=(clipped a w t n).card:=by
  refine card_nbij' (fun x=>⟨x 3,x 1,x 0⟩) (make t n) ?_ ?_ ?_ ?_
  · intro x hx
    rw[Finset.mem_coe,fringe,mem_filter,in_slice (Or.inl rfl)] at hx
    simp only[Finset.mem_coe,clipped,mem_sigma,mem_Ico,mem_range,lo,span,height]
    omega
  · intro k hk
    simp only[Finset.mem_coe,clipped,mem_sigma,mem_Ico,mem_range,lo,span,height] at hk
    rw[Finset.mem_coe,fringe,mem_filter,in_slice (Or.inl rfl)]
    change (k.2.2+k.2.1+(t+1+n-2*k.1)+k.1≤a ∧
     k.2.1+2*(t+1+n-2*k.1)+3*k.1≤w∧t+1+n-2*k.1+2*k.1=t+1+n) ∧
     t<t+1+n-2*k.1+k.1
    omega
  · intro x hx
    rw[Finset.mem_coe,fringe,mem_filter,in_slice (Or.inl rfl)] at hx
    ext i
    fin_cases i
    · rfl
    · rfl
    · change t+1+n-2*x 3=x 2
      omega
    rfl
  · intro k hk
    rfl
 rw[he,clipped,card_sigma]
 simp only[card_sigma,card_range]
theorem fringe_formula(ha:w≤a)(hs:t+1+n≤2*t)(hw:2*t+1+n<w):
  12*((fringe a w t n).card:ℤ) =
   partialLine 1 a w (t+1+n:ℕ) (n+1:ℕ)-partialLine 1 a w (t+1+n:ℕ) (lo 2 w (t+1+n)):=by
 have hl:lo 2 w (t+1+n)≤n+1:=by unfold lo;omega
 rw[fringe_card _ _ _ _ hs,partial_eq,partial_eq,←mul_sub,←sum_Ico_eq_sub _ hl]
 push_cast
 rw[show(12:ℤ)=6*2 by decide,mul_assoc,Finset.mul_sum]
 refine congrArg (fun x:ℤ=>6*x) (sum_congr rfl (fun j hj=> ?_))
 have h':j∈Ico (lo 2 w (t+1+n)) (hi 2 (t+1+n)):=by
  rw[mem_Ico] at hj ⊢
  unfold hi
  omega
 simpa using line_eq (Or.inl rfl) ha h'
def removed(a w t n:ℕ):ℤ:=
 batch 1 a w (t+1) 1 1 1 n-Slope18.lower 2 a w (t+1+n)+Slope18.lower 2 a w (t+1)
theorem removed_eq(ha:w≤a)(hs:n≤2*t-t)(hw:n≤w-(2*t+1)):
  removed a w t n=144*((beyond a w t n).card:ℤ):=by
 induction n with
 | zero=>
  have h:beyond a w t 0=∅ := by
   ext x
   simp only[beyond,mem_filter,grade,notMem_empty,iff_false]
   omega
  simp[h,removed,batch_zero (Or.inl rfl)]
 | succ n ih=>
  have he:=ih (by omega) (by omega)
  have hf:=fringe_formula (t:=t) (n:=n) ha (by omega) (by omega)
  unfold removed at he ⊢
  rw[batch_succ (Or.inl rfl),show t+1+n.succ=t+1+n+1 by omega,
   low_succ (Or.inl rfl),beyond_succ,Nat.cast_add]
  simp only[one_mul,Nat.div_one,Nat.cast_add,Nat.cast_one] at hf he ⊢
  rw[show(2:ℤ)*((2:ℕ):ℤ)-3=1 by decide]
  linarith
def breaks(w s t:ℕ):=min (min s (2*t)-t) (w-(2*t+1))
def tally(a w s t:ℕ):=
 Angle18.prefix a w (min s (2*t)+1)-(removed a w t (breaks w s t)).toNat/144
theorem tally_eq(ha:w≤a)(s t:ℕ):(strip a w s t).card=tally a w s t:=by
 have he:Angle18.strip a w (min s (2*t)+1) =
   strip a w s t ∪ beyond a w t (breaks w s t):=by
  ext x
  simp only[Angle18.strip,Angle18.tail_eq,strip,beyond,mem_filter,mem_union,
   entry,ord_eq,grade,breaks]
  omega
 have hd:Disjoint (strip a w s t) (beyond a w t (breaks w s t)):=by
  apply disjoint_left.mpr
  intro x hx hy
  simp only[strip,beyond,mem_filter] at hx hy
  omega
 have hr:=removed_eq (t:=t) (n:=breaks w s t) ha (by unfold breaks;omega) (min_le_right ..)
 rw[tally,←Angle18.prefix_eq ha,he,card_union_of_disjoint hd,hr]
 omega
end Aster71.Banner.Seam18
end
section
/-! Exact rank of a simultaneous slice for a relation of width seven. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Seam18
open Finset Module Biv Contact Census Plane Pool Gauge Deck MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P:MvPolynomial Coord E}
 {x:Shape}{s t i j c d a w l k r u b:ℕ}{f h:Polynomial Φ}
 {V:Submodule E (Polynomial Φ)}
theorem widths(hh:H≠0)(hq:width H=7):
  weightedTotalDegree Angle18.scale H=4∧weightedTotalDegree scale H=3:=by
 obtain⟨ν,hν,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh)
  (Finsupp.weight Banner.scale)
 have hv:2*ν 2+3*ν 3=7:=(ordinary ν).symm.trans (he.symm.trans hq)
 have hi:ν 2=2∧ν 3=1:=by omega
 have h (μ) (hμ:μ∈H.support):2*μ 2+3*μ 3≤7:=by
  rw[←ordinary,←hq]
  exact highest _ _ _ hμ
 apply And.intro<;>apply le_antisymm
 · refine cap_equiv.mpr fun μ hμ=> ?_
   rw[angular]
   have:=h _ hμ
   omega
 · exact(show 4≤Finsupp.weight Angle18.scale ν by rw[angular];omega).trans (highest _ H _ hν)
 · refine cap_equiv.mpr fun μ hμ=> ?_
   rw[scale_eq]
   have:=h _ hμ
   omega
 exact(show 3≤Finsupp.weight scale ν by rw[scale_eq];omega).trans (highest _ H _ hν)
def box(E:Type)[Field E](a w s t:ℕ):=
 restrictSupport E (↑(strip a w s t):Set Shape)
def view(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w s t:ℕ):=
 (box E a w s t).map φ.toLinearMap
instance finite:Module.Finite E (box E a w s t):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance finite_view:Module.Finite E (view φ a w s t):=by
 unfold view
 infer_instance
theorem box_size(E:Type)[Field E](a w s t:ℕ):
  finrank E (box E a w s t)=(strip a w s t).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem strip_mem:x∈strip a w s t↔
  x.degree≤a∧ord x≤w∧Finsupp.weight Angle18.scale x≤s∧Finsupp.weight scale x≤t:=by
 rw[strip,mem_filter,entry,ord_eq,angular,scale_eq,Slope18.grade]
 omega
theorem box_mem:P∈box E a w s t↔ ∀x∈P.support,x∈strip a w s t:=
 mem_restrictSupport_iff E
theorem box_iff:P∈box E a w s t↔P.totalDegree≤a∧idx P≤w ∧
  weightedTotalDegree Angle18.scale P≤s∧weightedTotalDegree scale P≤t:=by
 rw[box_mem]
 constructor
 · intro h
   exact⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.2.2⟩
 rintro ⟨ha,hw,hs,ht⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val P _ hx).trans hw,
  (highest _ P _ hx).trans hs,(highest _ P _ hx).trans ht⟩
theorem product(hh:H≠0)(hq:width H=7)
  (hb:H.totalDegree≤a)(hu:idx H≤w)(hs:4≤s)(ht:3≤t):
  H*P∈box E a w s t↔P∈box E (a-H.totalDegree) (w-idx H) (s-4) (t-3):=by
 by_cases he:P=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 obtain⟨h₁,h₂⟩:=widths hh hq
 rw[box_iff,box_iff,totalDegree_mul_of_isDomain hh he,idx,
  weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,h₁,h₂]
 unfold idx at *
 omega
theorem kernel(hp:principal φ H)(hh:H≠0)(hq:width H=7)
  (hb:H.totalDegree≤a)(hu:idx H≤w)(hs:4≤s)(ht:3≤t):
  box E a w s t⊓LinearMap.ker φ.toLinearMap =
   (box E (a-H.totalDegree) (w-idx H) (s-4) (t-3)).map (LinearMap.mulLeft E H):=by
 ext P
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change P∈box E a w s t∧φ P=0↔_
 rw[hp P]
 constructor
 · rintro ⟨hP,G,rfl⟩
   exact⟨G,(product hh hq hb hu hs ht).mp hP,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(product hh hq hb hu hs ht).mpr hG,dvd_mul_right _ G⟩
def quota(a w b u s t:ℕ):=
 tally a w s t-if 4≤s∧3≤t then tally (a-b) (w-u) (s-4) (t-3) else 0
theorem rank(hp:principal φ H)(hh:H≠0)(hq:width H=7)
  (hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(s t:ℕ):
  finrank E (view φ a w s t)=quota a w H.totalDegree (idx H) s t:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E a w s t)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype] at hg
 unfold quota view
 split
 · rename_i h
   rw[kernel hp hh hq hb hu h.1 h.2,inj_map_dim _ hx,box_size,box_size,
    tally_eq hw,tally_eq ha] at hg
   omega
 rename_i h
 have hz:box E a w s t⊓LinearMap.ker φ.toLinearMap= ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro P hP
  obtain⟨h₀,h₁⟩:=Submodule.mem_inf.mp hP
  obtain⟨Q,rfl⟩:=(hp _).mp (LinearMap.mem_ker.mp h₁)
  by_cases he:Q=0
  · rw[he,mul_zero];exact zero_mem _
  obtain⟨hA,hB⟩:=widths hh hq
  obtain⟨_,_,h₂,h₃⟩:=box_iff.mp h₀
  rw[weight_mul _ hh he,hA] at h₂
  rw[weight_mul _ hh he,hB] at h₃
  omega
 rw[hz,finrank_bot,add_zero,box_size,tally_eq ha] at hg
 rwa[Nat.sub_zero]
theorem view_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w s t:ℕ):
  view φ a w s t≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro P hP
 refine Banner.tail_mem.mpr fun ν hν=>Banner.strip_mem.mpr ?_
 obtain⟨hd,hw,_,_⟩:=strip_mem.mp (box_mem.mp hP _ hν)
 refine⟨hd,hw,?_⟩
 rw[ord_eq] at hw
 rw[Banner.tail_eq]
 omega
theorem no_witness(hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hq:width H=7)(hu:s+t≤r*k)(hr:0<r)(hh:h≠0)
  (hv:∀j,h.coeff j∈view φ a w s t):¬Divisor18.Witness φ r k h:=by
 rintro ⟨f,hf,hk,i,hx,v,hi⟩
 have hc:Cut φ 2 Banner.scale 7:=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp hq.le)
   ((hp H).mpr (dvd_refl _)) hn
 have hm:cloud E h≤sheet φ Angle18.scale scale s t:=by
  refine cloud_le.mpr fun j=> ?_
  obtain⟨P,hP,he⟩:=hv j
  obtain⟨_,_,h₁,h₂⟩:=box_iff.mp hP
  exact⟨P,cap_equiv.mp h₁,cap_equiv.mp h₂,he⟩
 exact(Nat.mul_lt_mul_of_pos_left hk hr).not_ge ((multiplicity hφ hc hh hf hx hm hi).trans hu)
def left(a w b u r l k:ℕ):=
 let s:=4*r*k/7
 (l-k)*(massFast a w-massFast (a-b) (w-u)-quota a w b u s (r*k-s))
theorem band[Infinite E]{p:ℕ} [CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hq:width H=7)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hw:w-idx H≤a-H.totalDegree)
  (hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→Divisor18.Witness φ r k P):
  finrank E V≤left a w H.totalDegree (idx H) r l k:=by
 let s:=4*r*k/7
 let t:=r*k-s
 have hs:s+t≤r*k:=by unfold t s;rw[mul_assoc];omega
 have hz:=Divisor18.rows hk hl hv hwit (view_le φ a w s t)
  (fun _ hh' hv'=>no_witness hp hφ hn hq hs hr hh' hv')
 rw[Angle18.rank_main hp hh hb hu ha hw,rank hp hh hq hb hu ha hw] at hz
 exact hz
end Aster71.Banner.Seam18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Module MvPolynomial Contact Banner Census Plane Deck Koala73.Geometry Koala73.Loom Raw
open scoped Classical
local notation "Coord" => Fin 4
/-- Expenses are debited in units of one million. -/
def Step.loss(C:ℕ)(z:Step):=
 (2130706433*132145*C*z.exceptional+999999)/1000000
def Step.regular(row:Lane18)(d c b u p:ℕ)(x:Batch)(z:Step):Bool:=
 Lane18.nodeTest row b u x.a x.w x.l x.block.scale p z.k z.level &&
 decide (z.exceptional=0∧(z.k=Angular18.last d row.q u x.w ∨
  Angular18.limit d row.q c x.a x.w b u x.l z.k≤z.left))
def Batch.regular(row:Lane18)(d c b u p:ℕ)(x:Batch)(steps:List Step):Bool:=
 decide (12*b*x.a<2130706433) && Step.ordered 0 steps &&
 decide (Step.price 0 (x.initialRank b u) steps≤(x.l+1)*x.cap) &&
 steps.all (Step.regular row d c b u p x)
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{H:Form k}
 {D:Polynomial k}{S:Axis k}
 {row:Lane18}{x:Batch}{steps:List Step}
 {p d c:ℕ}{d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem Batch.regular_ledger[Infinite E][CharP Φ 2130706433]
  (hv:x.valid H.totalDegree (Raw.index H) (excess H))
  (hp:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hh:H≠0)(hb:H.totalDegree≤x.a)
  (ht:(toE H).totalDegree<2130706433)
  (hfit:Angular18.Fits φ (toE H) δ₀ row.q c d)
  (hpay:x.regular row d c H.totalDegree (Raw.index H) p steps=true)
  (hbad:∀z∈steps,
   Lane18.nodeTest row H.totalDegree (Raw.index H) x.a x.w x.l x.block.scale p z.k z.level=true →
   ∀P∈x.towerAt φ pin msg μ H D S z.level,P∈roof φ x.l x.a x.w (x.w+1) →
    P≠0→ ¬Gauge.Guarded E δ₀ P z.k):
  x.ledger φ pin msg μ H D S:=by
 simp only[regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hpay
 obtain⟨⟨⟨hc,ho⟩,hs⟩,hstep⟩:=hpay
 refine x.ledger_of_steps hv hp hh hb ho hs ?_
 obtain⟨_,_,ha,hu,hw,_,_,hl,_⟩:=hv
 have hm:12*(toE H).totalDegree*x.a<2130706433:=by rwa[base_degree]
 intro z hz U hU hr
 have hz':=hstep z hz
 simp only[Step.regular,Bool.and_eq_true,decide_eq_true_eq] at hz'
 have hk:0<z.k:=by
  have h:=hz'.1
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1
 have hwit:∀P∈U,P≠0 →
   Divisor18.Witness φ (Angular18.many d (idx (toE H)) x.w z.k) z.k P:=
  fun P hP he=>Angular18.detect hp hf hn hd ht hfit hk hm hl (hr hP) he
   (hbad z hz hz'.1 P (hU hP) (hr hP) he)
 rcases hz'.2.2 with he|he
 · have hzero:U=⊥ := by
    apply le_bot_iff.mp
    intro P hP
    rw[Submodule.mem_bot]
    by_contra hne
    have hhit:=hwit P hP hne
    rw[base_index,he] at hhit
    exact Angular18.endpoint hp hf hn hfit.high (hr hP) hne hhit
   rw[hzero,finrank_bot]
   exact Nat.zero_le _
 have h:=Angular18.dual hk (hl.trans (by decide:4000000<2130706433))
  hp hf hn (base_ne hh) ((base_degree _).le.trans hb) ((base_index _).le.trans hu)
  ha (by rw[base_index,base_degree];exact hw) hr hwit
  hfit.low hfit.high hfit.lower hfit.upper
 rw[base_degree,base_index] at h
 exact h.trans he
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace YClip18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem regular_forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=2)(hhz:row.hazard=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ row.q c d)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  {x:Batch}{steps:List Step}
  (hp:x.regular row d c H.totalDegree (Raw.index H) p steps=true)
  (hv:x.valid H.totalDegree (Raw.index H) (excess H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H)
   x.block.depth x.block.scale)
  (hf₀:Funding H.totalDegree (Raw.index H) (excess H) x.trim
   (altitude (131071+D.natDegree) H) D.natDegree x.l x.a x.w
   x.block.depth x.block.scale x.block.charge x.cap):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 refine ledger_forbid hA τ.positive S hμ IRSProfile.card_index hφ hf₀
  (x.regular_ledger hv hφ hf hsep hd hA.prime.ne_zero hf₀.bounds.1 hb hfit hp ?_)
 intro z hz hnode P hP hr hne hg
 obtain⟨hscale,_,_,_,_,_,_,hl,_⟩:=hv
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg
  hscale hl hnode τ.tight ?_
 intro z' hz' i' j' h1 h2
 have hvis:z'∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz',he z' hz'⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact τ.naK2 (.inr ⟨hhz,by omega⟩) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hP hvis h1 h2
/-- The physical budget and its rank ledger can be supplied independently. -/
def RegularPlan(b u n L q c d s t g:ℕ):Prop:=
 ∃(m p:ℕ) (row:Lane18) (xs:List Batch),
  720*m+Angular18.screenRate b u≤720*n∧Lane18.Allowed b u row ∧
  Grant18 b u m p 0∧row.hazard=2∧row.q=q∧row.s=s∧row.t=t ∧
  Physical b u g (132024*b) L xs∧ ∀x∈xs, ∃steps,x.regular row d c b u p steps=true
variable{G:MvPolynomial Coord E}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem regular_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen s t)
  (hplans:RegularPlan H.totalDegree (Raw.index H) n j q c d s t (excess H))
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨m₀,p,row,xs,hcost,ok,hc,hz,rfl,rfl,rfl,hr,hled⟩:=hplans
 have hv:=Angular18.regular hc hh.full g.toMidSetup hh.large hcost hG hno
 have ht:=hc.large.trans_lt hv
 have hs:screen⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈screen,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨x,hx,hvalid,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hdeg) hh₁ hdeg
 obtain⟨steps,htest⟩:=hled x hx
 rw[zero_add] at hv
 exact regular_forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hfit ok (by exact_mod_cast hv)
  htest hvalid ha hpay
theorem regular_finish
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:7≤Raw.index H)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hguard:Plane.Flux18.Safe φ δ₀ (width (toE H))→False)
  (hplan:RegularPlan H.totalDegree (Raw.index H) n j q c d
   (2*H.totalDegree-4) (2*Raw.index H-10) (excess H)):False:=by
 obtain⟨hG,hno⟩:=Swell.Flux18.screening hh.full hdg
 rcases Swell.Flux18.run_or_guard hh.full g hφ hf hd hdg hbl hbh hu with hrun|h
 · exact regular_visible τ hh g hφ hf hd hdg hfit hG hno hrun hplan hl.bound (hl.low hh g hH τ)
 exact hguard h
end YClip18
end Aster71.Swell
end
end
section
/-! Segments in a list of paid multiplicity thresholds for ordinary width seven. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.YClip18
open Contact Banner
variable{b u p i v t j w c:ℕ}{row:Lane18}{x:Batch}
def Step.seam(row:Lane18)(b u p:ℕ)(x:Batch)(z:Step):Bool:=
 Lane18.nodeTest row b u x.a x.w x.l x.block.scale p z.k z.level &&
 decide (z.k=Angular18.last 6 row.q u x.w ∨
  Seam18.left x.a x.w b u 1 x.l z.k≤z.left)
def Batch.seam(row:Lane18)(b u p:ℕ)(x:Batch)(steps:List Step):Bool:=
 decide (12*b*x.a<2130706433) && Step.ordered 0 steps &&
 decide (Step.price 0 (x.initialRank b u) steps≤(x.l+1)*x.cap) &&
 steps.all (Step.seam row b u p x)
def Bill(row:Lane18)(b u p:ℕ)(x:Batch)(i v t:ℕ):Prop:=
 ∃zs:List Step,Step.ordered i zs=true∧t+Step.price i v zs≤(x.l+1)*x.cap ∧
  zs.all (Step.seam row b u p x)=true
def batchTest(row:Lane18)(b u p:ℕ)(x:Batch)(j w c:ℕ):
  List (ℕ×ℕ)→ℕ→ℕ→ℕ→Bool
 | [],i,v,t=>decide (i=j∧v=w∧t=c)
 | (k,l)::ys,i,v,t=>decide (i≤l) &&
   Lane18.nodeTest row b u x.a x.w x.l x.block.scale p k l &&
   batchTest row b u p x j w c ys l (Seam18.left x.a x.w b u 1 x.l k) (t+(l-i)*v)
theorem Bill.prepend{ys:List (ℕ×ℕ)}
  (h:batchTest row b u p x j w c ys i v t=true)
  (hb:Bill row b u p x j w c):Bill row b u p x i v t:=by
 induction ys generalizing i v t with
 | nil=>
  simp only[batchTest,decide_eq_true_eq] at h
  obtain⟨rfl,rfl,rfl⟩:=h
  exact hb
 | cons y ys ih=>
  obtain⟨k,l⟩:=y
  simp only[batchTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨hi,hn⟩,hg⟩:=h
  obtain⟨zs,hz,ht,ha⟩:=ih hg
  let z:Step:=⟨l,Seam18.left x.a x.w b u 1 x.l k,k,0⟩
  have hzs:zs.isEmpty=false:=by
   cases zs with
   | nil=>simp[Step.ordered] at hz
   | cons=>rfl
  refine⟨z::zs,?_,?_,?_⟩
  · simp[Step.ordered,hzs,z,hi,hz]
  · simpa only[Step.price,z,←add_assoc] using ht
  simp[List.all_cons,ha,Step.seam,z,hn]
theorem Bill.finish(h:Bill row b u p x 0 (x.initialRank b u) 0)
  (hc:12*b*x.a<2130706433):∃steps,x.seam row b u p steps=true:=by
 obtain⟨steps,ho,ht,ha⟩:=h
 rw[zero_add] at ht
 exact⟨steps,by simp[Batch.seam,hc,ho,ht,ha]⟩
end Aster71.Swell.YClip18
end
