import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.Arc005
import Mathlib.RingTheory.Filtration
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.LinearCrop
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceFootprint
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace.Footprint
open MvPolynomial Finset Koala73.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable{E:Type} [Field E]{I:Ideal (MvPolynomial J E)}
 {S:Set Indices}{n c q m:ℕ}{u:Indices}
 {i j:J}
def sample(i j:J)(a:J→Fin c)(x y:ℕ):Indices:=
 Finsupp.equivFunOnFinite.symm (fun b=>if b=i then x else if b=j then y else (a b).val)
theorem at_slot(i j:J)(a:J→Fin c)(x y:ℕ)(b:J):
  sample i j a x y b=if b=i then x else if b=j then y else (a b).val:=rfl
def tags(S:Set Indices)(n c:ℕ):=
 (univ:Finset (J×J×(J→Fin c))).filter fun p=>
  p.1<p.2.1∧(p.2.2 p.1).val=0∧(p.2.2 p.2.1).val=0 ∧
   sample p.1 p.2.1 p.2.2 n n∈S
theorem tag{p:J×J×(J→Fin c)}:
  p∈tags S n c↔p.1<p.2.1∧(p.2.2 p.1).val=0∧(p.2.2 p.2.1).val=0 ∧
   sample p.1 p.2.1 p.2.2 n n∈S:=by simp only[tags,mem_filter,mem_univ,true_and]
def row(p: ↥(tags S n c))(x y:ℕ):Indices:=
 sample p.val.1 p.val.2.1 p.val.2.2 (c+x) (c+y)
theorem large(p: ↥(tags S n c))(x y:ℕ)(b:J):
  c≤row p x y b↔b=p.val.1∨b=p.val.2.1:=by
 rw[row,at_slot]
 split_ifs<;>omega
theorem unique(p p': ↥(tags S n c)){x y x' y':ℕ}(he:row p x y=row p' x' y'):
  p=p'∧x=x'∧y=y':=by
 have hh (b:J):b=p.val.1∨b=p.val.2.1↔b=p'.val.1∨b=p'.val.2.1:=by
  rw[←large p x y,←large p' x' y',he]
 obtain⟨hl,ha,hb,_⟩:=tag.mp p.property
 obtain⟨hl',ha',hb',_⟩:=tag.mp p'.property
 have h₀:=hh p.val.1
 have h₁:=hh p'.val.1
 have h₂:=hh p.val.2.1
 have h₃:=hh p'.val.2.1
 have ei:p.val.1=p'.val.1:=by clear * - hl hl' h₁ h₂ h₃; omega
 have ej:p.val.2.1=p'.val.2.1:=by omega
 have ht (b):=DFunLike.congr_fun he b
 simp only[row,at_slot,ei,ej] at ht
 rw[ei] at ha
 rw[ej] at hb
 refine⟨Subtype.ext (Prod.ext ei (Prod.ext ej ?_)),?_,?_⟩
 · funext b
   specialize ht b
   apply Fin.ext
   by_cases h:b=p'.val.1
   · exact h.symm ▸ (ha.trans ha'.symm)
   by_cases h':b=p'.val.2.1
   · exact h'.symm ▸ (hb.trans hb'.symm)
   simpa[h,h'] using ht
 · simpa using ht p'.val.1
 · simpa[ne_of_gt hl'] using ht p'.val.2.1
theorem degree_bound(p: ↥(tags S n c))(x y:ℕ):
  (row p x y).degree≤4*c+x+y:=by
 rw[Finsupp.degree_eq_sum]
 calc
  _≤ ∑b:J,((if b=p.val.1 then x else 0)+(if b=p.val.2.1 then y else 0)+c):=by
   refine sum_le_sum fun b _=> ?_
   rw[row,at_slot]
   split_ifs<;>omega
  _=_:=by simp[sum_add_distrib];ring
theorem many(hs:IsLowerSet S)(hn:4*c+2*q≤n):
  (tags S n c).card*(q+1)^2≤{e:Indices | e∈S∧e.degree≤n}.ncard:=by
 let f:(↥(tags S n c)×Fin (q+1)×Fin (q+1))→Indices:=fun v=>
  row v.1 v.2.1.val v.2.2.val
 have hf:Function.Injective f:=by
  rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
  obtain⟨hp,hx,hy⟩:=unique p p' (x:=x.val) (x':=x'.val) (y:=y.val) (y':=y'.val) h
  exact Prod.ext hp (Prod.ext (Fin.ext hx) (Fin.ext hy))
 have hsub:Set.range f⊆{e:Indices | e∈S∧e.degree≤n}:=by
  rintro _ ⟨⟨p,x,y⟩,rfl⟩
  refine⟨hs ?_ (tag.mp p.property).2.2.2,(degree_bound p x.val y.val).trans (by clear * - hn; omega)⟩
  intro b
  change row p x.val y.val b≤_
  rw[row,at_slot,at_slot]
  split_ifs<;>omega
 have hfin:{e:Indices | e∈S∧e.degree≤n}.Finite:=
  (Finsupp.finite_of_degree_le n).subset (fun _ h=>h.2)
 have hc:=Set.ncard_le_ncard hsub hfin
 rw[Set.ncard_range_of_injective hf] at hc
 simpa only[Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
  pow_two] using hc
theorem third_small(hs:IsLowerSet S)(hc:0<c)(hb:(tags S n c).card<c)
  (hu:u∈S)(hij:i<j)(hi:n≤u i)(hj:n≤u j)
  (k:J)(hk:k≠i)(hk':k≠j):u k<c:=by
 by_contra! h
 let a:=fun x:Fin c=>fun b:J=>if b=k then x else ⟨0,hc⟩
 have hmem (x:Fin c):(i,j,a x)∈tags S n c:=by
  refine tag.mpr ⟨hij,by simp[a,Ne.symm hk],by simp[a,Ne.symm hk'],hs ?_ hu⟩
  intro b
  change sample i j (a x) n n b≤_
  rw[at_slot]
  by_cases hx:b=k
  · subst b;simp[hk,hk',a];omega
  simp only[a,if_neg hx]
  split_ifs<;>first | exact Nat.zero_le _ | subst b;assumption
 let f:Fin c→ ↥(tags S n c):=fun x=>⟨_,hmem x⟩
 have hinj:Function.Injective f:=by
  intro x y he
  simpa[f,a] using congrArg (fun z: ↥(tags S n c)=>z.val.2.2 k) he
 have hh:=Fintype.card_le_of_injective _ hinj
 rw[Fintype.card_fin,Fintype.card_coe] at hh
 omega
end Aster71.Trace.Footprint
end
end UnitSurfaceFootprint
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceSquare
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace.Footprint
open MvPolynomial Finset Koala73.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable{E:Type} [Field E]{I:Ideal (MvPolynomial J E)}
 {S:Set Indices}{n c q m:ℕ}{u:Indices}
 {i j:J}
theorem two(hs:IsLowerSet S)(hc:0<c)(hb:(tags S n c).card<c)
  (hu:u∈S)(hij:i<j)(hi:n≤u i)(hj:n≤u j):
  ∃p: ↥(tags S n c),sample p.val.1 p.val.2.1 p.val.2.2 (u i) (u j)=u:=by
 let a (b:J):Fin c:=⟨if b=i∨b=j then 0 else u b,by
  split
  · exact hc
  · exact third_small hs hc hb hu hij hi hj b (by tauto) (by tauto)⟩
 have he:(i,j,a)∈tags S n c:=by
  refine tag.mpr ⟨hij,by simp[a],by simp[a],hs ?_ hu⟩
  intro b
  change sample i j a n n b≤u b
  rw[at_slot]
  by_cases h:b=i
  · subst b;simpa using hi
  by_cases h':b=j
  · subst b;simpa[h] using hj
  simp[a,h,h']
 refine⟨⟨_,he⟩,?_⟩
 change sample i j a (u i) (u j)=u
 ext b
 rw[at_slot]
 by_cases h:b=i
 · subst b;simp
 by_cases h':b=j
 · subst b;simp[h]
 simp[a,h,h']
def one(i:J)(a:J→Fin n)(x:ℕ):Indices:=
 Finsupp.equivFunOnFinite.symm (fun b=>if b=i then x else (a b).val)
theorem one_index(hn:0<n)(h:¬∃i j:J,i<j∧n≤u i∧n≤u j):
  ∃(i:J) (a:J→Fin n),one i a (u i)=u:=by
 have pick:∃i:J, ∀b:J,b≠i→u b<n:=by
  by_cases hh:∃i,n≤u i
  · obtain⟨i,hi⟩:=hh
    refine⟨i,fun b hb=> ?_⟩
    by_contra! h'
    rcases lt_or_gt_of_ne hb with h₁|h₁
    · exact h ⟨b,i,h₁,h',hi⟩
    exact h ⟨i,b,h₁,hi,h'⟩
  exact⟨0,fun b _=>lt_of_not_ge (fun hb=>hh ⟨b,hb⟩)⟩
 obtain⟨i,hi⟩:=pick
 let a (b:J):Fin n:=⟨if b=i then 0 else u b,by split;exact hn;exact hi b ‹_›⟩
 refine⟨i,a,?_⟩
 ext b
 change (if b=i then u i else (a b).val)=u b
 by_cases h':b=i
 · subst b;simp
 simp[a,h']
theorem range_bound{A:Type} [Fintype A](f:A→Indices):
  (Set.range f).ncard≤Fintype.card A:=by
 rw[←Set.image_univ]
 exact(Set.ncard_image_le).trans (by rw[Set.ncard_univ,Nat.card_eq_fintype_card])
theorem upper(hs:IsLowerSet S)(hc:0<c)(hn:0<n)
  (hb:(tags S n c).card<c)(m:ℕ):
  {e:Indices | e∈S∧e.degree≤ m}.ncard ≤
  (tags S n c).card*(m+1)^2+(4*n^4)*(m+1):=by
 let f:(↥(tags S n c)×Fin (m+1)×Fin (m+1))→Indices:=fun v=>
  sample v.1.val.1 v.1.val.2.1 v.1.val.2.2 v.2.1.val v.2.2.val
 let g:(J×(J→Fin n))×Fin (m+1)→Indices:=fun v=>
  one v.1.1 v.1.2 v.2.val
 have sub:{e:Indices | e∈S∧e.degree≤ m}⊆Set.range f ∪ Set.range g:=by
  intro e he
  let x (b:J):Fin (m+1):=⟨e b,Nat.lt_succ_of_le ((Finsupp.le_degree b e).trans he.2)⟩
  by_cases h:∃i j:J,i<j∧n≤e i∧n≤e j
  · obtain⟨i,j,hij,hi,hj⟩:=h
    obtain⟨p,hp⟩:=two hs hc hb he.1 hij hi hj
    exact Or.inl ⟨(p,x i,x j),hp⟩
  obtain⟨i,a,ha⟩:=one_index hn h
  exact Or.inr ⟨((i,a),x i),ha⟩
 refine(Set.ncard_le_ncard sub ((Set.finite_range f).union (Set.finite_range g))).trans ?_
 refine(Set.ncard_union_le _ _).trans ((Nat.add_le_add (range_bound f) (range_bound g)).trans ?_)
 simp[Fintype.card_fun,pow_two]
theorem floor(hd:dim I=2)(hc:0<c)(hn:0<n)
  (ha:2*((c:ℚ)-1)<affineDegree I):
  c≤(tags (MonomialOrder.degLex.standardExponents I) n c).card:=by
 let S:=MonomialOrder.degLex.standardExponents I
 let a:=(tags S n c).card
 by_contra! hb
 have hd':(affineHilbertPolynomial I).natDegree=2:=hd
 have hu:(affineHilbertPolynomial I).coeff 2≤a:=by
  apply Pole.coeff_quad_le hd'.le (b:=2*a+(4:ℚ)*n^4) (c:=a+(4:ℚ)*n^4)
  filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
  rw[hm,affineHilbertFunction_eq_standard_count]
  have h:=upper (MonomialOrder.degLex.isLowerSet_standardExponents I) hc hn hb m
  refine(Nat.cast_le.mpr h).trans (le_of_eq ?_)
  dsimp only[a,S]
  push_cast
  ring
 have hv:(a:ℚ)+1≤c:=by exact_mod_cast (show a+1≤c from hb)
 rw[affineDegree,Polynomial.leadingCoeff,hd'] at ha
 norm_num[Nat.factorial] at ha
 linarith only [hu,hv,ha]
/-- For a tuple below a fixed upper bound one can prescribe any smaller total. -/
theorem nhX5(a:J→Fin c)(s:Finset J)(t:ℕ)
  (ht:t≤ ∑i∈s,(a i).val):
  ∃b:J→Fin c,(∀i,(b i).val≤(a i).val)∧(∑i∈s,(b i).val)=t:=by
 induction s using Finset.induction_on generalizing t with
 | empty=>
  simp only[sum_empty] at ht
  exact⟨a,fun _=>le_rfl,by rw[sum_empty];omega⟩
 | @insert i s hi ih=>
  rw[sum_insert hi] at ht
  obtain⟨b,hb,he⟩:=ih (t-(a i).val) (by omega)
  let m:Fin c:=⟨min t (a i).val,lt_of_le_of_lt (min_le_right ..) (a i).isLt⟩
  refine⟨Function.update b i m,?_,?_⟩
  · intro j
    by_cases h:j=i
    · subst j
      rw[Function.update_self]
      exact min_le_right ..
    rw[Function.update_of_ne h]
    exact hb j
  have hsum:(∑j∈s,(Function.update b i m j).val)= ∑j∈s,(b j).val:=by
   apply sum_congr rfl
   intro j hj
   rw[Function.update_of_ne (show j≠i by intro e;exact hi (e ▸ hj))]
  rw[sum_insert hi,Function.update_self,hsum,he]
  change min t (a i).val+(t-(a i).val)=t
  clear * - he hsum; omega
def na64(S:Set Indices)(n c:ℕ):=
 (tags S n c).filter fun p=>(∑i:J,(p.2.2 i).val)<c
/-- Downward closure supplies c different tags of total transverse degree below c. -/
theorem no0f(hs:IsLowerSet S)(hfloor:c≤(tags S n c).card):
  c≤(na64 S n c).card:=by
 by_cases h:∀p∈tags S n c,(∑i:J,(p.2.2 i).val)<c
 · simpa only[na64,filter_true_of_mem h] using hfloor
 push Not at h
 obtain⟨p,hp,hl⟩:=h
 obtain⟨hij,h₁,h₂,hmem⟩:=tag.mp hp
 let score:=fun p:J×J×(J→Fin c)=> ∑i:J,(p.2.2 i).val
 have hsub:range c⊆(na64 S n c).image score:=by
  intro t ht
  have ht':=mem_range.mp ht
  obtain⟨b,hb,hbt⟩:=nhX5 p.2.2 univ t (ht'.le.trans hl)
  refine mem_image.mpr ⟨⟨p.1,p.2.1,b⟩,mem_filter.mpr ⟨?_,hbt.le.trans_lt ht'⟩,hbt⟩
  · refine tag.mpr ⟨hij,?_,?_,hs ?_ hmem⟩
    · exact Nat.eq_zero_of_le_zero ((hb p.1).trans h₁.le)
    · exact Nat.eq_zero_of_le_zero ((hb p.2.1).trans h₂.le)
    intro i
    change sample p.1 p.2.1 b n n i≤ sample p.1 p.2.1 p.2.2 n n i
    rw[at_slot,at_slot]
    split_ifs<;>first | exact le_rfl | exact hb i
 simpa only[card_range] using (card_le_card hsub).trans card_image_le
abbrev na1S(p: ↥(na64 S n c)): ↥(tags S n c):=
 ⟨p.val,(mem_filter.mp p.property).1⟩
theorem no0g(p: ↥(na64 S n c))(x y:ℕ):
  (row (na1S p) x y).degree≤3*c+x+y:=by
 rw[Finsupp.degree_eq_sum]
 have h:=(mem_filter.mp p.property).2
 calc
  _≤ ∑b:J,((if b=p.val.1 then c+x else 0)+(if b=p.val.2.1 then c+y else 0)+(p.val.2.2 b).val):=by
   refine sum_le_sum fun b _=> ?_
   change sample p.val.1 p.val.2.1 p.val.2.2 (c+x) (c+y) b≤_
   rw[at_slot]
   split_ifs<;>omega
  _≤_:=by
   simp only[sum_add_distrib]
   simp
   omega
/-- Fold the square into two labelled copies of the triangle. Retaining
the label makes this an injection even along the boundary. -/
theorem triangle(hs:IsLowerSet S)(hn:3*c+q≤n):
  (na64 S n c).card*(q+1)^2≤2*{e:Indices | e∈S∧e.degree≤n}.ncard:=by
 let f:(↥(na64 S n c)×Fin (q+1)×Fin (q+1))→Bool×Indices:=fun v=>
  if v.2.1.val+v.2.2.val≤q then (true,row (na1S v.1) v.2.1.val v.2.2.val)
  else (false,row (na1S v.1) (q-v.2.1.val) (q-v.2.2.val))
 have hf:Function.Injective f:=by
  rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
  simp only[f] at h
  split_ifs at h<;>simp only[Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
   true_and,false_and] at h
  · obtain⟨hp,hx,hy⟩:=unique (na1S p) (na1S p') h
    exact Prod.ext (Subtype.ext (congrArg (fun z: ↥(tags S n c)=>z.val) hp)) (Prod.ext (Fin.ext hx) (Fin.ext hy))
  obtain⟨hp,hx,hy⟩:=unique (na1S p) (na1S p') h
  exact Prod.ext (Subtype.ext (congrArg (fun z: ↥(tags S n c)=>z.val) hp)) (Prod.ext (Fin.ext (show x.val=x'.val by omega)) (Fin.ext (show y.val=y'.val by clear * - hy; omega)))
 have good (p: ↥(na64 S n c)) (x y:ℕ) (h:x+y≤q):
   row (na1S p) x y∈S∧(row (na1S p) x y).degree≤n:=by
  refine⟨hs ?_ (tag.mp (na1S p).property).2.2.2,(no0g p x y).trans (by omega)⟩
  intro b
  change row (na1S p) x y b≤_
  rw[row,at_slot,at_slot]
  split_ifs<;>omega
 have hsub:Set.range f⊆(Set.univ:Set Bool) ×ˢ {e:Indices | e∈S∧e.degree≤n}:=by
  rintro _ ⟨⟨p,x,y⟩,rfl⟩
  simp only[f]
  split
  · exact⟨Set.mem_univ _,good _ _ _ (by omega)⟩
  exact⟨Set.mem_univ _,good _ _ _ (by omega)⟩
 have hfin:{e:Indices | e∈S∧e.degree≤n}.Finite:=
  (Finsupp.finite_of_degree_le n).subset (fun _ h=>h.2)
 have hc:=Set.ncard_le_ncard hsub (Set.finite_univ.prod hfin)
 rw[Set.ncard_range_of_injective hf,Set.ncard_prod,Set.ncard_univ] at hc
 simpa only[Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_prod,
  Fintype.card_fin,Fintype.card_coe,pow_two] using hc
theorem lower(hd:dim I=2)(hc:0<c)(hn:3*c+q≤n)
  (ha:2*((c:ℚ)-1)<affineDegree I):
  c*(q+1)^2≤2*affineHilbertFunction I n:=by
 rw[affineHilbertFunction_eq_standard_count]
 exact(Nat.mul_le_mul_right _ (no0f (MonomialOrder.degLex.isLowerSet_standardExponents I) (floor hd hc (by omega:0<n) ha))).trans
  (triangle (MonomialOrder.degLex.isLowerSet_standardExponents I) hn)
end Aster71.Trace.Footprint
end
end UnitSurfaceSquare
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adjusted 71.18 square window to support s up to 630 at v at least 76. -/
section UnitSurfaceTight
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem shrink_four{n:ℕ}(h:I≤P)
  (hc:affineHilbertFunction P n<affineHilbertFunction I n):
  ∃g:MvPolynomial (Fin 4) E,g∈P∧g∉I∧g.totalDegree≤n:=by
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
theorem square_window{a b:ℚ}(ha:0<a)(ha':a≤170640)
  (hb:40000≤b)(hv:62≤v)
  (ht:(b≤89000*a∧76≤v)∨(a≤148500∧b≤76600*a)):
  ∃n c q k j:ℕ,3*n≤k*(min 76 v)∧k+j≤37500∧0<c∧3*c+q≤n ∧
   2*((c:ℚ)-1)<a∧(n:ℚ)*a<j*b∧2*((n:ℚ)*b+1)<c*((q:ℚ)+1)^2:=by
 let m:= ⌈a/2⌉₊
 have hm:a/2≤(m:ℚ):=Nat.le_ceil _
 have hx:2*((m:ℚ)-1)<a:=by
  have:=Nat.ceil_lt_add_one (by positivity:0≤a/2)
  change (m:ℚ)<_ at this
  linarith only [this]
 have hu:0< m:=Nat.ceil_pos.mpr (by positivity)
 have hl:m≤85320:=Nat.ceil_le.mpr (by push_cast;linarith only [ha'])
 by_cases hhi:1000*a≤b
 · rcases ht with ⟨hh,hv'⟩|⟨hh,hb'⟩
   · refine⟨900000,m,644000,36300,1000,by clear * - hv'; omega,by decide,hu,by omega,hx,?_,?_⟩
     · push_cast;linarith only [hb,hhi]
     push_cast;linarith only [ha,hb,hm,hh]
   · have hl₁:m≤74250:=Nat.ceil_le.mpr (by push_cast;linarith only [hh])
     refine⟨750000,m,501000,36300,1000,by omega,by decide,hu,by omega,hx,?_,?_⟩
     · push_cast;linarith only [hb,hhi]
     push_cast;linarith only [ha,hb,hm,hb']
 let t:=min 10000 ⌊1475*b/a⌋₊
 have ht:t≤10000:=min_le_left _ _
 have hta:(t:ℚ)*a≤1475*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith only [hb]);positivity)))
 have hlo:345≤(t:ℚ):=by
  have hh:(345:ℚ)≤1475*b/a:=(le_div_iff₀ ha).mpr (by linarith only [ha',hb])
  exact_mod_cast (le_min (by decide:345≤10000) (Nat.le_floor hh))
 have hm':b+1<2*(t:ℚ)*m∧b+1<2*(t:ℚ)*t:=by
  have hh₀:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 10000 ⌊1475*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=10000:=by rw[show t=10000 from min_eq_left hh];norm_num
    rw[he] at hh₀ ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (1475*b/a))
  rw[show ⌊1475*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 have ht':345≤t:=by exact_mod_cast hlo
 refine⟨18*t,min m t,12*t,10800,26700,by omega,by decide,by omega,by clear * - hu hl ht ht'; omega,?_,?_,?_⟩
 · have hh:(↑(min m t):ℚ)≤ m:=Nat.cast_le.mpr (min_le_left m t)
   linarith only [hx,hh]
 · push_cast;linarith only [hb,hta]
 have hc:b+1<2*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 have h₁:=mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith only [hlo])
 have h₂:(0:ℚ)≤(min m t:ℕ):=Nat.cast_nonneg _
 have h₃:(0:ℚ)≤(t:ℚ)*(min m t:ℕ):=by positivity
 have h₄:(0:ℚ)≤(t:ℚ)^2*(min m t:ℕ):=by positivity
 linarith only[hlo,h₁,h₂,h₃,h₄]
theorem square_tangent[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)
  (ha:affineDegree I≤170640)
  (hz:40000≤affineDegree P)(hx:(affineDegree P≤89000*affineDegree I∧76≤v) ∨
   (affineDegree I≤148500∧affineDegree P≤76600*affineDegree I))
  (hs:76≤ s)(hv:62≤v)(hf:37500≤r):Tangent D P:=by
 obtain⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩:=
  square_window (affineDegree_pos hi.ne_top) ha hz hv hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1<(affineHilbertFunction I n:ℚ):=by
  have hh:(c:ℚ)*((q:ℚ)+1)^2≤2*(affineHilbertFunction I n:ℚ):=by
   exact_mod_cast Footprint.lower hd hc' hn' hm
  linarith only[hspace,hh]
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 obtain⟨L,hg,hg',hdg⟩:=shrink_four hip (Nat.cast_lt.mp (hsmall.trans_lt hlarge))
 have hcost:Tariff B s v L k:=by
  have hk:3*n≤k*s:=hn.trans (Nat.mul_le_mul_left k (by clear * - hs hv; omega))
  have hk':3*n≤k*v:=hn.trans (Nat.mul_le_mul_left k (by omega))
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by clear * - hdg hk; omega)
  rw[h.speeds.second]
  exact(weight_ordinary (k:=3) (fun i:Fin 4=>show i.val≤3 by omega) L).mono (by clear * - hdg hk'; omega)
 have hh:Still D P j₁ L:=h.still hcost (t:=1) (by decide) (by clear * - hf hkj; omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht hg' hh (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg)
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end UnitSurfaceTight
end
section

end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F:Type} [Field E] [Field F] {d:Derivation ℤ E E} {δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F} {M N:Motion E Coord}
 {T:Finset K} {f:Family} {ι:K →+* E} {u:E}
 {j:K→ Coord→E} {B:Box Coord}
 {s v l n y:ℕ} {a:ℚ} {P Q:Ideal (MvPolynomial Coord E)}
open Polynomial in
theorem Orbit.mid_check_iff (h:Orbit φ M d δ) (g:Orbit φ N d δ) (hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0) (b:f.MidBasis) (ι:K →+* E) (u:E)
  (hy:b.d≤y) (hn:2*y≤n):
  φ (M.mid_check d b ι u n y)=0↔φ (N.mid_check d b ι u n y)=0:=by
 have hh (L₁:Motion E Coord) (hz:Orbit φ L₁ d δ):
   Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
    ((translate ι u b.P).map (baseMap φ) -
     (translate ι u b.Q).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n)
    ((translate ι u b.R).map (baseMap φ) -
     (translate ι u b.S).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n) n:=
  ⟨hz.denom,defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
   defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
 have he:y+b.d+(y-b.d)≤n:=by clear * - hy hn; omega
 unfold Motion.mid_check
 rw[(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]
theorem Parallel.coupled_check (h:Parallel d P M N) (hp:Q.IsPrime) (hle:P≤Q)
  (hm:M.D∉Q) (hn:N.D∉Q) (ht:Tangent (M.differential d) Q)
  (hM:M.differential d M.D-M.D*M.R∈P) (hN:Normal d N) (hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0) (b:f.MidBasis) (ι:K →+* E) (u:E)
  (hy:b.d≤y) (hlen:2*y≤n):
  M.mid_check d b ι u n y∈Q↔N.mid_check d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh ht hm' (by
  have he:=RingHom.mem_ker.mp (hle hM)
  rwa[map_sub,map_mul,sub_eq_zero] at he)
 have he (A:MvPolynomial Coord E):φ (N.differential d A)=φ N.D*δ (φ A):=by
  have h₀:=RingHom.mem_ker.mp (hle (h A))
  rw[map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
  exact mul_left_cancel₀ hm' h₀.symm
 have hn':φ N.D≠0:=hn
 have hg:Orbit φ N d δ:=by
  refine⟨he,hn',mul_left_cancel₀ hn' ?_⟩
  rw[←he,show N.differential d N.D=N.D*N.R from hN,map_mul]
 exact hδ.mid_check_iff hg hv hc b ι u hy hlen
end Aster71
end
section CoupledOrbitRank
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable [Algebra k F] [Infinite E]
theorem MidReconstruction.coupled_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s) (hw:∀j,j≠0→1≤W j) (hs:0<s)
  (hR:R∈RingHom.ker φ) (hR':ShortEq k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((scalarMotion d R).differential d)
   ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by clear * - hn hn'; omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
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
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]
end Aster71
end
end CoupledOrbitRank
section UnitQuinticTangent
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem graph_tangent_small [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:76≤ s) (hv:62≤v) (hf:37500≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.excess
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
   exact_mod_cast hl
  exact load_unit h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
   have hd:=h.impose hc hf' (k:=5500) (n:=2) (by omega) (by clear * - hv hfd; omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
theorem Trace.graph_long [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 37500)
  {i:Coord} (hjet:JetData f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.surface≤75521)
  (hs:76≤ s) (hv:62≤v₀) (hs':s≤630) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤170640) (extra:v₀<76→s≤547∧affineDegree G≤148500) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤316)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G)
  (hstill:Still (M.differential d) D (540*(r.x-18875)) (M.mid_check d b ι u n r.x)):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 change b.d≤18875 at hb
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 change r.wt b.d<r.surface*(r.x-18875) at hc'
 generalize hδ:(18875:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;clear * - hx hx' hδ; omega
 have hlen:540*t<2130706433:=by unfold t;clear * - hx hx' hδ; omega
 have hw:r.wt b.d≤75521*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.graph_tangent_small hc hz hs hv (by decide) (by omega) hjet.values
 let budget:ℕ:=if 76≤v₀ then 89000 else 76600
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.square_tangent hc hp hd hle ht hgd
    (le_of_not_ge hz) (by
     unfold budget at hmid
     split at hmid
     · exact Or.inl ⟨by simpa using hmid,by omega⟩
     exact Or.inr ⟨(extra (by omega)).2,by simpa using hmid⟩) hs hv (by decide)
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤540*t*budget:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  by_cases h:76≤v₀
  · rw[show budget=89000 by simp[budget,h]]
    exact(total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by clear * - ht' hlen; omega))
  rw[show budget=76600 by simp[budget,h]]
  exact(total_of_cap hh).trans ((Nat.mul_le_mul hw (extra (by omega)).1).trans (by clear * - ht' hlen; omega))
 calc
  _≤((540*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((540*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem Trace.graph_closed (h:Trace B₀ D T j₀ l s v₀ 37500)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D) (hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T 285)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:0<v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤37500 from
   (Nat.mul_le_mul_right l ht).trans (by clear * - hl h3 hl'; omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by clear * - hl hl' hw; omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by clear * - hl hl' hw; omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
/-- A prime below D containing every short relation must contain U if
it is a factor of a separable short relation R and U lies in D. -/
theorem nbe4 {I:Ideal (MvPolynomial Coord E)} (hI:I.IsPrime) (hi:I≤D)
  (hgen:∀F∈D,ShortEq k F→F∈I)
  (hu:U∈D) (hr:R∈D) (hp:pderiv 3 R∉D) (hs:ShortEq k R)
  (h:ShortEq k U∨U∣R):U∈I:=by
 rcases h with h|⟨g,hg⟩
 · exact hgen _ hu h
 have hm:=hgen _ hr hs
 rw[hg] at hm hp
 apply(hI.mem_or_mem hm).resolve_right
 intro he
 apply hp
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact D.add_mem (Ideal.mul_mem_right _ _ hu) (Ideal.mul_mem_right _ _ (hi he))
theorem Trace.graph_absurd [CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀) (hι:ι=(lifted E).comp κ₀) (hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hmax:r.surface≤75521) (hl:l≤22000) (h3:3∣l) (ha:l*v₀≤B₀.a)
  (hs:76≤ s) (hv:62≤v₀) (hs':s≤630)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤170640) (extra:v₀<76→s≤547∧affineDegree G≤148500)
  {M:Motion E Coord} (h₀:M.value=0)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hM:Normal d M) (hcros:Parallel d G M (scalarMotion d R))
  (hsp:(scalarMotion d R).Small B₀.T 285)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤316)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U}) (hV':V∈G)
  (hRk:ShortEq k R) (hUk:ShortEq k U∨U∣R) (hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((scalarMotion d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D) (h:Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500)
  (hnc:M.mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hstill:Still (M.differential d) D (540*(r.x-18875))
   (M.mid_check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.excess
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hmD:M.D∉D:=fun h'=>(hm y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ h')
 have hsD:(scalarMotion d R).D∉D:=fun h'=>(hreg' y hy).unit (by rw[←aeval_eq_eval];exact hz _ h')
 obtain⟨hc,hc'⟩:=h.graph_long hj h₀ (fun z hz=>hm z (hY hz)) h₁ h₂ hr (by clear * - hn; omega) hmax hs hv hs' hl hp hd hgd extra hle
  ht hU hU' hU'' hdeg hR hR' hnc hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 have htD:=hcros.tangent h.prime hle hmD hc'
 obtain⟨hb₀,hx,_⟩:=hr.bounds
 have hcD:=(hcros.coupled_check h.prime hle hmD hsD hc' (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (Aster71.scalar_rate d R)
  (show M.value=(scalarMotion d R).value from h₀)
  hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
 refine h.graph_closed hj (hle hR) hrd hreg' hsp htD hcD
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=nbe4 hjp hjd hgen (hle hU') (hle hR) hrd hRk hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by clear * - hjdim hdim'; omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end Aster71
end
/- Tangency at the lower surface threshold for the derivative graph. A
   degree-210 split lets us use 10000 derivative steps on both branches. -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {R:MvPolynomial Coord E} {c:ℚ} {m:ℕ}
variable {H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Heavy.graph_scalar_tangent [CharP E p] [Infinite E]
  (h:Heavy B P T j s v l c m) (hs:Speeds B l s v) (hc:Controlled B D T j s v)
  (hp:10000<p) (hr:18000≤ m)
  (hH:H∈P) (hH':pderiv 3 H∉P) (hb:H.totalDegree≤316)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤540∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=h.impose hs hc (F:=H) (n:=10000)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤210
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤210:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by clear * - hr hl; omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤316:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤540:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem Heavy.graph_implies_tangent [CharP E p] [Infinite E]
  (h:Heavy B P T j s v l c m) (hs:Speeds B l s v) (hp:10000<p)
  (hr:18000≤ m)
  {M:Motion E Coord} (hQ:Law Q 3 b w)
  (h₁:M.Small B.S s) (h₂:M.Small B.T v) (hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P) (hH':pderiv 3 Q∉P) (bmax:b≤316)
  (hR:R∈P) (hR':Prime R) (hR'':R.totalDegree≤316)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤540 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.graph_scalar_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
  (hQ.ordinary.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
end
/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 18000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCut of JetData.graph_reduced.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {Z₀:MvPolynomial Coord (Polynomial k)} {w₀ h₀:ℕ}
end Aster71
end
section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+* F} {c:ℚ} {m:ℕ}
structure GraphStable (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:MidRate) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) 18000
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 285
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
theorem GraphStable.reconstruct (h:GraphStable P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:(2:ℚ)≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.bounds.2.2.2.1
  exact_mod_cast (show 2*l≤r.c+1 by clear * - ht hl' this; omega)
 have h₂:(1:ℚ)/2≤(18000:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have h₃:(l:ℚ)≤22000:=by exact_mod_cast ht
  linarith only [h₃]
 have hm:=h.heavy.moving (show(1:ℚ)≤_ from le_trans (by norm_num:(1:ℚ)≤2*(1/2))
  (mul_le_mul h₁ h₂ (by norm_num) (by positivity))) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end GraphGuardProof
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem graph_scale_price (c r l q v:ℕ) (L C₀:ℚ)
  (hc:95000≤c) (hr:18000≤r) (hl:0<l)
  (hs:l=3*q) (hv:0<v) (hp:0<L) (he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(18000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*18000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem GraphStable.closed (h:GraphStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:18000≤18000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by clear * - hl h3 hc; omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*(285:ℚ)*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hv':(62:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only[hp,hv'])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by clear * - hl hl' hq; omega
 apply graph_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by clear * - hl hl' hq; omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
end
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem graph_separate [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v) (hs:76≤ s) (hmax:s≤630) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:188≤ s) (hb':b≤316) (hw:w≤145) (hwv:62≤v)
  (mode:(2*(b-1)≤ s∧2*(w-3)+1≤v)∨(315≤ s∧141≤v))
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:WeightCap Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,Tariff B s v L 161 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤235 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 161:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤78 by clear * - h₂; omega)
    clear * - hs hmax hsv hb hb' hw mode h₁ this; omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤78 by omega)
    clear * - hs hmax hv hsv hb hw mode h₁ this; omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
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
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤161*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by clear * - hs hmax hb hd'; omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by clear * - hd' hj; omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by clear * - hw' hk; omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end UnitQuinticTangent
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- The polynomial footprint and curve window are adapted from espitau #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17SurfaceSquareGroup. -/
section UnitOrchardSquare
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem nB6E{a b:ℚ}(ha:0<a)(ha':a≤180900)
  (hb:40000≤b)(hv:165≤v)
  (ht:b≤160000*a):
  ∃n c q k j:ℕ,3*n≤k*(min 165 v)∧k+j≤25200∧0<c∧3*c+q≤n ∧
   2*((c:ℚ)-1)<a∧(n:ℚ)*a<j*b∧2*((n:ℚ)*b+1)<c*((q:ℚ)+1)^2:=by
 let m:= ⌈a/2⌉₊
 have hm:a/2≤(m:ℚ):=Nat.le_ceil _
 have hx:2*((m:ℚ)-1)<a:=by
  have:=Nat.ceil_lt_add_one (by positivity:0≤a/2)
  change (m:ℚ)<_ at this
  linarith only [this]
 have hu:0< m:=Nat.ceil_pos.mpr (by positivity)
 have hl:m≤90450:=Nat.ceil_le.mpr (by push_cast;linarith only [ha'])
 by_cases hhi:1000*a≤b
 · refine⟨1170000,m,895000,21500,1200,by clear * - hv; omega,by decide,hu,by omega,hx,?_,?_⟩
   · push_cast;linarith only [hb,hhi]
   push_cast;linarith only [ha,hb,ht,hm]
 let t:=min 10000 ⌊835*b/a⌋₊
 have ht:t≤10000:=min_le_left _ _
 have hta:(t:ℚ)*a≤835*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith only [hb]);positivity)))
 have hlo:180≤(t:ℚ):=by
  have hh:(180:ℚ)≤835*b/a:=(le_div_iff₀ ha).mpr (by linarith only [ha',hb])
  exact_mod_cast (le_min (by decide:180≤10000) (Nat.le_floor hh))
 have hm':b+1<2*(t:ℚ)*m∧b+1<2*(t:ℚ)*t:=by
  have hh₀:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 10000 ⌊835*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=10000:=by rw[show t=10000 from min_eq_left hh];norm_num
    rw[he] at hh₀ ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (835*b/a))
  rw[show ⌊835*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 have ht':180≤t:=by exact_mod_cast hlo
 refine⟨18*t,min m t,12*t,3400,15200,by omega,by decide,by omega,by clear * - hu hl ht ht'; omega,?_,?_,?_⟩
 · have hh:(↑(min m t):ℚ)≤ m:=Nat.cast_le.mpr (min_le_left m t)
   linarith only [hx,hh]
 · push_cast;linarith only [hb,hta]
 have hc:b+1<2*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 have h₁:=mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith only [hlo])
 have h₂:(0:ℚ)≤(min m t:ℕ):=Nat.cast_nonneg _
 have h₃:(0:ℚ)≤(t:ℚ)*(min m t:ℕ):=by positivity
 have h₄:(0:ℚ)≤(t:ℚ)^2*(min m t:ℕ):=by positivity
 linarith only[hlo,h₁,h₂,h₃,h₄]
theorem nep7[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)
  (ha:affineDegree I≤180900)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤160000*affineDegree I)
  (hs:165≤ s)(hv:165≤v)(hf:25200≤r):Tangent D P:=by
 obtain⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩:=
  nB6E (affineDegree_pos hi.ne_top) ha hz hv hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1<(affineHilbertFunction I n:ℚ):=by
  have hh:(c:ℚ)*((q:ℚ)+1)^2≤2*(affineHilbertFunction I n:ℚ):=by
   exact_mod_cast Footprint.lower hd hc' hn' hm
  linarith only[hspace,hh]
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 obtain⟨L,hg,hg',hdg⟩:=shrink_four hip (Nat.cast_lt.mp (hsmall.trans_lt hlarge))
 have hcost:Tariff B s v L k:=by
  have hk:3*n≤k*s:=hn.trans (Nat.mul_le_mul_left k (by omega))
  have hk':3*n≤k*v:=hn.trans (Nat.mul_le_mul_left k (by omega))
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  exact(weight_ordinary (k:=3) (fun i:Fin 4=>show i.val≤3 by omega) L).mono (by omega)
 have hh:Still D P j₁ L:=h.still hcost (t:=1) (by decide) (by clear * - hf hkj; omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht hg' hh (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg)
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end UnitOrchardSquare
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
theorem Trace.nna3 [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 37500)
  {i:Coord} (hjet:JetData f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.surface≤75521)
  (hs:350≤ s) (hv:165≤v₀) (hs':s≤600) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤180900) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤335)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G)
  (hstill:Still (M.differential d) D (540*(r.x-18875)) (M.mid_check d b ι u n r.x)):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 change b.d≤18875 at hb
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 change r.wt b.d<r.surface*(r.x-18875) at hc'
 generalize hδ:(18875:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:540*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75521*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.graph_tangent_small hc hz (by omega) (by omega) (by decide) (by omega) hjet.values
 let budget:ℕ:=160000
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.nep7 hc hp hd hle ht hgd (le_of_not_ge hz) (by simpa[budget] using hmid)
    (by omega) (by omega) (by decide)
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤540*t*budget:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  unfold budget
  exact(total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by clear * - ht' hlen; omega))
 calc
  _≤((540*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((540*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem Trace.nc9h (h:Trace B₀ D T j₀ l s v₀ 37500)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D) (hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T 285)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:0<v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤37500 from
   (Nat.mul_le_mul_right l ht).trans (by clear * - hl h3 hl'; omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
theorem Trace.nm97 [CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀) (hι:ι=(lifted E).comp κ₀) (hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hmax:r.surface≤75521) (hl:l≤22000) (h3:3∣l) (ha:l*v₀≤B₀.a)
  (hs:350≤ s) (hv:165≤v₀) (hs':s≤600)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤180900)
  {M:Motion E Coord} (h₀:M.value=0)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hM:Normal d M) (hcros:Parallel d G M (scalarMotion d R))
  (hsp:(scalarMotion d R).Small B₀.T 285)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤335)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U}) (hV':V∈G)
  (hRk:ShortEq k R) (hUk:ShortEq k U∨U∣R) (hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((scalarMotion d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D) (h:Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500)
  (hnc:M.mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hstill:Still (M.differential d) D (540*(r.x-18875))
   (M.mid_check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.excess
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hmD:M.D∉D:=fun h'=>(hm y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ h')
 have hsD:(scalarMotion d R).D∉D:=fun h'=>(hreg' y hy).unit (by rw[←aeval_eq_eval];exact hz _ h')
 obtain⟨hc,hc'⟩:=h.nna3 hj h₀ (fun z hz=>hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hnc hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 have htD:=hcros.tangent h.prime hle hmD hc'
 obtain⟨hb₀,hx,_⟩:=hr.bounds
 have hcD:=(hcros.coupled_check h.prime hle hmD hsD hc' (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (Aster71.scalar_rate d R)
  (show M.value=(scalarMotion d R).value from h₀)
  hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
 refine h.nc9h hj (hle hR) hrd hreg' hsp htD hcD
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=nbe4 hjp hjd hgen (hle hU') (hle hR) hrd hRk hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {R:MvPolynomial Coord E} {c:ℚ} {m:ℕ}
variable {H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem Heavy.nnb2 [CharP E p] [Infinite E]
  (h:Heavy B P T j s v l c m) (hs:Speeds B l s v) (hc:Controlled B D T j s v)
  (hp:10000<p) (hr:18000≤ m)
  (hH:H∈P) (hH':pderiv 3 H∉P) (hb:H.totalDegree≤335)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤540∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=h.impose hs hc (F:=H) (n:=10000)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz H hH) (by clear * - hr hb; omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤210
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤210:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤335:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤540:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem Heavy.nna1 [CharP E p] [Infinite E]
  (h:Heavy B P T j s v l c m) (hs:Speeds B l s v) (hp:10000<p)
  (hr:18000≤ m)
  {M:Motion E Coord} (hQ:Law Q 3 b w)
  (h₁:M.Small B.S s) (h₂:M.Small B.T v) (hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P) (hH':pderiv 3 Q∉P) (bmax:b≤335)
  (hR:R∈P) (hR':Prime R) (hR'':R.totalDegree≤335)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤540 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.nnb2 hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
  (hQ.ordinary.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end
end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {Z₀:MvPolynomial Coord (Polynomial k)} {w₀ h₀:ℕ}
end Aster71
end
section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+* F} {c:ℚ} {m:ℕ}
structure GraphStable335 (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:MidRate) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) 18000
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 285
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
theorem GraphStable335.reconstruct (h:GraphStable335 P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:(2:ℚ)≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.bounds.2.2.2.1
  exact_mod_cast (show 2*l≤r.c+1 by omega)
 have h₂:(1:ℚ)/2≤(18000:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have h₃:(l:ℚ)≤22000:=by exact_mod_cast ht
  linarith only [h₃]
 have hm:=h.heavy.moving (show(1:ℚ)≤_ from le_trans (by norm_num:(1:ℚ)≤2*(1/2))
  (mul_le_mul h₁ h₂ (by norm_num) (by positivity))) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end GraphGuardProof
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
theorem GraphStable335.closed (h:GraphStable335 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:18000≤18000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*(285:ℚ)*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hv':(62:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only[hp,hv'])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply graph_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem nnb6 [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v) (hs:76≤ s) (hmax:s≤600) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:350≤ s) (hb':b≤335) (hw:w≤145) (hwv:165≤v)
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:WeightCap Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,Tariff B s v L 161 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤235 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 161:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤78 by omega)
    clear * - hs hmax hb hb' hw h₁ this; omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤78 by omega)
    clear * - hs hmax hsv hb hw hwv h₁ this; omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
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
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤161*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by clear * - hs hmax hb hd'; omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end
section
/-! A direct local length bound on a smooth hypersurface in affine four-space.
The three lower coordinates give a basis of each truncated local ring. At a
point where an ideal J has order k, multiplying this basis by an element of
order k gives independent classes in J modulo the t-th point-ideal power
times J. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
local notation "A₄" => MvPolynomial (Fin 4) E
local notation "A₃" => MvPolynomial (Fin 3) E
variable{R f g:MvPolynomial (Fin 4) E}{x:Fin 4→E}{P J:Ideal (MvPolynomial (Fin 4) E)}{n k t:ℕ}
namespace Smooth18
/-- The filtration on the local ring, written before taking the quotient. -/
def jet(P:Ideal A₄)(x:Fin 4→E)(n:ℕ):Ideal A₄:=P⊔thick x n
theorem jet_anti(P:Ideal A₄)(x:Fin 4→E){a b:ℕ}(h:a≤b):
  jet P x b≤jet P x a:=sup_le_sup_left (thick_anti x h) _
theorem jet_mul_le(P:Ideal A₄)(x:Fin 4→E)(a b:ℕ):
  jet P x a*jet P x b≤jet P x (a+b):=by
 unfold jet
 rw[Ideal.sup_mul,Ideal.mul_sup (thick x a)]
 refine sup_le (Ideal.mul_le_left.trans le_sup_left)
  (sup_le (Ideal.mul_le_right.trans le_sup_left) ?_)
 exact(Ideal.mul_le.mpr fun _ hf _ hg=>thick_mul hf hg).trans le_sup_right
def param(x:Fin 4→E):A₃ →ₐ[E] A₄:=aeval fun i=>offset x i.castSucc
theorem mul_offset{p:A₃}(i:Fin 3)(h:f-param x p∈jet P x n):
  offset x i.castSucc*f-param x (MvPolynomial.X i*p)∈jet P x (n+1):=by
 rw[map_mul,show param x (MvPolynomial.X i)= offset x i.castSucc by simp[param],
  ←mul_sub,add_comm n 1]
 exact jet_mul_le P x 1 n (Ideal.mul_mem_mul (Ideal.mem_sup_right (offset_mem _ _)) h)
/-- A polynomial of degree at most n represents each n-jet. -/
theorem represent(hx:x∈zeroLocus (k:=E) E P) (hR:R∈P)
  (hs:eval x (pderiv 3 R)≠0)(n:ℕ)(f:A₄):
  ∃p:A₃,p.totalDegree≤n∧f-param x p∈jet P x (n+1):=by
 induction n generalizing f with
 | zero=>
  refine⟨C (eval x f),by simp,Ideal.mem_sup_right ?_⟩
  rw[thick_one]
  simp[param,aeval_eq_eval]
 | succ n ih=>
  let D:=thick x 1
  let B:=Ideal.span {offset x 0}⊔Ideal.span {offset x 1}⊔Ideal.span {offset x 2}
  have hD:D^1≤P⊔B⊔D^(1+1):=by
   rw[pow_one]
   apply regular_point hx hR hs (le_sup_left.trans le_sup_left) le_sup_right
   intro i
   apply Ideal.mem_sup_left
   apply Ideal.mem_sup_right
   fin_cases i
   · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
   · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hB:D≤jet P x (n+2)⊔B:=by
   have hh:=thicken_lift hD (n+2)
   rw[pow_one,sup_right_comm] at hh
   unfold jet
   rwa[thick_eq_pow]
  have hf:f-C (eval x f)∈D:=by rw[show D=thick x 1 from rfl,thick_one];simp[aeval_eq_eval]
  obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp (hB hf)
  obtain⟨w,hw,c,hc,rfl⟩:=Submodule.mem_sup.mp hv
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hw
  obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp ha
  obtain⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hb
  obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hc
  obtain⟨p,hp,hp'⟩:=ih a
  obtain⟨q,hq,hq'⟩:=ih b
  obtain⟨r,hr,hr'⟩:=ih c
  have hdeg (i:Fin 3) (z:A₃) (hz:z.totalDegree≤n):(MvPolynomial.X i*z).totalDegree≤n+1:=
   (totalDegree_mul _ _).trans (by rw[totalDegree_X];omega)
  refine⟨C (eval x f)+(MvPolynomial.X 0*p+MvPolynomial.X 1*q+MvPolynomial.X 2*r),?_,?_⟩
  · exact(totalDegree_add ..).trans (max_le (by simp)
     ((totalDegree_add ..).trans (max_le
      ((totalDegree_add ..).trans (max_le (hdeg 0 _ hp) (hdeg 1 _ hq))) (hdeg 2 _ hr))))
  rw[map_add,map_add,map_add,show param x (C (eval x f))=C (eval x f) by simp[param],
   ←sub_sub,←he,add_sub_assoc,add_sub_add_comm,add_sub_add_comm]
  exact Ideal.add_mem _ hu (Ideal.add_mem _
   (Ideal.add_mem _ (mul_offset 0 hp') (mul_offset 1 hq')) (mul_offset 2 hr'))
theorem size_four(x:Fin 4→E)(n:ℕ):
  localSize ⊥ x n=(n+4).choose 4:=by
 have hs:localSize ⊥ x n=affineHilbertFunction (⊥ : Ideal A₄) n:=by
  simpa only[volume,sum_singleton,card_singleton,one_mul] using volume_bot {x} n
 rw[hs,affineHilbertFunction_bot,Nat.card_eq_fintype_card,Fintype.card_fin]
theorem size_three(E:Type)[Field E](n:ℕ):
  Module.finrank E (quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 3) E)) n) =
   (n+3).choose 3:=by
 simpa only[affineHilbertFunction,Nat.card_eq_fintype_card,Fintype.card_fin] using
  affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
/-- A principal equation can remove at most all jets of one degree less. -/
theorem size_lower(hx:x∈zeroLocus E (Ideal.span {R}))(n:ℕ):
  (n+3).choose 3≤localSize (Ideal.span {R}) x n:=by
 have hP:Ideal.span {R}≤thick x 1:=fun f hf=>thick_one.mpr (hx _ hf)
 cases n with
 | zero=>
  have he:localSize (Ideal.span {R}) x 0=localSize ⊥ x 0:=by
   rw[localSize,localSize,bot_sup_eq,sup_eq_right.mpr hP]
  rw[he,size_four]
  decide
 | succ n=>
  have hh:=local_step ⊥ ⊥ R x n 1 bot_le (hP (Ideal.mem_span_singleton_self _))
  rw[bot_sup_eq,size_four,size_four,show n+1+4=(n+4).succ by omega,
   Nat.choose_succ_succ (n+4) 3] at hh
  rw[show n.succ+3=n+4 by omega]
  exact Nat.le_of_add_le_add_right hh
/-- The dimension comparison makes the degree-bounded representatives unique. -/
theorem param_zero(hx:x∈zeroLocus E (Ideal.span {R}))
  (hs:eval x (pderiv 3 R)≠0){p:A₃}(hp:p.totalDegree≤n)
  (he:param x p∈jet (Ideal.span {R}) x (n+1)):p=0:=by
 let A:=jet (Ideal.span {R}) x (n+1)
 let q:=(Ideal.Quotient.mkₐ E A).comp (param x)
 let L:=Ideal.Quotient.liftₐ (⊥ : Ideal A₃) q (by simp)
 let F:=L.toLinearMap.domRestrict (quotientDegreeLE ⊥ n)
 letI:Module.Finite E (A₄ ⧸ A):=thick_finite (Ideal.span {R}) x n
 have hsur:Function.Surjective F:=by
  intro y
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain⟨g,hg,hg'⟩:=represent hx (Ideal.mem_span_singleton_self _) hs n f
  exact⟨⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩,(Ideal.Quotient.eq.mpr hg').symm⟩
 have hfin:Module.finrank E (quotientDegreeLE (⊥ : Ideal A₃) n) =
   Module.finrank E (A₄ ⧸ A):=by
  refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hsur)
  rw[size_three]
  exact size_lower hx n
 have hinj:Function.Injective F:=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsur
 have hz:(⟨Ideal.Quotient.mk ⊥ p,mk_mem_quotientDegreeLE hp⟩:
   quotientDegreeLE (⊥ : Ideal A₃) n)=0:=
  (injective_iff_map_eq_zero F).mp hinj _ (Ideal.Quotient.eq_zero_iff_mem.mpr he)
 have hh:Ideal.Quotient.mk (⊥ : Ideal A₃) p=0:=congrArg Subtype.val hz
 exact Ideal.Quotient.eq_zero_iff_mem.mp hh
/-- Replacing a factor of exact order k by its degree-k representative
changes a product with an order-n element only in order k+n+1. -/
theorem product_nonzero(hx:x∈zeroLocus E (Ideal.span {R}))
  (hs:eval x (pderiv 3 R)≠0)
  (hf:f∈jet (Ideal.span {R}) x k)(hf':f∉jet (Ideal.span {R}) x (k+1))
  (hg:g∈jet (Ideal.span {R}) x n)(hg':g∉jet (Ideal.span {R}) x (n+1)):
  f*g∉jet (Ideal.span {R}) x (k+n+1):=by
 intro hz
 let P:=Ideal.span {R}
 obtain⟨p,hp,hu⟩:=represent hx (Ideal.mem_span_singleton_self _) hs k f
 obtain⟨q,hq,hv⟩:=represent hx (Ideal.mem_span_singleton_self _) hs n g
 have hp':p≠0:=by intro e;apply hf';simpa[e] using hu
 have hq':q≠0:=by intro e;apply hg';simpa[e] using hv
 have hpk:param x p∈jet P x k:=by
  have hh:=Ideal.sub_mem _ hf (jet_anti P x (Nat.le_succ k) hu)
  rwa[sub_sub_cancel] at hh
 have h1:=jet_mul_le P x (k+1) n (Ideal.mul_mem_mul hu hg)
 have h2:=jet_mul_le P x k (n+1) (Ideal.mul_mem_mul hpk hv)
 rw[show k+1+n=k+n+1 by omega] at h1
 apply mul_ne_zero hp' hq'
 apply param_zero hx hs ((totalDegree_mul ..).trans (Nat.add_le_add hp hq))
 rw[map_mul,show param x p*param x q =
   f*g-((f-param x p)*g+param x p*(g-param x q)) by ring]
 exact Ideal.sub_mem _ hz (Ideal.add_mem _ h1 h2)
theorem first{F:ℕ→ Prop}(h₀:F 0)(ht:¬ F t):
  ∃k<t,F k∧ ¬ F (k+1):=by
 induction t with
 | zero=>exact(ht h₀).elim
 | succ t ih=>
  by_cases h:F t
  · exact⟨t,Nat.lt_succ_self _,h,ht⟩
  obtain⟨k,hk,hk'⟩:=ih h
  exact⟨k,Nat.lt_succ_of_lt hk,hk'⟩
theorem jet_zero(P:Ideal A₄)(x:Fin 4→E):jet P x 0= ⊤ := by
 apply top_unique
 exact le_sup_of_le_right (fun _ _=>in_thick.mpr fun _ h=>(Nat.not_lt_zero _ h).elim)
/-- Krull intersection in the coordinate domain ensures that every
nonzero ideal has an element of finite minimal order at the point. -/
theorem minimal(hp:P.IsPrime)(hx:x∈zeroLocus E P)(hJ:¬ J≤P):
  ∃k,J≤jet P x k∧ ¬ J≤jet P x (k+1):=by
 letI:P.IsPrime:=hp
 let D:=(thick x 1).map (Ideal.Quotient.mk P)
 have hD:D≠ ⊤ := by
  intro h
  have h1:(1:A₄ ⧸ P)∈D:=(Ideal.eq_top_iff_one _).mp h
  obtain⟨r,hr,hr'⟩:=(Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
  have he:r-1∈P:=Ideal.Quotient.eq.mp (hr'.trans (map_one _).symm)
  have hh:=hx _ he
  rw[map_sub,thick_one.mp hr,map_one] at hh
  simpa using hh
 have hex:∃n, ¬ J≤jet P x n:=by
  by_contra! h
  apply hJ
  intro f hf
  have hh:Ideal.Quotient.mk P f∈ ⨅ i:ℕ,D^i:=by
   apply Ideal.mem_iInf.mpr
   intro i
   have h':=Ideal.mem_map_of_mem (Ideal.Quotient.mk P) (h i hf)
   rw[jet,Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,thick_eq_pow,Ideal.map_pow] at h'
   exact h'
  rw[Ideal.iInf_pow_eq_bot_of_isDomain D hD] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh
 obtain⟨n,hn⟩:=hex
 obtain⟨k,_,hk⟩:=first (F:=fun i=>J≤jet P x i) (by rw[jet_zero];exact le_top) hn
 exact⟨k,hk⟩
theorem cancel(hx:x∈zeroLocus E (Ideal.span {R}))(hs:eval x (pderiv 3 R)≠0)
  (hf:f∈jet (Ideal.span {R}) x k)(hf':f∉jet (Ideal.span {R}) x (k+1))
  (he:f*g∈jet (Ideal.span {R}) x (k+t)):g∈jet (Ideal.span {R}) x t:=by
 by_contra hn
 obtain⟨d,hd,hg,hg'⟩:=first (F:=fun i=>g∈jet (Ideal.span {R}) x i)
  (by rw[jet_zero];exact Submodule.mem_top) hn
 exact product_nonzero hx hs hf hf' hg hg' (jet_anti _ _ (by omega) he)
/-- An ideal killed by the (n+1)-st power of the point ideal after
projection has finite-dimensional image. It suffices to check one generator. -/
theorem finite_image(A:Ideal A₄)(hA:thick x (n+1)*J≤A):
  Module.Finite E ((J.restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap):=by
 have hJ:J.FG:=IsNoetherian.noetherian J
 induction J,hJ using Submodule.fg_induction with
 | singleton f=>
  let D:=thick x (n+1)
  let L:(A₄ ⧸ D) →ₗ[A₄] (A₄ ⧸ A):=
   Submodule.liftQ D
    ((Ideal.Quotient.mkₐ A₄ A).toLinearMap.comp (LinearMap.mulLeft A₄ f))
    (by
     intro p hp
     rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,mul_comm]
     exact hA (Ideal.mul_mem_mul hp (Ideal.mem_span_singleton_self _)))
  let H:=(thick_equiv x n).some
  letI:Module.Finite E (A₄ ⧸ D):=Module.Finite.of_surjective H.toLinearMap H.surjective
  have hle:((Ideal.span {f}).restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap ≤
    LinearMap.range (L.restrictScalars E):=by
   intro y hy
   obtain⟨g,hg,rfl⟩:=Submodule.mem_map.mp hy
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp (show g∈Ideal.span {f} from hg)
   exact⟨Ideal.Quotient.mk D q,rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 | sup B C _ _ hB hC=>
  rw[Ideal.mul_sup,sup_le_iff] at hA
  letI:=hB hA.1
  letI:=hC hA.2
  rw[Submodule.restrictScalars_sup,Submodule.map_sup]
  exact Submodule.finite_sup _ _
theorem finite_spot{V:Submodule E A₄}(hV:V≤J.restrictScalars E)
  (P:Ideal A₄)(x:Fin 4→E)(n:ℕ):
  Module.Finite E (LinearMap.range (spot P J V x (n+1))):=by
 let A:=lands P J x (n+1)
 letI:=finite_image (J:=J) (x:=x) (n:=n) A le_sup_right
 have hle:LinearMap.range (spot P J V x (n+1)) ≤
   (J.restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap:=by
  rw[spot,LinearMap.range_domRestrict]
  exact Submodule.map_mono hV
 exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
end Smooth18
open Smooth18
variable{ι:Type}{T:Finset ι}{u:ι→Fin 4→E}
 {V:Submodule E (MvPolynomial (Fin 4) E)}{z:ι}
/-- Each smooth point charges the whole three-dimensional jet space,
including when the separated ideal vanishes at that point. -/
theorem Separates.smooth_three
  (h:Separates (Ideal.span {R}) J V T u t)(hz:z∈T)
  (hp:(Ideal.span {R}).IsPrime)(hJ:¬ J≤Ideal.span {R})
  (hx:u z∈zeroLocus E (Ideal.span {R}))(hs:eval (u z) (pderiv 3 R)≠0):
  (t+2).choose 3≤ spotRank (Ideal.span {R}) J V (u z) t:=by
 cases t with
 | zero=>exact Nat.zero_le _
 | succ n=>
  let P:=Ideal.span {R}
  let x:=u z
  let A:=lands P J x (n+1)
  obtain⟨k,hk,hk'⟩:=minimal hp hx hJ
  obtain⟨f,hf,hf'⟩:=Set.not_subset.mp hk'
  have hA:A≤jet P x (k+(n+1)):=by
   refine sup_le le_sup_left ?_
   rw[mul_comm]
   exact(Ideal.mul_mono hk le_sup_right).trans (jet_mul_le P x k (n+1))
  let q:=(Ideal.Quotient.mkₐ E A).comp (param x)
  let L:=Ideal.Quotient.liftₐ (⊥ : Ideal A₃) q (by simp)
  let F:=((LinearMap.mulLeft E (Ideal.Quotient.mk A f)).comp
   L.toLinearMap).domRestrict (quotientDegreeLE ⊥ n)
  have hF (g:A₃) (hg:g.totalDegree≤n):
    F ⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩ =
     Ideal.Quotient.mk A (f*param x g):=(map_mul (Ideal.Quotient.mk A) f (param x g)).symm
  have hinj:Function.Injective F:=by
   apply(injective_iff_map_eq_zero F).mpr
   rintro ⟨y,hy⟩ he
   obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hy
   rw[hF g hg,Ideal.Quotient.eq_zero_iff_mem] at he
   have hg':=param_zero hx hs hg (cancel hx hs (hk hf) hf' (hA he))
   apply Subtype.ext
   change Ideal.Quotient.mk ⊥ g=0
   rw[hg',map_zero]
  have hle:LinearMap.range F≤LinearMap.range (spot P J V x (n+1)):=by
   rintro _ ⟨⟨y,hy⟩,rfl⟩
   obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hy
   obtain⟨v,hv,he,_⟩:=h.split z hz _ (Ideal.mul_mem_right (param x g) J hf)
   rw[hF g hg]
   exact⟨⟨v,hv⟩,(Ideal.Quotient.eq.mpr he).symm⟩
  letI:=finite_spot h.included P x n
  have hr:=Submodule.finrank_mono hle
  rw[LinearMap.finrank_range_of_inj hinj,size_three] at hr
  exact hr
theorem Smooth18.cube_le(t:ℕ):t^3≤6*(t+2).choose 3:=by
 have h:=Nat.descFactorial_eq_factorial_mul_choose (t+2) 3
 rw[show Nat.factorial 3=6 by decide] at h
 rw[←h]
 simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
  Nat.add_sub_cancel,Nat.add_sub_cancel_right,mul_one]
 rw[show t+2-1=t+1 by omega,show t^3=t*(t*t) by ring]
 exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
/-- We can evaluate the original cap at N + l + 7 by using t = N/7 + 1.
A fixed translation leaves the cubic coefficient unchanged. -/
theorem Covered.card_smooth_three{F:ℕ→ℕ}{a:ℚ}
  (h:Covered (Ideal.span {R}) T u F)(hp:(Ideal.span {R}).IsPrime)
  (hx:∀z∈T,u z∈zeroLocus E (Ideal.span {R}))
  (hs:∀z∈T,eval (u z) (pderiv 3 R)≠0)(hF:Cap F 3 a):
  (T.card:ℚ)≤6*7^3*a:=by
 obtain⟨l,hl⟩:=h
 have hN (N:ℕ):T.card*N^3≤6*7^3*F (N+(l+7)):=by
  let t:=N/7+1
  obtain⟨J,V,hJ,hV,hw,hsep⟩:=hl t (N+(l+7)) (by unfold t;omega)
  have ht:T.card*(t+2).choose 3≤F (N+(l+7)):=by
   refine le_trans ?_ (hsep.total.trans hw)
   rw[←smul_eq_mul,←sum_const]
   exact sum_le_sum fun z hz=>hsep.smooth_three hz hp hJ (hx z hz) (hs z hz)
  calc
   T.card*N^3≤T.card*(7*t)^3:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold t;clear * -; omega) _)
   _=7^3*(T.card*t^3):=by ring
   _≤7^3*(T.card*(6*(t+2).choose 3)):=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cube_le t))
   _=6*7^3*(T.card*(t+2).choose 3):=by ring
   _≤_:=Nat.mul_le_mul_left _ ht
 obtain⟨Q,hq,hc,he⟩:=hF
 let M:=Polynomial.C (T.card:ℚ)*Polynomial.X^3
 let L:=Polynomial.C (6*7^3:ℚ)*Polynomial.taylor ((l+7:ℕ):ℚ) Q
 have hm:M.natDegree≤3:=(Polynomial.natDegree_C_mul_le _ _).trans (by simp)
 have hl':L.natDegree≤3:=(Polynomial.natDegree_C_mul_le _ _).trans
   (by rw[Polynomial.natDegree_taylor];exact hq)
 have hcoeff:M.coeff 3≤L.coeff 3:=by
  apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm hl'
  obtain⟨N,h'⟩:=eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold M L
  rw[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.taylor_eval,←Nat.cast_add]
  exact(show(T.card:ℚ)*n^3≤6*7^3*F (n+(l+7)) by exact_mod_cast hN n).trans
   (mul_le_mul_of_nonneg_left (h' _ (by omega)) (by positivity))
 unfold M L at hcoeff
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,if_pos rfl,mul_one,
  Polynomial.coeff_C_mul,Polynomial.coeff_taylor_of_natDegree_le _ hq] at hcoeff
 exact hcoeff.trans (mul_le_mul_of_nonneg_left hc (by positivity))
end Aster71
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.MidBasis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : MidRate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.mid_ambientFreshWide
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 2379734000000*v₀^2*R.totalDegree < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) :
    (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hm (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have ht' : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.mid_assemble rfl hm hr (by clear * - hn hx; omega) hp ht₀ hs ht'
    (by rw [Aster71.scalar_rate,sub_self];exact Ideal.zero_mem _) hc
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (g.orbit.lower i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hg := g.covered (lifted E) hbase h rfl hm hseen (by rwa [←he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hu := g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by clear * - hn hx; omega) hb.upper
    hW (fun i hi => by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e:=10001*L/10000) (by change L<10001*L/10000;linarith only [hl])
    (a:=6938000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hg
  have hh := hg.card_smooth_three hp hs ha hu
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  have hh' : (T.card:ℚ) ≤ 2379734000000*(v₀:ℚ)^2*R.totalDegree := by
    rw [←he']
    convert hh using 1 <;> ring
  exact (not_lt_of_ge hh') (by exact_mod_cast ht)

end Aster71
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
/-- Integer inequalities sufficient for a surface estimate after discarding
    singular samples. The tangent test depends on the vertical speed. -/
structure Ticket18(b s t price extra steps limit:ℕ):Prop where
 positive:0<steps
 small:steps<2130706433
 tangent:b*((37207*37207+2*37207)*s)≤ steps*limit
 vertical:3*limit≤49200*t
 room:(extra≤1240∧steps*1240≤extra*21000000) ∨
  (1240≤extra∧steps≤21000000+(extra-1240)*12133)
 cost:(1≤extra∧7766500000+118023*(extra-1)≤price^2) ∨
  (1240≤extra∧89000^2+118023*(extra-1240)≤price^2)
structure Reserve18(r:MidRate) (d b s t price extra steps limit:ℕ):Prop where
 ticket:Ticket18 b s t price extra steps limit
 upper:(r.c+1)*(r.surface+extra)≤price^2
 room:r.wt d+steps≤(r.x-18875)*(r.surface+extra)
variable{r:MidRate}{b s t price extra steps limit d l:ℕ}
theorem Ticket18.reserve(h:Ticket18 b s t price extra steps limit)(hr:r.Valid d):
  Reserve18 r d b s t price extra steps limit:=by
 obtain⟨_,hx,_,_,hc,_⟩:=hr.bounds
 obtain⟨hh,_,hp,_⟩:=hr.charges
 have hs:=hr.fresh_cost
 refine⟨h,?_,?_⟩
 · rcases h.cost with ⟨he,hcst⟩ | ⟨he,hcst⟩
   · have h₁:=Nat.mul_le_mul_right (extra-1) hc
     rw[Nat.mul_sub,Nat.mul_one] at h₁
     rw[Nat.mul_add]
     omega
   have hp':=hr.pole_product
   have h₁:=Nat.mul_le_mul_right (extra-1240) hc
   rw[Nat.mul_sub] at h₁
   rw[Nat.mul_add] at hp' ⊢
   omega
 rw[mul_comm r.surface] at hh
 rw[Nat.mul_add] at hs ⊢
 rcases h.room with ⟨he,hs'⟩ | ⟨he,hs'⟩
 · let x:=r.x-18875
   let r₁:=x*r.surface-r.wt d
   have hg:21000000≤r₁+x*1240:=by unfold r₁ x;clear * - hh hs; omega
   have h₁:=hs'.trans (Nat.mul_le_mul_left _ hg)
   rw[mul_add,mul_comm extra r₁,←mul_assoc,mul_comm extra x] at h₁
   have h₂:=Nat.mul_le_mul_left r₁ he
   change r.wt d+steps≤x*r.surface+x*extra
   have h₃:r.wt d+r₁=x*r.surface:=by unfold r₁ x;clear * - hh; omega
   clear * - h₁ h₂ h₃; omega
 have hx':12133≤r.x-18875:=by omega
 have h₂:=Nat.mul_le_mul_left (r.x-18875) he
 have h₁:=Nat.mul_le_mul_right (extra-1240) hx'
 rw[mul_comm 12133,Nat.mul_sub (r.x-18875)] at h₁
 clear * - hs hs' h₂ h₁; omega
theorem Reserve18.money(h:Reserve18 r d b s t price extra steps limit):
  ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l)≤(price:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
end Aster71
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{price extra steps limit:ℕ}
theorem Heavy.mid_weakerFresh{c:ℚ}(h:Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)):
  Heavy B₀ D T j₀ s v₀ l c r.surface:=by
 refine⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
 intro h'
 apply h.excess
 exact cap_mono h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))
theorem Heavy.nv5j[CharP E 2130706433]
  (spec:Reserve18 r b.d b₀ s v₀ price extra steps limit)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hs:Speeds B₀ l s v₀)(h₁:M.Small B₀.S s)
  (h₂:M.Small B₀.T v₀)
  (hv:M.value=0)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤42)
  (hsep:pderiv 3 R∉D)(hzero:Tangent (M.differential d) (Ideal.span {R}))
  (hf:M.mid_check d b ι u n r.x∉Ideal.span {R}):
  Tangent (M.differential d) D∧M.mid_check d b ι u n r.x∈D:=by
 let M₀:=M
 let Q:=M₀.mid_check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hw:18875<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18875:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by clear * - hδ hw; omega) he (hJ.mid_check hm hv b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.ticket.positive⟩
 have hvert:=spec.ticket.vertical
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤limit
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) (by decide) (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤limit:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 49200:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by clear * - hs' hvert; omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by clear * - hvert hh; omega)
   exact h.still ht' (t:=1) (by decide) (by clear * - ht; omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.ticket.small
 have hd:Q.totalDegree≤(37207*37207+2*37207)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:r.x≤37207:=hr.bounds.2.2.1.trans (by decide)
  have hw':r.wt b.d≤37207*37207+2*37207:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*limit:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.ticket.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.ticket.positive))
end Aster71
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : MidRate} {basis : f.MidBasis}
  {P : Ideal (MvPolynomial Coord E)}
variable {R : MvPolynomial Coord E} {c : ℚ}

structure MidSteady18 (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.MidBasis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : MidRate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T (7*v)
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).mid_check d basis ι u n r.x ∈ P

theorem MidSteady18.reconstruct (h : MidSteady18 P T basis ι u d j n r B l s v Q)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [Aster71.scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end
section
section
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.MidBasis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : MidRate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem MidSteady18.closed (h : MidSteady18 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by clear * - hl h3 hc; omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*((7*v₀:ℕ):ℚ)*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by omega) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=180000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by clear * - hl hl' hq; omega
  apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by clear * - hl hl' hq; omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]
end Aster71
end
end
end

namespace Aster71
theorem Motion.Small.nl2v {E : Type} [Field E] {M : Motion E (Fin 4)}
    {W : Fin 4 → ℕ} {s v : ℕ} (h : M.Small W s) (hv : s ≤ v) : M.Small W v :=
  ⟨h.denom.mono hv,h.rate.mono hv,fun i => (h.velocity i).mono (Nat.add_le_add_left hv _),h.start.trans hv⟩
end Aster71
end
end
section

end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.MidBasis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : MidRate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
open MvPolynomial
variable {b₀ w₀ : ℕ}

variable {price extra steps limit : ℕ}

theorem JetData.nkS0 [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card)
    (ht : 2379734000000*w₀^2*b₀ < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s v₀) (hs' : v₀ ≤ s)
    (hdeg : R.totalDegree ≤ b₀) (hmax : b₀ ≤ 42)
    (hW : (scalarMotion d R).Small Fin.val w₀) (hw₀ : 0 < w₀) (hw : w₀ ≤ 7*v₀)
    (hquick : ∀ z ∈ T, M.Regular d (j₀ z)) (hm : M.value = 0)
    (hp₁ : M.Small B₀.S s) (hp₂ : M.Small B₀.T v₀)
    (hpar : Parallel d (Ideal.span {R}) M (scalarMotion d R))
    (hnorm : M.differential d M.D - M.D * M.R ∈ Ideal.span {R})
    (hzero : Tangent (M.differential d) (Ideal.span {R}))
    (ticket : Ticket18 b₀ s v₀ price extra steps limit) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have ht' := (Nat.mul_le_mul_left (2379734000000*w₀^2) hdeg).trans_lt ht
  have hf := h.mid_ambientFreshWide hb hr ht₀ ht' hq hR hv ha hW hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have htβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hzero' : M.value = (scalarMotion d R).value := hm
  have hc' := M.onCurve hquick (by rw [hm];exact h.init) h.constant h.unit h.char h.fresh
    h.inside h.inj hs.pos hp₁ hp₂ hs.horizontal hs.vertical
  have hcurve : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c:ℚ)/6) := by
    refine hc'.mid_all hr (by clear * - hn htβ; omega) (by omega) ?_
    simpa only [Motion.flow,hm,eval_X] using h.values
  have spec := ticket.reserve hr
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hsep' : M.D ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => (hquick z (hu hz)).unit (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; clear * - hx this; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hhP : Ideal.span {R} ≤ P) (hu : pderiv 3 R ∉ P) (hf₀ : M.D ∉ P)
      (htan : Tangent (M.differential d) P) :
      M.mid_check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x ∈ P :=
      hpar.coupled_check hp hhP hf₀ (hp.mul_notMem hu hu) htan
        hnorm (Aster71.scalar_rate d R) hzero' h.char b ι _ hb' (by clear * - hn hx; omega)
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
    (fun hx => hsep (hD hx)) (fun hx => hsep' (hD hx)) hzero).mp hf
  have hr' := fun z hz => hquick z (hu hz)
  obtain ⟨htan,hsing⟩ := hH.nv5j spec hr (by omega) (h.sub hu (le_refl 3))
    hr' hs hp₁ hp₂ hm hs' hD' hq hdeg hmax hsep hzero haux
  have hI : MidSteady18 D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R :=
    ⟨hH.mid_weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW.nl2v hw,hpar.tangent hp hD hsep' htan,
      (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
  exact hI.closed hι hb.deriv hb.char hr (by clear * - hn hx; omega) hb.upper hs.index (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.MidBasis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : MidRate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast Plane

variable {p e₀ m₀ c₀ : ℕ}

def Runs18 (R : MvPolynomial Coord E) (d : Derivation ℤ E E)
    (J : K → Coord → E) (T : Finset K) (s t : ℕ) : Prop :=
  ∃ M : Motion E Coord, (∀ z ∈ T, M.Regular d (J z)) ∧ M.value = 0 ∧
    M.Small (fun _ => 1) s ∧ M.Small Fin.val t ∧
    Parallel d (Ideal.span {R}) M (scalarMotion d R) ∧ Normal d M ∧
    Tangent (M.differential d) (Ideal.span {R})

theorem Runs18.rate [CharP E 2130706433]
    (run : Runs18 R d j₀ T s v₀)
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card)
    (ht : 2379734000000*(2*(w₀-3)+1)^2*b₀ < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s v₀) (hs' : v₀ ≤ s)
    (hdeg : Law R 3 b₀ w₀) (hmax : b₀ ≤ 42) (hw : 2*(w₀-3)+1 ≤ 7*v₀)
    (ticket : Ticket18 b₀ s v₀ p e₀ m₀ c₀) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (((p:ℕ):ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨M,hh,hm,h₁,h₂,hpar,hnorm,hzero⟩ := run
  exact h.nkS0 hb hr ht₀ ht hq hR hv ha hs hs' hdeg.ordinary hmax
    (hdeg.second (by rfl)) (by omega) hw hh hm (by rw [hs.first];exact h₁)
    (by rw [hs.second];exact h₂) hpar (by rw [show _ = _ from hnorm,sub_self];exact Ideal.zero_mem _) hzero ticket

variable (hj : JetData f ι u d j₀ T 3 n)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
include hj hv ha

theorem Runs18.ordinary (hdeg : Law R 3 b₀ w₀) (hs : 0 < s) (hs' : 2*(b₀-1) ≤ s)
    (hw : 2*(w₀-3)+1 ≤ v₀) : Runs18 R d j₀ T s v₀ :=
  ⟨scalarMotion d R,fun z hz => (hj.aligned z hz).full_regular (hv z hz) (ha z hz),
    rfl,hdeg.first hs hs',hdeg.second hw,fun _ => by rw [sub_self];exact Ideal.zero_mem _,
    Aster71.scalar_rate d R,Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)⟩

theorem Runs18.linear (hdeg : Law R 3 b₀ w₀) (hs : 0 < s) (hs' : b₀-1 ≤ s)
    (hw : w₀-3+1 ≤ v₀) (h₃ : pderiv 3 (pderiv 3 R) = 0) :
    Runs18 R d j₀ T s v₀ := by
  refine ⟨simple R d,fun z hz => simple_regular (hj.aligned z hz) (hv z hz) (ha z hz) h₃,
    rfl,simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hs' hs,
    simple_small hdeg.index (after_index 3) hw (Nat.zero_le _),
    simple_parallel d R _, simple_global h₃ d,Tangent.principal ?_⟩
  change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
  rw [Implicit.delta_Q]; exact Ideal.zero_mem _

theorem Runs18.fast {F₀ G₀ : MvPolynomial Coord E}
    (hq : Quick d R F₀ G₀ s v₀) (hh : ∀ z ∈ T,eval (j₀ z) (pderiv 3 (pderiv 3 R)) ≠ 0) :
    Runs18 R d j₀ T s v₀ :=
  ⟨swift d F₀ G₀,fun z hz => hq.samples (hj.aligned z hz) (hv z hz) (ha z hz) (hh z hz),
    rfl,hq.first,hq.second,hq.parallel,hq.normal,hq.invariant⟩
end Aster71
end
end
