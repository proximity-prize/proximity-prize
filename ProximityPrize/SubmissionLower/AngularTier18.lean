import ProximityPrize.SubmissionLower.Substitute19
import ProximityPrize.SubmissionLower.Smooth18
import ProximityPrize.SubmissionLower.CubicGuard18
import ProximityPrize.SubmissionLower.BrMulti18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceFootprint
noncomputable section
namespace aaa.Trace.dQr
open MvPolynomial Finset abk.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable{E:Type} [Field E]{I:Ideal (MvPolynomial J E)}
 {S:Set Indices}{n c q m:ℕ}{u:Indices}
 {i j:J}
def sample(i j:J)(a:J→Fin c)(x y:ℕ):Indices:=
 Finsupp.equivFunOnFinite.symm (fun b=>if b=i then x else if b=j then y else (a b).val)
theorem u7U(i j:J)(a:J→Fin c)(x y:ℕ)(b:J):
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
theorem aaS(p: ↥(tags S n c))(x y:ℕ)(b:J):
  c≤row p x y b↔b=p.val.1∨b=p.val.2.1:=by
 rw[row,u7U]
 split_ifs<;>omega
theorem unique(p p': ↥(tags S n c)){x y x' y':ℕ}(he:row p x y=row p' x' y'):
  p=p'∧x=x'∧y=y':=by
 have hh (b:J):b=p.val.1∨b=p.val.2.1↔b=p'.val.1∨b=p'.val.2.1:=by
  rw[←aaS p x y,←aaS p' x' y',he]
 obtain⟨hl,ha,hb,_⟩:=tag.mp p.property
 obtain⟨hl',ha',hb',_⟩:=tag.mp p'.property
 have h₀:=hh p.val.1
 have h₁:=hh p'.val.1
 have h₂:=hh p.val.2.1
 have h₃:=hh p'.val.2.1
 have ei:p.val.1=p'.val.1:=by omega
 have ej:p.val.2.1=p'.val.2.1:=by omega
 have ht (b):=DFunLike.congr_fun he b
 simp only[row,u7U,ei,ej] at ht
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
theorem lOg(p: ↥(tags S n c))(x y:ℕ):
  (row p x y).degree≤4*c+x+y:=by
 rw[Finsupp.degree_eq_sum]
 calc
  _≤ ∑b:J,((if b=p.val.1 then x else 0)+(if b=p.val.2.1 then y else 0)+c):=by
   refine sum_le_sum fun b _=> ?_
   rw[row,u7U]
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
  refine⟨hs ?_ (tag.mp p.property).2.2.2,(lOg p x.val y.val).trans (by omega)⟩
  intro b
  change row p x.val y.val b≤_
  rw[row,u7U,u7U]
  split_ifs<;>omega
 have hfin:{e:Indices | e∈S∧e.degree≤n}.Finite:=
  (Finsupp.finite_of_degree_le n).subset (fun _ h=>h.2)
 have hc:=Set.ncard_le_ncard hsub hfin
 rw[Set.ncard_range_of_injective hf] at hc
 simpa only[Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
  pow_two] using hc
theorem u7V(hs:IsLowerSet S)(hc:0<c)(hb:(tags S n c).card<c)
  (hu:u∈S)(hij:i<j)(hi:n≤u i)(hj:n≤u j)
  (k:J)(hk:k≠i)(hk':k≠j):u k<c:=by
 by_contra! h
 let a:=fun x:Fin c=>fun b:J=>if b=k then x else ⟨0,hc⟩
 have hmem (x:Fin c):(i,j,a x)∈tags S n c:=by
  refine tag.mpr ⟨hij,by simp[a,Ne.symm hk],by simp[a,Ne.symm hk'],hs ?_ hu⟩
  intro b
  change sample i j (a x) n n b≤_
  rw[u7U]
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
end aaa.Trace.dQr
end
end UnitSurfaceFootprint
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceSquare
noncomputable section
namespace aaa.Trace.dQr
open MvPolynomial Finset abk.Geometry Filter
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
  · exact u7V hs hc hb hu hij hi hj b (by tauto) (by tauto)⟩
 have he:(i,j,a)∈tags S n c:=by
  refine tag.mpr ⟨hij,by simp[a],by simp[a],hs ?_ hu⟩
  intro b
  change sample i j a n n b≤u b
  rw[u7U]
  by_cases h:b=i
  · subst b;simpa using hi
  by_cases h':b=j
  · subst b;simpa[h] using hj
  simp[a,h,h']
 refine⟨⟨_,he⟩,?_⟩
 change sample i j a (u i) (u j)=u
 ext b
 rw[u7U]
 by_cases h:b=i
 · subst b;simp
 by_cases h':b=j
 · subst b;simp[h]
 simp[a,h,h']
def one(i:J)(a:J→Fin n)(x:ℕ):Indices:=
 Finsupp.equivFunOnFinite.symm (fun b=>if b=i then x else (a b).val)
theorem u77(hn:0<n)(h:¬∃i j:J,i<j∧n≤u i∧n≤u j):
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
theorem u78{A:Type} [Fintype A](f:A→Indices):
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
  obtain⟨i,a,ha⟩:=u77 hn h
  exact Or.inr ⟨((i,a),x i),ha⟩
 refine(Set.ncard_le_ncard sub ((Set.finite_range f).union (Set.finite_range g))).trans ?_
 refine(Set.ncard_union_le _ _).trans ((Nat.add_le_add (u78 f) (u78 g)).trans ?_)
 simp[Fintype.card_fun,pow_two]
theorem floor(hd:dim I=2)(hc:0<c)(hn:0<n)
  (ha:2*((c:ℚ)-1)<affineDegree I):
  c≤(tags (MonomialOrder.degLex.standardExponents I) n c).card:=by
 let S:=MonomialOrder.degLex.standardExponents I
 let a:=(tags S n c).card
 by_contra! hb
 have hd':(affineHilbertPolynomial I).natDegree=2:=hd
 have hu:(affineHilbertPolynomial I).coeff 2≤a:=by
  apply boo.dOM hd'.le (b:=2*a+(4:ℚ)*n^4) (c:=a+(4:ℚ)*n^4)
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
 linarith
/-- For a tuple below a fixed upper bound one can prescribe any smaller total. -/
theorem u73(a:J→Fin c)(s:Finset J)(t:ℕ)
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
  omega
def u74(S:Set Indices)(n c:ℕ):=
 (tags S n c).filter fun p=>(∑i:J,(p.2.2 i).val)<c
/-- Downward closure supplies c different tags of total transverse degree below c. -/
theorem u75(hs:IsLowerSet S)(hfloor:c≤(tags S n c).card):
  c≤(u74 S n c).card:=by
 by_cases h:∀p∈tags S n c,(∑i:J,(p.2.2 i).val)<c
 · simpa only[u74,filter_true_of_mem h] using hfloor
 push Not at h
 obtain⟨p,hp,hl⟩:=h
 obtain⟨hij,h₁,h₂,hmem⟩:=tag.mp hp
 let score:=fun p:J×J×(J→Fin c)=> ∑i:J,(p.2.2 i).val
 have hsub:range c⊆(u74 S n c).image score:=by
  intro t ht
  have ht':=mem_range.mp ht
  obtain⟨b,hb,hbt⟩:=u73 p.2.2 univ t (ht'.le.trans hl)
  refine mem_image.mpr ⟨⟨p.1,p.2.1,b⟩,mem_filter.mpr ⟨?_,hbt.le.trans_lt ht'⟩,hbt⟩
  · refine tag.mpr ⟨hij,?_,?_,hs ?_ hmem⟩
    · exact Nat.eq_zero_of_le_zero ((hb p.1).trans h₁.le)
    · exact Nat.eq_zero_of_le_zero ((hb p.2.1).trans h₂.le)
    intro i
    change sample p.1 p.2.1 b n n i≤ sample p.1 p.2.1 p.2.2 n n i
    rw[u7U,u7U]
    split_ifs<;>first | exact le_rfl | exact hb i
 simpa only[card_range] using (card_le_card hsub).trans card_image_le
abbrev u72(p: ↥(u74 S n c)): ↥(tags S n c):=
 ⟨p.val,(mem_filter.mp p.property).1⟩
theorem u76(p: ↥(u74 S n c))(x y:ℕ):
  (row (u72 p) x y).degree≤3*c+x+y:=by
 rw[Finsupp.degree_eq_sum]
 have h:=(mem_filter.mp p.property).2
 calc
  _≤ ∑b:J,((if b=p.val.1 then c+x else 0)+(if b=p.val.2.1 then c+y else 0)+(p.val.2.2 b).val):=by
   refine sum_le_sum fun b _=> ?_
   change sample p.val.1 p.val.2.1 p.val.2.2 (c+x) (c+y) b≤_
   rw[u7U]
   split_ifs<;>omega
  _≤_:=by
   simp only[sum_add_distrib]
   simp
   omega
/-- Fold the square into two labelled copies of the triangle. Retaining
the label makes this an injection even along the boundary. -/
theorem triangle(hs:IsLowerSet S)(hn:3*c+q≤n):
  (u74 S n c).card*(q+1)^2≤2*{e:Indices | e∈S∧e.degree≤n}.ncard:=by
 let f:(↥(u74 S n c)×Fin (q+1)×Fin (q+1))→Bool×Indices:=fun v=>
  if v.2.1.val+v.2.2.val≤q then (true,row (u72 v.1) v.2.1.val v.2.2.val)
  else (false,row (u72 v.1) (q-v.2.1.val) (q-v.2.2.val))
 have hf:Function.Injective f:=by
  rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
  simp only[f] at h
  split_ifs at h<;>simp only[Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
   true_and,false_and] at h
  · obtain⟨hp,hx,hy⟩:=unique (u72 p) (u72 p') h
    exact Prod.ext (Subtype.ext (congrArg (fun z: ↥(tags S n c)=>z.val) hp)) (Prod.ext (Fin.ext hx) (Fin.ext hy))
  obtain⟨hp,hx,hy⟩:=unique (u72 p) (u72 p') h
  exact Prod.ext (Subtype.ext (congrArg (fun z: ↥(tags S n c)=>z.val) hp)) (Prod.ext (Fin.ext (show x.val=x'.val by omega)) (Fin.ext (show y.val=y'.val by omega)))
 have good (p: ↥(u74 S n c)) (x y:ℕ) (h:x+y≤q):
   row (u72 p) x y∈S∧(row (u72 p) x y).degree≤n:=by
  refine⟨hs ?_ (tag.mp (u72 p).property).2.2.2,(u76 p x y).trans (by omega)⟩
  intro b
  change row (u72 p) x y b≤_
  rw[row,u7U,u7U]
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
 exact(Nat.mul_le_mul_right _ (u75 (MonomialOrder.degLex.isLowerSet_standardExponents I) (floor hd hc (by omega:0<n) ha))).trans
  (triangle (MonomialOrder.degLex.isLowerSet_standardExponents I) hn)
end aaa.Trace.dQr
end
end UnitSurfaceSquare
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adjusted 71.18 square window to support s up to 630 at v at least 76. -/
section UnitSurfaceTight
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem dQt{n:ℕ}(h:I≤P)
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
theorem dQu{a b:ℚ}(ha:0<a)(ha':a≤170640)
  (hb:40000≤b)(hv:62≤v)
  (ht:(b≤89000*a∧76≤v)∨(a≤148500∧b≤76600*a)):
  ∃n c q k j:ℕ,3*n≤k*(min 76 v)∧k+j≤37500∧0<c∧3*c+q≤n ∧
   2*((c:ℚ)-1)<a∧(n:ℚ)*a<j*b∧2*((n:ℚ)*b+1)<c*((q:ℚ)+1)^2:=by
 let m:= ⌈a/2⌉₊
 have hm:a/2≤(m:ℚ):=Nat.le_ceil _
 have hx:2*((m:ℚ)-1)<a:=by
  have:=Nat.ceil_lt_add_one (by positivity:0≤a/2)
  change (m:ℚ)<_ at this
  linarith
 have hu:0< m:=Nat.ceil_pos.mpr (by positivity)
 have hl:m≤85320:=Nat.ceil_le.mpr (by push_cast;linarith)
 by_cases hhi:1000*a≤b
 · rcases ht with ⟨hh,hv'⟩|⟨hh,hb'⟩
   · refine⟨900000,m,644000,36300,1000,by omega,by decide,hu,by omega,hx,?_,?_⟩
     · push_cast;linarith
     push_cast;linarith
   · have hl₁:m≤74250:=Nat.ceil_le.mpr (by push_cast;linarith)
     refine⟨750000,m,501000,36300,1000,by omega,by decide,hu,by omega,hx,?_,?_⟩
     · push_cast;linarith
     push_cast;linarith
 let t:=min 10000 ⌊1475*b/a⌋₊
 have ht:t≤10000:=min_le_left _ _
 have hta:(t:ℚ)*a≤1475*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:345≤(t:ℚ):=by
  have hh:(345:ℚ)≤1475*b/a:=(le_div_iff₀ ha).mpr (by linarith)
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
 refine⟨18*t,min m t,12*t,10800,26700,by omega,by decide,by omega,by omega,?_,?_,?_⟩
 · have hh:(↑(min m t):ℚ)≤ m:=Nat.cast_le.mpr (min_le_left m t)
   linarith
 · push_cast;linarith
 have hc:b+1<2*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 have h₁:=mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)
 have h₂:(0:ℚ)≤(min m t:ℕ):=Nat.cast_nonneg _
 have h₃:(0:ℚ)≤(t:ℚ)*(min m t:ℕ):=by positivity
 have h₄:(0:ℚ)≤(t:ℚ)^2*(min m t:ℕ):=by positivity
 linarith only[hlo,h₁,h₂,h₃,h₄]
theorem dQp[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)
  (ha:affineDegree I≤170640)
  (hz:40000≤affineDegree P)(hx:(affineDegree P≤89000*affineDegree I∧76≤v) ∨
   (affineDegree I≤148500∧affineDegree P≤76600*affineDegree I))
  (hs:76≤ s)(hv:62≤v)(hf:37500≤r):Tangent D P:=by
 obtain⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩:=
  dQu (affineDegree_pos hi.ne_top) ha hz hv hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1<(affineHilbertFunction I n:ℚ):=by
  have hh:(c:ℚ)*((q:ℚ)+1)^2≤2*(affineHilbertFunction I n:ℚ):=by
   exact_mod_cast dQr.lower hd hc' hn' hm
  linarith only[hspace,hh]
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 obtain⟨L,hg,hg',hdg⟩:=dQt hip (Nat.cast_lt.mp (hsmall.trans_lt abw))
 have ad3:af2 B s v L k:=by
  have hk:3*n≤k*s:=hn.trans (Nat.mul_le_mul_left k (by omega))
  have hk':3*n≤k*v:=hn.trans (Nat.mul_le_mul_left k (by omega))
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  exact(agO (k:=3) (fun i:Fin 4=>show i.val≤3 by omega) L).mono (by omega)
 have hh:af1 D P j₁ L:=h.agJ ad3 (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht hg' hh (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg)
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
end UnitSurfaceTight
end
section

end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F:Type} [Field E] [Field F] {d:Derivation ℤ E E} {δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F} {M N:aeH E Coord}
 {T:Finset K} {f:Family} {ι:K →+* E} {u:E}
 {j:K→ Coord→E} {B:Box Coord}
 {s v l n y:ℕ} {a:ℚ} {P Q:Ideal (MvPolynomial Coord E)}
open Polynomial in
theorem Orbit.dQj (h:Orbit φ M d δ) (g:Orbit φ N d δ) (hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0) (b:f.bom) (ι:K →+* E) (u:E)
  (hy:b.d≤y) (hn:2*y≤n):
  φ (M.bpv d b ι u n y)=0↔φ (N.bpv d b ι u n y)=0:=by
 have hh (L₁:aeH E Coord) (hz:Orbit φ L₁ d δ):
   ajW φ L₁.D (b.anr ι u L₁.D (L₁.flow d) n) (b.ans ι u L₁.D (L₁.flow d) n)
    ((translate ι u b.P).map (af4 φ) -
     (translate ι u b.Q).map (af4 φ)*anG φ L₁.D (L₁.flow d) n)
    ((translate ι u b.R).map (af4 φ) -
     (translate ι u b.S).map (af4 φ)*anG φ L₁.D (L₁.flow d) n) n:=
  ⟨hz.denom,amz (fun _=>rfl) (anH hz.denom (L₁.flow d)) _ _,
   amz (fun _=>rfl) (anH hz.denom (L₁.flow d)) _ _⟩
 have he:y+b.d+(y-b.d)≤n:=by omega
 unfold aeH.bpv
 rw[(hh M h).alG he,(hh N g).alG he,h.dP8 g hv hc]
theorem Parallel.bpp (h:Parallel d P M N) (hp:Q.IsPrime) (hle:P≤Q)
  (hm:M.D∉Q) (hn:N.D∉Q) (ht:Tangent (M.differential d) Q)
  (hM:M.differential d M.D-M.D*M.R∈P) (hN:Normal d N) (hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0) (b:f.bom) (ι:K →+* E) (u:E)
  (hy:b.d≤y) (hlen:2*y≤n):
  M.bpv d b ι u n y∈Q↔N.bpv d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.agf hh ht hm' (by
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
 exact hδ.dQj hg hv hc b ι u hy hlen
end aaa
end
section CoupledOrbitRank
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
noncomputable section
namespace aaa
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
variable [Algebra k F] [Infinite E]
theorem dP4.dP6
  (g:dP4 φ b ι (ν Polynomial.X) (agF d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀) (hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hW:(agF d R).Small W s) (hw:∀j,j≠0→1≤W j) (hs:0<s)
  (hR:R∈RingHom.ker φ) (hR':aeU k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((agF d R).differential d)
   ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) m)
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
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]
end aaa
end
end CoupledOrbitRank
section UnitQuinticTangent
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem dQh [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:avf B D T j s v) (hz:affineDegree P≤40000)
  (hs:76≤ s) (hv:62≤v) (hf:37500≤r) (hl:l≤r)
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
theorem Trace.dQc [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 37500)
  {i:Coord} (hjet:afR f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.agK≤75541)
  (hs:76≤ s) (hv:62≤v₀) (hs':s≤630) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤170640) (extra:v₀<76→s≤547∧affineDegree G≤148500) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤316)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.bpv d b ι u n r.x∉G)
  (hstill:af1 (M.differential d) D (540*(r.x-18880)) (M.bpv d b ι u n r.x)):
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
 have hlen:540*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75541*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.dQh hc hz hs hv (by decide) (by omega) hjet.values
 let budget:ℕ:=if 76≤v₀ then 89000 else 76600
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.dQp hc hp hd hle ht hgd
    (le_of_not_ge hz) (by
     unfold budget at hmid
     split at hmid
     · exact Or.inl ⟨by simpa using hmid,by omega⟩
     exact Or.inr ⟨(extra (by omega)).2,by simpa using hmid⟩) hs hv (by decide)
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤540*t*budget:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  by_cases h:76≤v₀
  · rw[show budget=89000 by simp[budget,h]]
    exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  rw[show budget=76600 by simp[budget,h]]
  exact(acP hh).trans ((Nat.mul_le_mul hw (extra (by omega)).1).trans (by omega))
 calc
  _≤((540*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((540*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end aaa
end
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
theorem Trace.dQa (h:Trace B₀ D T j₀ l s v₀ 37500)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D) (hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T 285)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:0<v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[aaa.agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤37500 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:dP4 φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.dP6 hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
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
end aaa
end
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
variable {L:MvPolynomial Coord E}
/-- A prime below D containing every short relation must contain U if
it is a factor of a separable short relation R and U lies in D. -/
theorem bpy {I:Ideal (MvPolynomial Coord E)} (hI:I.IsPrime) (hi:I≤D)
  (hgen:∀F∈D,aeU k F→F∈I)
  (hu:U∈D) (hr:R∈D) (hp:pderiv 3 R∉D) (hs:aeU k R)
  (h:aeU k U∨U∣R):U∈I:=by
 rcases h with h|⟨g,hg⟩
 · exact hgen _ hu h
 have hm:=hgen _ hr hs
 rw[hg] at hm hp
 apply(hI.mem_or_mem hm).resolve_right
 intro he
 apply hp
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact D.add_mem (Ideal.mul_mem_right _ _ hu) (Ideal.mul_mem_right _ _ (hi he))
theorem Trace.dP9 [CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀) (hι:ι=(afd E).comp κ₀) (hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hmax:r.agK≤75541) (hl:l≤22000) (h3:3∣l) (ha:l*v₀≤B₀.a)
  (hs:76≤ s) (hv:62≤v₀) (hs':s≤630)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤170640) (extra:v₀<76→s≤547∧affineDegree G≤148500)
  {M:aeH E Coord} (h₀:M.value=0)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hM:Normal d M) (hcros:Parallel d G M (agF d R))
  (hsp:(agF d R).Small B₀.T 285)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤316)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U}) (hV':V∈G)
  (hRk:aeU k R) (hUk:aeU k U∨U∣R) (hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((agF d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D) (h:Trace B₀ D (agn D T j₀) j₀ l s v₀ 37500)
  (hnc:M.bpv d b ι (ν Polynomial.X) n r.x∉G)
  (hstill:af1 (M.differential d) D (540*(r.x-18880))
   (M.bpv d b ι (ν Polynomial.X) n r.x)):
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
 have hmD:M.D∉D:=fun h'=>(hm y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ h')
 have hsD:(agF d R).D∉D:=fun h'=>(hreg' y hy).unit (by rw[←aeval_eq_eval];exact hz _ h')
 obtain⟨hc,hc'⟩:=h.dQc hj h₀ (fun z hz=>hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd extra hle
  ht hU hU' hU'' hdeg hR hR' hnc hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 have htD:=hcros.tangent h.prime hle hmD hc'
 obtain⟨hb₀,hx,_⟩:=hr.aay
 have hcD:=(hcros.bpp h.prime hle hmD hsD hc' (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (aaa.agH d R)
  (show M.value=(agF d R).value from h₀)
  hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
 refine h.dQa hj (hle hR) hrd hreg' hsp htD hcD
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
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
section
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
variable {R:MvPolynomial Coord E} {c:ℚ} {m:ℕ}
variable {H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem afQ.dQd [CharP E p] [Infinite E]
  (h:afQ B P T j s v l c m) (hs:af0 B l s v) (hc:avf B D T j s v)
  (hp:10000<p) (hr:18000≤ m)
  (hH:H∈P) (hH':pderiv 3 H∉P) (hb:H.totalDegree≤316)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤540∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=h.avw hs hc (F:=H) (n:=10000)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤210
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤210:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤316:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤540:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem afQ.dQb [CharP E p] [Infinite E]
  (h:afQ B P T j s v l c m) (hs:af0 B l s v) (hp:10000<p)
  (hr:18000≤ m)
  {M:aeH E Coord} (hQ:Law Q 3 b w)
  (h₁:M.Small B.S s) (h₂:M.Small B.T v) (hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P) (hH':pderiv 3 Q∉P) (bmax:b≤316)
  (hR:R∈P) (hR':Prime R) (hR'':R.totalDegree≤316)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤540 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.dQd hs (aeH.aga h₁ h₂ hx) hp hr hH hH'
  (hQ.agv.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end aaa
end
end
/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 18000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCut of JetData.graph_reduced.
-/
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
variable {Z₀:MvPolynomial Coord (Polynomial k)} {w₀ h₀:ℕ}
end aaa
end
section GraphGuardProof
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
structure dP3 (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.bom) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:bon) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) 18000
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 285
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).bpv d basis ι u n r.x∈P
theorem dP3.agB (h:dP3 P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (dP4 φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[aaa.agH,map_mul])
 have hl':=h.agl.scale
 have h₁:(2:ℚ)≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.aay.2.2.2.1
  exact_mod_cast (show 2*l≤r.c+1 by omega)
 have h₂:(1:ℚ)/2≤(18000:ℚ)/l:=by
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
section
noncomputable section
namespace aaa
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
theorem dQe (c r l q v:ℕ) (L C₀:ℚ)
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
theorem dP3.closed (h:dP3 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:18000≤18000:=by decide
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
 apply dQe _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
end
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem dQf [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (he:af0 B l s v) (hs:76≤ s) (hmax:s≤630) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:188≤ s) (hb':b≤316) (hw:w≤145) (hwv:62≤v)
  (mode:(2*(b-1)≤ s∧2*(w-3)+1≤v)∨(315≤ s∧141≤v))
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:abo Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,af2 B s v L 161 ∧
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
 have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 161:=by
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
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤161*v:=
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
end UnitQuinticTangent
end
section
/- The polynomial footprint and curve window are adapted from espitau #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17SurfaceSquareGroup. -/
section UnitOrchardSquare
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem nLh{a b:ℚ}(ha:0<a)(ha':a≤180900)
  (hb:40000≤b)(hv:165≤v)
  (ht:b≤160000*a):
  ∃n c q k j:ℕ,3*n≤k*(min 165 v)∧k+j≤25200∧0<c∧3*c+q≤n ∧
   2*((c:ℚ)-1)<a∧(n:ℚ)*a<j*b∧2*((n:ℚ)*b+1)<c*((q:ℚ)+1)^2:=by
 let m:= ⌈a/2⌉₊
 have hm:a/2≤(m:ℚ):=Nat.le_ceil _
 have hx:2*((m:ℚ)-1)<a:=by
  have:=Nat.ceil_lt_add_one (by positivity:0≤a/2)
  change (m:ℚ)<_ at this
  linarith
 have hu:0< m:=Nat.ceil_pos.mpr (by positivity)
 have hl:m≤90450:=Nat.ceil_le.mpr (by push_cast;linarith)
 by_cases hhi:1000*a≤b
 · refine⟨1170000,m,895000,21500,1200,by omega,by decide,hu,by omega,hx,?_,?_⟩
   · push_cast;linarith
   push_cast;linarith
 let t:=min 10000 ⌊835*b/a⌋₊
 have ht:t≤10000:=min_le_left _ _
 have hta:(t:ℚ)*a≤835*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:180≤(t:ℚ):=by
  have hh:(180:ℚ)≤835*b/a:=(le_div_iff₀ ha).mpr (by linarith)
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
 refine⟨18*t,min m t,12*t,3400,15200,by omega,by decide,by omega,by omega,?_,?_,?_⟩
 · have hh:(↑(min m t):ℚ)≤ m:=Nat.cast_le.mpr (min_le_left m t)
   linarith
 · push_cast;linarith
 have hc:b+1<2*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 have h₁:=mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)
 have h₂:(0:ℚ)≤(min m t:ℕ):=Nat.cast_nonneg _
 have h₃:(0:ℚ)≤(t:ℚ)*(min m t:ℕ):=by positivity
 have h₄:(0:ℚ)≤(t:ℚ)^2*(min m t:ℕ):=by positivity
 linarith only[hlo,h₁,h₂,h₃,h₄]
theorem nKQ[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)
  (ha:affineDegree I≤180900)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤160000*affineDegree I)
  (hs:165≤ s)(hv:165≤v)(hf:25200≤r):Tangent D P:=by
 obtain⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩:=
  nLh (affineDegree_pos hi.ne_top) ha hz hv hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1<(affineHilbertFunction I n:ℚ):=by
  have hh:(c:ℚ)*((q:ℚ)+1)^2≤2*(affineHilbertFunction I n:ℚ):=by
   exact_mod_cast dQr.lower hd hc' hn' hm
  linarith only[hspace,hh]
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 obtain⟨L,hg,hg',hdg⟩:=dQt hip (Nat.cast_lt.mp (hsmall.trans_lt abw))
 have ad3:af2 B s v L k:=by
  have hk:3*n≤k*s:=hn.trans (Nat.mul_le_mul_left k (by omega))
  have hk':3*n≤k*v:=hn.trans (Nat.mul_le_mul_left k (by omega))
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  exact(agO (k:=3) (fun i:Fin 4=>show i.val≤3 by omega) L).mono (by omega)
 have hh:af1 D P j₁ L:=h.agJ ad3 (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht hg' hh (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg)
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
end UnitOrchardSquare
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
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
theorem Trace.nLu [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 37500)
  {i:Coord} (hjet:afR f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.agK≤75541)
  (hs:350≤ s) (hv:165≤v₀) (hs':s≤600) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤180900) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤335)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.bpv d b ι u n r.x∉G)
  (hstill:af1 (M.differential d) D (540*(r.x-18880)) (M.bpv d b ι u n r.x)):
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
 have hlen:540*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75541*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.dQh hc hz (by omega) (by omega) (by decide) (by omega) hjet.values
 let budget:ℕ:=160000
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.nKQ hc hp hd hle ht hgd (le_of_not_ge hz) (by simpa[budget] using hmid)
    (by omega) (by omega) (by decide)
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤540*t*budget:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  unfold budget
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((540*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((540*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end aaa
end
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
theorem Trace.nG0 (h:Trace B₀ D T j₀ l s v₀ 37500)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D) (hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T 285)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:0<v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[aaa.agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤37500 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:dP4 φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.dP6 hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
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
end aaa
end
noncomputable section
namespace aaa
section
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
variable {L:MvPolynomial Coord E}
theorem Trace.bpq [CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀) (hι:ι=(afd E).comp κ₀) (hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hmax:r.agK≤75541) (hl:l≤22000) (h3:3∣l) (ha:l*v₀≤B₀.a)
  (hs:350≤ s) (hv:165≤v₀) (hs':s≤600)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤180900)
  {M:aeH E Coord} (h₀:M.value=0)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hM:Normal d M) (hcros:Parallel d G M (agF d R))
  (hsp:(agF d R).Small B₀.T 285)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤335)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U}) (hV':V∈G)
  (hRk:aeU k R) (hUk:aeU k U∨U∣R) (hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((agF d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D) (h:Trace B₀ D (agn D T j₀) j₀ l s v₀ 37500)
  (hnc:M.bpv d b ι (ν Polynomial.X) n r.x∉G)
  (hstill:af1 (M.differential d) D (540*(r.x-18880))
   (M.bpv d b ι (ν Polynomial.X) n r.x)):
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
 have hmD:M.D∉D:=fun h'=>(hm y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ h')
 have hsD:(agF d R).D∉D:=fun h'=>(hreg' y hy).unit (by rw[←aeval_eq_eval];exact hz _ h')
 obtain⟨hc,hc'⟩:=h.nLu hj h₀ (fun z hz=>hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hnc hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 have htD:=hcros.tangent h.prime hle hmD hc'
 obtain⟨hb₀,hx,_⟩:=hr.aay
 have hcD:=(hcros.bpp h.prime hle hmD hsD hc' (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (aaa.agH d R)
  (show M.value=(agF d R).value from h₀)
  hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
 refine h.nG0 hj (hle hR) hrd hreg' hsp htD hcD
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=bpy hjp hjd hgen (hle hU') (hle hR) hrd hRk hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:bon} {basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
variable {R:MvPolynomial Coord E} {c:ℚ} {m:ℕ}
variable {H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem afQ.nLv [CharP E p] [Infinite E]
  (h:afQ B P T j s v l c m) (hs:af0 B l s v) (hc:avf B D T j s v)
  (hp:10000<p) (hr:18000≤ m)
  (hH:H∈P) (hH':pderiv 3 H∉P) (hb:H.totalDegree≤335)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤540∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=h.avw hs hc (F:=H) (n:=10000)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤210
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤210:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤335:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤540:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem afQ.bpr [CharP E p] [Infinite E]
  (h:afQ B P T j s v l c m) (hs:af0 B l s v) (hp:10000<p)
  (hr:18000≤ m)
  {M:aeH E Coord} (hQ:Law Q 3 b w)
  (h₁:M.Small B.S s) (h₂:M.Small B.T v) (hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P) (hH':pderiv 3 Q∉P) (bmax:b≤335)
  (hR:R∈P) (hR':Prime R) (hR'':R.totalDegree≤335)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤540 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.nLv hs (aeH.aga h₁ h₂ hx) hp hr hH hH'
  (hQ.agv.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end
end aaa
end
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
variable {Z₀:MvPolynomial Coord (Polynomial k)} {w₀ h₀:ℕ}
end aaa
end
section GraphGuardProof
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
structure bpo (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.bom) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:bon) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) 18000
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 285
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).bpv d basis ι u n r.x∈P
theorem bpo.agB (h:bpo P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (dP4 φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[aaa.agH,map_mul])
 have hl':=h.agl.scale
 have h₁:(2:ℚ)≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.aay.2.2.2.1
  exact_mod_cast (show 2*l≤r.c+1 by omega)
 have h₂:(1:ℚ)/2≤(18000:ℚ)/l:=by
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
theorem bpo.closed (h:bpo D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:18000≤18000:=by decide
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
 apply dQe _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem bpt [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (he:af0 B l s v) (hs:76≤ s) (hmax:s≤600) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:350≤ s) (hb':b≤335) (hw:w≤145) (hwv:165≤v)
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:abo Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,af2 B s v L 161 ∧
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
 have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 161:=by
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
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤161*v:=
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
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem afR.dSP
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:2379734000000*v₀^2*R.totalDegree<T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(agF d R).Small Fin.val v₀)(hv₀:0<v₀):
  (agF d R).bpv d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 intro hc
 have hp:=Ideal.isPrime_span_singleton_of_prime hq
 have hd:dim (Ideal.span {R})=3:=by
  have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  exact Nat.succ.inj hh
 have hs (z:K) (hz:z∈T):j₀ z∈zeroLocus E (Ideal.span {R}):=by
  intro F hF
  rw[aeval_eq_eval]
  exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
 have hm (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (h.aeW z hz).agj (hv z hz) (ha z hz)
 have ht':Tangent ((agF d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[avK];exact Ideal.zero_mem _)
 have hn:=hb.length
 have hx:=hr.aay.2.2.1
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.dRI rfl hm hr (by omega) hp ht₀ hs ht'
  (by rw[agH,sub_self];exact Ideal.zero_mem _) hc
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ e
  exact agw fun i=>e i (g.orbit.lower i)
 have hG:R∈RingHom.ker φ:=he ▸ Ideal.mem_span_singleton_self R
 have hd':dim (RingHom.ker φ)=3:=he ▸ hd
 have hg:=g.covered (afd E) hbase h rfl hm hseen (by rwa[←he]) hx (by omega)
 let L:=(affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hl:0<L:=leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hu:=g.agG (m:=2) hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
  hW (fun i hi=>by omega) hv₀ hG hR (awX hG hR hq.ne_zero) hd'
  (e:=10001*L/10000) (by change L<10001*L/10000;linarith)
  (a:=6938000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hg
 have hh:=hg.nbc hp hs ha hu
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 have hh':(T.card:ℚ)≤2379734000000*(v₀:ℚ)^2*R.totalDegree:=by
  rw[←he']
  convert hh using 1<;>ring
 exact(not_lt_of_ge hh') (by exact_mod_cast ht)
end aaa
end
end
section
noncomputable section
namespace aaa
/-- Integer inequalities sufficient for a surface estimate after discarding
    singular samples. The tangent test depends on the vertical speed. -/
structure bGk(b s t agx extra steps limit:ℕ):Prop where
 positive:0<steps
 small:steps<2130706433
 tangent:b*((37212*37212+2*37212)*s)≤ steps*limit
 vertical:3*limit≤49200*t
 agE:(extra≤1240∧steps*1240≤extra*21000000) ∨
  (1240≤extra∧steps≤21000000+(extra-1240)*12128)
 cost:(1≤extra∧7770000000+118040*(extra-1)≤agx^2) ∨
  (1240≤extra∧89000^2+118040*(extra-1240)≤agx^2)
structure dRE(r:bon) (d b s t agx extra steps limit:ℕ):Prop where
 ticket:bGk b s t agx extra steps limit
 upper:(r.c+1)*(r.agK+extra)≤agx^2
 agE:r.wt d+steps≤(r.x-18880)*(r.agK+extra)
variable{r:bon}{b s t agx extra steps limit d l:ℕ}
theorem bGk.aK5(h:bGk b s t agx extra steps limit)(hr:r.Valid d):
  dRE r d b s t agx extra steps limit:=by
 obtain⟨_,hx,_,_,hc,_⟩:=hr.aay
 obtain⟨hh,_,hp,_⟩:=hr.af7
 have hs:=hr.amH
 refine⟨h,?_,?_⟩
 · rcases h.cost with ⟨he,hcst⟩ | ⟨he,hcst⟩
   · have h₁:=Nat.mul_le_mul_right (extra-1) hc
     rw[Nat.mul_sub,Nat.mul_one] at h₁
     rw[Nat.mul_add]
     omega
   have hp':=hr.anc
   have h₁:=Nat.mul_le_mul_right (extra-1240) hc
   rw[Nat.mul_sub] at h₁
   rw[Nat.mul_add] at hp' ⊢
   omega
 rw[mul_comm r.agK] at hh
 rw[Nat.mul_add] at hs ⊢
 rcases h.agE with ⟨he,hs'⟩ | ⟨he,hs'⟩
 · let x:=r.x-18880
   let r₁:=x*r.agK-r.wt d
   have hg:21000000≤r₁+x*1240:=by unfold r₁ x;omega
   have h₁:=hs'.trans (Nat.mul_le_mul_left _ hg)
   rw[mul_add,mul_comm extra r₁,←mul_assoc,mul_comm extra x] at h₁
   have h₂:=Nat.mul_le_mul_left r₁ he
   change r.wt d+steps≤x*r.agK+x*extra
   have h₃:r.wt d+r₁=x*r.agK:=by unfold r₁ x;omega
   omega
 have hx':12128≤r.x-18880:=by omega
 have h₂:=Nat.mul_le_mul_left (r.x-18880) he
 have h₁:=Nat.mul_le_mul_right (extra-1240) hx'
 rw[mul_comm 12128,Nat.mul_sub (r.x-18880)] at h₁
 omega
theorem dRE.ags(h:dRE r d b s t agx extra steps limit):
  ((r.c+1:ℚ)/l)*((↑(r.agK+extra:ℕ):ℚ)/l)≤(agx:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
end aaa
end
end
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{agx extra steps limit:ℕ}
theorem afQ.dRJ{c:ℚ}(h:afQ B₀ D T j₀ s v₀ l c (r.agK+extra)):
  afQ B₀ D T j₀ s v₀ l c r.agK:=by
 refine⟨h.prime,h.dim_eq,h.agI,h.scale,h.left,h.right,h.pos,h.avr,?_⟩
 intro h'
 apply h.agd
 exact af5 h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (amq h.dim_eq.le))
theorem afQ.nbh[CharP E 2130706433]
  (spec:dRE r b.d b₀ s v₀ agx extra steps limit)
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 3 n)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hs:af0 B₀ l s v₀)(h₁:M.Small B₀.S s)
  (h₂:M.Small B₀.T v₀)
  (hv:M.value=0)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤42)
  (hsep:pderiv 3 R∉D)(hzero:Tangent (M.differential d) (Ideal.span {R}))
  (hf:M.bpv d b ι u n r.x∉Ideal.span {R}):
  Tangent (M.differential d) D∧M.bpv d b ι u n r.x∈D:=by
 let M₀:=M
 let Q:=M₀.bpv d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.bpv _ _ _ _ h' hn,h₂.bpv _ _ _ _ h' hn⟩
 have hw:18880<r.x:=by omega
 have he:=spec.agE
 generalize hδ:(18880:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D steps Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.bpv hm hv b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨?_,hQ 0 spec.ticket.positive⟩
 have hvert:=spec.ticket.vertical
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤limit
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) (by decide) (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤limit:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 49200:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.agJ ht' (t:=1) (by decide) (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.ticket.small
 have hd:Q.totalDegree≤(37212*37212+2*37212)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:r.x≤37212:=hr.aay.2.2.1.trans (by decide)
  have hw':r.wt b.d≤37212*37212+2*37212:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(acP ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*limit:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.ticket.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.ticket.positive))
end aaa
end
end
section
noncomputable section
namespace aaa
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
variable{R:MvPolynomial Coord E}{c:ℚ}
structure nbe(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.bom)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:bon)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) r.agK
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T (7*v)
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).bpv d basis ι u n r.x∈P
theorem nbe.agB(h:nbe P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.agK):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (dP4 φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.agK:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem nbe.closed(h:nbe D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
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
 have hu:Cap (af9 k g.A g.B) 2 (204000*((7*v₀:ℕ):ℚ)*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by omega) h.law hR hcut h.agl.dim_eq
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
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply agz _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
section
theorem aeH.Small.nbg{E:Type} [Field E]{M:aeH E (Fin 4)}
  {W:Fin 4→ℕ}{s v:ℕ}(h:M.Small W s)(hv:s≤v):M.Small W v:=
 ⟨h.denom.mono hv,h.rate.mono hv,fun i=>(h.acz i).mono (Nat.add_le_add_left hv _),h.start.trans hv⟩
end
end aaa
end
end
section

end
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{agx extra steps limit:ℕ}
theorem afR.nbf[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)
  (ht:2379734000000*w₀^2*b₀<T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s v₀)(hs':v₀≤ s)
  (hdeg:R.totalDegree≤b₀)(hmax:b₀≤42)
  (hW:(agF d R).Small Fin.val w₀)(hw₀:0<w₀)(hw:w₀≤7*v₀)
  (hquick:∀z∈T,M.Regular d (j₀ z))(hm:M.value=0)
  (hp₁:M.Small B₀.S s)(hp₂:M.Small B₀.T v₀)
  (hpar:Parallel d (Ideal.span {R}) M (agF d R))
  (hnorm:M.differential d M.D-M.D*M.R∈Ideal.span {R})
  (hzero:Tangent (M.differential d) (Ideal.span {R}))
  (ticket:bGk b₀ s v₀ agx extra steps limit):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((agx:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have ht':=(Nat.mul_le_mul_left (2379734000000*w₀^2) hdeg).trans_lt ht
 have hf:=h.dSP hb hr ht₀ ht' hq hR hv ha hW hw₀
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have htβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hzero':M.value=(agF d R).value:=hm
 have hc':=M.afe hquick (by rw[hm];exact h.init) h.constant h.unit h.char h.ae6
  h.inside h.inj hs.pos hp₁ hp₂ hs.horizontal hs.vertical
 have hcurve:aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.dRH hr (by omega) (by omega) ?_
  simpa only[aeH.flow,hm,eval_X] using h.values
 have spec:=ticket.aK5 hr
 refine aeR.mono ?_ (spec.ags (l:=6))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':M.D∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.aay;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:M.D∉P)
   (htan:Tangent (M.differential d) P):
   M.bpv d b ι (ν Polynomial.X) n r.x∈P↔
   (agF d R).bpv d b ι (ν Polynomial.X) n r.x∈P:=
   hpar.bpp hp hhP hf₀ (hp.mul_notMem hu hu) htan
    hnorm (agH d R) hzero' h.char b ι _ hb' (by omega)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.nbh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hs hp₁ hp₂ hm hs' hD' hq hdeg hmax hsep hzero haux
 have hI:nbe D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.dRJ,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW.nbg hw,hpar.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index (by decide)
  (by decide) hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
end aaa
end
end
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP Plane
variable{p e₀ m₀ c₀:ℕ}
def bGe(R:MvPolynomial Coord E)(d:Derivation ℤ E E)
  (J:K→ Coord→E)(T:Finset K)(s t:ℕ):Prop:=
 ∃M:aeH E Coord,(∀z∈T,M.Regular d (J z))∧M.value=0 ∧
  M.Small (fun _=>1) s∧M.Small Fin.val t ∧
  Parallel d (Ideal.span {R}) M (agF d R)∧Normal d M ∧
  Tangent (M.differential d) (Ideal.span {R})
theorem bGe.rate[CharP E 2130706433]
  (run:bGe R d j₀ T s v₀)
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)
  (ht:2379734000000*(2*(w₀-3)+1)^2*b₀<T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s v₀)(hs':v₀≤ s)
  (hdeg:Law R 3 b₀ w₀)(hmax:b₀≤42)(hw:2*(w₀-3)+1≤7*v₀)
  (ticket:bGk b₀ s v₀ p e₀ m₀ c₀):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((p:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨M,hh,hm,h₁,h₂,hpar,hnorm,hzero⟩:=run
 exact h.nbf hb hr ht₀ ht hq hR hv ha hs hs' hdeg.agv hmax
  (hdeg.second (by rfl)) (by omega) hw hh hm (by rw[hs.first];exact h₁)
  (by rw[hs.second];exact h₂) hpar (by rw[show _=_ from hnorm,sub_self];exact Ideal.zero_mem _) hzero ticket
variable(hj:afR f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
include hj hv ha
theorem bGe.agv(hdeg:Law R 3 b₀ w₀)(hs:0<s)(hs':2*(b₀-1)≤ s)
  (hw:2*(w₀-3)+1≤v₀):bGe R d j₀ T s v₀:=
 ⟨agF d R,fun z hz=>(hj.aeW z hz).agj (hv z hz) (ha z hz),
  rfl,hdeg.first hs hs',hdeg.second hw,fun _=>by rw[sub_self];exact Ideal.zero_mem _,
  agH d R,Tangent.principal (by rw[avK];exact Ideal.zero_mem _)⟩
theorem bGe.linear(hdeg:Law R 3 b₀ w₀)(hs:0<s)(hs':b₀-1≤ s)
  (hw:w₀-3+1≤v₀)(h₃:pderiv 3 (pderiv 3 R)=0):
  bGe R d j₀ T s v₀:=by
 refine⟨simple R d,fun z hz=>aPQ (hj.aeW z hz) (hv z hz) (ha z hz) h₃,
  rfl,aPR (abo.acJ hdeg.agv) (adL 3) hs' hs,
  aPR hdeg.index (adK 3) hw (Nat.zero_le _),
  m5e d R _,m5d h₃ d,Tangent.principal ?_⟩
 change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
 rw[Implicit.an5];exact Ideal.zero_mem _
theorem bGe.c7a{F₀ G₀:MvPolynomial Coord E}
  (hq:adJ d R F₀ G₀ s v₀)(hh:∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0):
  bGe R d j₀ T s v₀:=
 ⟨aek d F₀ G₀,fun z hz=>hq.afs (hj.aeW z hz) (hv z hz) (ha z hz) (hh z hz),
  rfl,hq.first,hq.second,hq.parallel,hq.normal,hq.invariant⟩
end aaa
end
end
section
noncomputable section
namespace aaa.aap.nb1
open aaf Gauge abm Finset Module
open scoped Classical Pointwise
open MvPolynomial abk.Geometry abk.Protocol aeP aae Plane
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP E 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {b:ℕ}{d:Derivation ℤ E E}
theorem nb3(hc:H.degreeOf 3=2)(hw:abo Fin.val 6 H):
  aag.aeA H=2∨aag.aeA H=3:=by
 have hl:H.degreeOf 3≤aag.aeA H:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ht:Finsupp.weight aag.tag x≤aag.aeA H:=
   Finset.le_sup (f:=Finsupp.weight aag.tag) hx
  rw[aag.aem] at ht
  omega
 have hr:aag.aeA H≤3:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:adI.ord x≤6:=hw x hx
  rw[adI.ad8] at ht
  rw[aag.aem]
  omega
 omega
theorem ae2(hh:aag.aeA H=2):
  (middle H^2-pderiv 3 (pderiv 3 H)*acM H).degreeOf 2≤2:=by
 have hw:abo aag.tag 2 H:=Finset.sup_le_iff.mp hh.le
 obtain⟨ha,hb,hc⟩:=acL hw (by decide)
 have he:abo aag.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*acM H):=by
  rw[sq]
  exact(hb.mul hb).sub (ha.mul hc)
 apply degreeOf_le_iff.mpr
 intro ν hν
 have hh:=he ν hν
 rw[aag.aem] at hh
 omega
def nb0(b s t:ℕ):Prop:=
 (s=3*b-5∧t=2)∨(s=2*b-5∧t=3)∨(s=3*b-10∧t=3)
def Directed(φ:MvPolynomial Coord E →ₐ[E] Φ)(d:Derivation ℤ E E)
  (H:MvPolynomial Coord E)(ok:ℕ→ℕ→ Prop):Prop:=
 ∃δ:Derivation ℤ Φ Φ,aeO φ H d δ ∧
  (Plane.Multiplicity φ δ 2 ∨
   (Plane.Multiplicity φ δ 1∧ ∃R V s t,adJ d H R V s t∧ok s t))
theorem nb2(hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:12≤b)(hu:b≤39)(hb:H.totalDegree≤b)
  (hw:abo Fin.val 6 H):
  Directed φ d H (nb0 b):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=afb hφ hf d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨δ,hd,.inl hm⟩
 refine⟨δ,hd,.inr ⟨Plane.single φ δ,?_⟩⟩
 have h₁:pderiv 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh h₁ (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.ae9 hd hsep
 rcases nb3 hc hw with hp|hp
 · obtain⟨R,V,s,t,hq,hst⟩:=hflow.quick hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hb (by omega) hu (ae2 hp)
   exact⟨R,V,s,t,hq,hst.imp_right Or.inl⟩
 obtain⟨R,V,hq⟩:=hflow.cubic hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hb (by omega) hu hl hp
 exact⟨R,V,_,_,hq,.inr (.inr ⟨rfl,rfl⟩)⟩
theorem aeY(hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤39)(hb:H.totalDegree≤b)
  (hw:abo Fin.val 7 H)(hW:aab.width H=7):
  Directed φ d H (fun s t=>s=3*b-5∧t=4):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=afb hφ hf d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨δ,hd,.inl hm⟩
 refine⟨δ,hd,.inr ⟨Plane.single φ δ,?_⟩⟩
 have h₁:pderiv 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh h₁ (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.ae9 hd hsep
 obtain⟨R,V,hq⟩:=hflow.aec hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hb hW hl hu
 exact⟨R,V,_,_,hq,rfl,rfl⟩
end aaa.aap.nb1
end
end
section
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
variable{p e₀ m₀ c₀:ℕ}
theorem dSg(h:Full family J H b u₁ I₀)(g:bGa k₀ family J)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hs:0<t)(hs':t<s)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:aeU k₀ H)(hmax:b≤42)(hw:2*(u₁-3)+1≤7*t)
  (run:bGe H g.d J I₀ s t)(ticket:bGk b s t p e₀ m₀ c₀):
  ∃(B:Box Coord) (ξ:K→abn Φ),Tile B s t ∧
   aeT B H φ b u₁ 6 I₀ J ξ ((p:ℚ)^2) (118040/6):=by
 obtain⟨B,hB⟩:=afH hs hs'
 have hj:=g.afc h.inside
 have hm:=h.model hB.toRoom
 have hv:=run.rate hj g.properties g.afn ht₀ ht h.prime hR h.afN he
  hB.speed hs'.le hm.law hmax hw ticket
 have h₁:∀z∈I₀,H∈afE (J z) 1:=fun z hz=>by
  rw[afF,aeval_eq_eval];exact h.afN z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 obtain⟨M,hq,hm',h1,h2,_⟩:=run
 have hc':=M.afe hq (by rw[hm'];exact hj.init) hj.constant hj.unit hj.char hj.ae6
  hj.inside hj.inj hB.speed.pos (by rw[hB.speed.first];exact h1)
   (by rw[hB.speed.second];exact h2) hB.speed.horizontal hB.speed.vertical
 have hb:=g.afn.aay
 have hc:aeR (B.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.dRH g.afn (by omega) (by omega) ?_
  simpa only[aeH.flow,hm',eval_X] using hj.values
 have hn:g.rate.c≤118040:=by omega
 have hT:B.aeS H I₀ J (fun _=>1) ((p:ℚ)^2/(6:ℚ)^2) (118040/(6:ℚ)):=
  ⟨h.prime,hB.toStandard,h₁,h₂,hv,hc.mono (by gcongr;exact_mod_cast hn),by positivity,by positivity⟩
 obtain⟨v,hv⟩:=afa (A₀:=((p:ℚ)^2)) (l₀:=6) hφ hf hm
  (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
end aaa.aap
end
end
section
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
structure ai8 where
 q:ℕ
 s:ℕ
 t:ℕ
 mult:ℕ
 aaN:ℕ
 agx:ℕ
deriving DecidableEq
namespace ai8
structure anJ(b u:ℕ) (row:ai8):Prop where
 positive:0<row.t
 bn4:row.t<row.s
 maximum:b≤42
 speed:2*(u-3)+1≤7*row.t
 ticket:∃e m c,bGk b row.s row.t row.agx e m c
def nbS(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)(row:ai8):Prop:=
 (∃δ:Derivation ℤ Φ Φ,aeO φ H d δ∧Plane.Multiplicity φ δ row.mult) ∧
 aab.width H≤row.q ∧
 ((row.aaN=1∧pderiv 3 (pderiv 3 H)=0)∨row.aaN=2) ∧
 bGe H d J I₀ row.s row.t
theorem nbS.gb5{row:ai8}
  (h:Full family J H b u₁ I₀)(g:bGa k₀ family J)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:aeU k₀ H)(fit:nbS φ H g.d J I₀ row)(ok:anJ b u₁ row):
  ∃(B:Box Coord) (ξ:K→abn Φ),Tile B row.s row.t ∧
   aeT B H φ b u₁ 6 I₀ J ξ ((row.agx:ℚ)^2) (118040/6):=by
 obtain⟨e,m,c,hc⟩:=ok.ticket
 exact dSg h g hφ hf ok.positive ok.bn4 he ht₀ ht hR ok.maximum ok.speed fit.2.2.2 hc
theorem nbT(hw:abo Fin.val u₁ H)(hu:u₁≤7)
  (h₂:pderiv 3 (pderiv 3 H)≠0):H.degreeOf 3=2:=by
 have ha:=degreeOf_pderiv_le_sub_one 3 H
 have hb:=Plane.acX h₂
 have hc:H.degreeOf 3≤2:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ho:adI.ord x≤u₁:=hw x hx
  rw[adI.ad8] at ho
  omega
 omega
end ai8
end aaa.aap
end
end
section
noncomputable section
namespace aaa.aap.ai8
open aaf Gauge abk.Geometry
variable{row:ai8}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
def bn2(row:ai8)(b u a w:ℕ):ℚ:=
 (row.agx:ℚ)^2*aae.mixed row.s row.t b u a w
theorem bn5(row:ai8){B:Box (Fin 4)}
  (hB:Tile B row.s row.t)(b u a w:ℕ):
  ticket B 6 b u ((row.agx:ℚ)^2) a w=bn2 row b u a w:=by
 unfold ticket aaa.aeP.charge bn2
 rw[hB.x,hB.y]
 unfold aae.mixed
 push_cast
 ring
def aaL(row:ai8)(b u a w:ℕ):ℕ:=
 row.agx^2*row.t*((6*u*a+6*w*b)*row.t+12*u*w*row.s-11*u*w*row.t)
def aav(row:ai8)(b u a w:ℕ):ℕ:=
 (aaL row b u a w+35999999)/36000000
def both(row:ai8)(b u a w l:ℕ):ℕ:=2*l*aav row b u a w
def aaE(row:ai8)(b u l:ℕ):ℕ:=l*aav row b u (b-1) (u-2)
private theorem bn1(ok:anJ b u row)(a w:ℕ):
  (aaL row b u a w:ℚ)=36*bn2 row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.bn4.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold aaL bn2
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
private theorem bn3(ok:anJ b u row)(a w:ℕ):
  bn2 row b u a w≤1000000*(aav row b u a w:ℚ):=by
 have he:=bn1 ok a w
 have hh:(aaL row b u a w:ℚ)≤36000000*(aav row b u a w:ℚ):=by
  exact_mod_cast (show aaL row b u a w≤36000000*aav row b u a w by unfold aav;omega)
 linarith only[he,hh]
def aaA(p m n t x y z r:ℕ):Bool:=
 decide (1096*(m+n*x)*(y*z)+t*(x*r)<p*(x*r)*(y*z))
def bnZ(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 let m:=both row b u a w l
 let n:=aaE row b u l
 decide (0<k∧1096*k<y∧y≤1096*l) &&
  aaA p (1096*(m+n)) n (39*1096*m*47205) y (y-1096*k) (38*y+40*1096*k) y &&
  aaA p (1096*(m+n)) n (39*1096*(m*row.aaN)*y) y (y-1096*k) ((38*y+40*1096*k)*e) y
private theorem aaB{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:aaA p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1096):=by
 simp only[aaA,decide_eq_true_eq] at h
 have he:1096*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def aal(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.bnX μ τ k*(τ-k))<p
/-- The two integer cuts give the two branches of the maximum defining κ. -/
private theorem slash(hk:0<k)(ha:1096*k<y)(he:0<e)
  (hc:aaA p (1096*(m+n)) n (39*1096*m*47205) y (y-1096*k) (38*y+40*1096*k) y=true)
  (hd:aaA p (1096*(m+n)) n (39*1096*(m*t)*y) y (y-1096*k)
   ((38*y+40*1096*k)*e) y=true):
  aal p m n k (1096/max 47205 ((t:ℚ)*y/e)) (y/1096):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=aaB hy (Nat.sub_pos_of_lt ha)
  (show 0<38*y+40*1096*k by positivity) hy hc
 have h₁:=aaB hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1096*k)*e by positivity) hy hd
 unfold Cut at h₀ h₁
 rw[Nat.cast_sub ha.le] at h₀ h₁
 push_cast at h₀ h₁
 have hpay:(1096:ℚ)*(m+n)/(y*(y/1096))=((m:ℚ)+n)/((y/1096)*(y/1096)):=by ring
 rw[hpay] at h₀ h₁
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1096:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1096:ℚ)/max 47205 ((t:ℚ)*y/e)≤1/40:=by
  have hm:(47205:ℚ)≤ max 47205 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 have hR:(y:ℚ)/1096-k=(y-1096*k)/1096:=by ring
 unfold aal
 rw[Gauge.bnX,ite_eq_left hsmall,Gauge.aaD,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₁
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
   field_simp
  <;>ring
private theorem abe(ok:anJ b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:aal p (both row b u a w l) (aaE row b u l) k μ τ):
  aaf.bnW l k μ τ (bn2 row b u a w) (bn2 row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.bnX μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.bnY μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*bn2 row b u a w≤1000000*(both row b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*bn2 row b u (b-1) (u-2)≤1000000*x*(aaE row b u l:ℚ):=by
  unfold aaE
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both row b u a w l:ℚ)+1000000*(τ+1)*(aaE row b u l:ℚ))/(τ*τ) =
   1000000*(((both row b u a w l:ℚ)+aaE row b u l)/(τ*τ)+(aaE row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both row b u a w l:ℚ)+aaE row b u l)/(τ*τ)+(aaE row b u l:ℚ)/τ+
  (both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem bn0(h:bnZ row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:anJ b u row):
  ∃μ τ κ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧47205≤κ∧κ*μ=1096 ∧
   κ*(μ*τ)≤y∧row.aaN*(μ*τ)≤e ∧
   aaf.bnW l k μ τ (bn2 row b u a w) (bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[bnZ,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 let κ:ℚ:=max 47205 ((row.aaN:ℚ)*y/e)
 have hκ:47205≤κ:=le_max_left ..
 have hκ':0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have hμ:0<1096/κ:=by positivity
 have hτ:(k:ℚ)<y/1096:=by
  have ha':(1096:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 refine⟨1096/κ,y/1096,κ,hμ,hk,hτ,?_,hκ,?_,?_,?_,abe ok hl hμ hk hτ
  (slash hk ha he h₀ h₁)⟩
 · have hb':(y:ℚ)≤1096*l:=by exact_mod_cast hb
   linarith only[hb']
 · field_simp
 · exact le_of_eq (by field_simp)
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hz:(row.aaN:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
 field_simp
 linarith only[hz]
namespace bnV
def aaA(p m n t x y z r:ℕ):Bool:=
 decide (1107*(m+n*x)*(y*z)+t*(x*r)<p*(x*r)*(y*z))
def aaX(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 let m:=both row b u a w l
 let n:=aaE row b u l
 decide (0<k∧1107*k<y∧y≤1107*l) &&
  aaA p (1107*(m+n)) n (39*1107*m*47205) y (y-1107*k) (38*y+40*1107*k) y &&
  aaA p (1107*(m+n)) n (39*1107*(m*row.aaN)*y) y (y-1107*k) ((38*y+40*1107*k)*e) y
private theorem aaB{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:aaA p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1107):=by
 simp only[aaA,decide_eq_true_eq] at h
 have he:1107*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def aal(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.bnX μ τ k*(τ-k))<p
/-- The two integer cuts give the two branches of the maximum defining κ. -/
private theorem slash(hk:0<k)(ha:1107*k<y)(he:0<e)
  (hc:aaA p (1107*(m+n)) n (39*1107*m*47205) y (y-1107*k) (38*y+40*1107*k) y=true)
  (hd:aaA p (1107*(m+n)) n (39*1107*(m*t)*y) y (y-1107*k)
   ((38*y+40*1107*k)*e) y=true):
  aal p m n k (1107/max 47205 ((t:ℚ)*y/e)) (y/1107):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=aaB hy (Nat.sub_pos_of_lt ha)
  (show 0<38*y+40*1107*k by positivity) hy hc
 have h₁:=aaB hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1107*k)*e by positivity) hy hd
 unfold Cut at h₀ h₁
 rw[Nat.cast_sub ha.le] at h₀ h₁
 push_cast at h₀ h₁
 have hpay:(1107:ℚ)*(m+n)/(y*(y/1107))=((m:ℚ)+n)/((y/1107)*(y/1107)):=by ring
 rw[hpay] at h₀ h₁
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1107:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1107:ℚ)/max 47205 ((t:ℚ)*y/e)≤1/40:=by
  have hm:(47205:ℚ)≤ max 47205 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 have hR:(y:ℚ)/1107-k=(y-1107*k)/1107:=by ring
 unfold aal
 rw[Gauge.bnX,ite_eq_left hsmall,Gauge.aaD,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₁
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
   field_simp
  <;>ring
private theorem abe(ok:anJ b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:aal p (both row b u a w l) (aaE row b u l) k μ τ):
  aaf.bnW l k μ τ (bn2 row b u a w) (bn2 row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.bnX μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.bnY μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*bn2 row b u a w≤1000000*(both row b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*bn2 row b u (b-1) (u-2)≤1000000*x*(aaE row b u l:ℚ):=by
  unfold aaE
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both row b u a w l:ℚ)+1000000*(τ+1)*(aaE row b u l:ℚ))/(τ*τ) =
   1000000*(((both row b u a w l:ℚ)+aaE row b u l)/(τ*τ)+(aaE row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both row b u a w l:ℚ)+aaE row b u l)/(τ*τ)+(aaE row b u l:ℚ)/τ+
  (both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem aaZ(h:aaX row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:anJ b u row):
  ∃μ τ κ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧47205≤κ∧κ*μ=1107 ∧
   κ*(μ*τ)≤y∧row.aaN*(μ*τ)≤e ∧
   aaf.bnW l k μ τ (bn2 row b u a w) (bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[aaX,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 let κ:ℚ:=max 47205 ((row.aaN:ℚ)*y/e)
 have hκ:47205≤κ:=le_max_left ..
 have hκ':0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have hμ:0<1107/κ:=by positivity
 have hτ:(k:ℚ)<y/1107:=by
  have ha':(1107:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 refine⟨1107/κ,y/1107,κ,hμ,hk,hτ,?_,hκ,?_,?_,?_,abe ok hl hμ hk hτ
  (slash hk ha he h₀ h₁)⟩
 · have hb':(y:ℚ)≤1107*l:=by exact_mod_cast hb
   linarith only[hb']
 · field_simp
 · exact le_of_eq (by field_simp)
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hz:(row.aaN:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
 field_simp
 linarith only[hz]
end bnV
def aaX(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 bnZ row b u a w l e p k y || bnV.aaX row b u a w l e p k y
theorem aaZ(h:aaX row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:anJ b u row):
  ∃μ τ κ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧47205≤κ∧1096≤κ*μ ∧
   κ*(μ*τ)≤y∧row.aaN*(μ*τ)≤e ∧
   aaf.bnW l k μ τ (bn2 row b u a w) (bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 rw[aaX,Bool.or_eq_true] at h
 rcases h with h₁|h₂
 · obtain⟨μ,τ,κ,hm,hk,hk',ht,hg,heq,hp,hq,ad3⟩:=bn0 h₁ he hl ok
   exact⟨μ,τ,κ,hm,hk,hk',ht,hg,heq.ge,hp,hq,ad3⟩
 obtain⟨μ,τ,κ,hm,hk,hk',ht,hg,heq,hp,hq,ad3⟩:=bnV.aaZ h₂ he hl ok
 exact⟨μ,τ,κ,hm,hk,hk',ht,hg,by rw[heq];norm_num,hp,hq,ad3⟩
theorem aju(h:aaX row b u a w l e p k y=true):0<k:=by
 rw[aaX,Bool.or_eq_true] at h
 rcases h with h|h
 · simp only[bnZ,Bool.and_eq_true,decide_eq_true_eq] at h
   exact h.1.1.1
 simp only[bnV.aaX,Bool.and_eq_true,decide_eq_true_eq] at h
 exact h.1.1.1
end aaa.aap.ai8
end
end
section
noncomputable section
namespace aaa.aap.aiH
open Finset
variable{o:aiH}{row:ai8}{b u a w l e p ajE q n:ℕ}
private def va5(row:ai8)(b u a w l e p ajE k y:ℕ):Bool:=
 decide (ajE=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤ajE*(k+1))) &&
 ai8.aaX row b u a w l e p k y
/-- A stored threshold K keeps the original stop rule. Its corresponding
multiplicity index is K / row.mult. Only attainable widths need a cap check. -/
def neU(o:aiH)(row:ai8)(b u a w l e p ajE:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (valid o.z o.levels &&
  aaq.check (fun q=>decide ((Biv.aiJ a w-Biv.aiJ (a-b) (w-u))*o.z ≤
   o.cap+fui a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
 va5 row b u a w l e p ajE (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && va5 row b u a w l e p ajE k t.2)
theorem neR(hp:o.neU row b u a w l e p ajE=true):
  0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult:=by
 simp only[neU,Bool.and_eq_true,decide_eq_true_eq] at hp
 exact hp.1.1.1
theorem neT(hp:o.neU row b u a w l e p ajE=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)(hn:n≤w):
  ∃k:ℕ,q*n<6*row.mult*(k+1) ∧
   (ajE=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
    (2130706433+1)*l≤ajE*(k+1))) ∧
   ai8.aaX row b u a w l e p k (o.aQg w u q n)=true:=by
 simp only[neU,va5,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,_,_,_,_,_,hm⟩,_⟩,hz⟩,ht⟩:=hp
 unfold aQg
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  refine⟨row.q*w/(6*row.mult),?_,hz⟩
  exact(Nat.mul_le_mul hqr hn).trans_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hm))
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw[j9c]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    refine⟨t.1/row.mult,?_,ht.1.2⟩
    rw[Nat.mul_assoc]
    exact(show q*n<6*(t.1+1) by omega).trans_le (Nat.mul_le_mul_left 6 ht.1.1)
  exact ih ht.2
theorem neS(hp:o.neU row b u a w l e p ajE=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)
  (hf:∀t,(aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card):
  (∑t∈range (w+1),aab.increment a w b u q t*o.aQg w u q t)≤o.cap:=by
 simp only[neU,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,ha,hu,hr,_⟩,hv,hc⟩,_⟩,_⟩:=hp
 have hs:=bg3 hf ha hr h3 hqu hu hv
 have ht:=of_decide_eq_true (aaq.checked hc (show q-3< min u row.q-2 by omega))
 rw[Nat.sub_add_cancel h3] at ht
 exact Nat.le_of_add_le_add_right (hs.trans ht)
end aaa.aap.aiH
end
end
end
section
/-! A moving coordinate Y with translation-invariant rational generator
has derivative integral over K[Y]. Clearing this equation will control the
leading coefficient of the equation of the derivative. The second chart
uses the same arithmetic with numerator weight bounded by denominator degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}{b:Bool}
namespace aib
def scale(c:ℕ)(i:Coord):ℕ:=if i=2 then 1 else if i=3 then c else 0
def cost(c:ℕ)(P:MvPolynomial Coord E):ℕ:=weightedTotalDegree (scale c) P
theorem ddP(c:ℕ)(ν:Coord →₀ ℕ):
  Finsupp.weight (scale c) ν=ν 2+c*ν 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,scale,smul_eq_mul,mul_comm]
theorem mWL(h:∀ν∈P.support,ν 2+c*ν 3≤n):cost c P≤n:=by
 exact agS.mpr (fun ν hν=>(ddP c ν).trans_le (h ν hν))
theorem mWJ(c:ℕ){ν:Coord →₀ ℕ}(hν:ν∈P.support):
  ν 2+c*ν 3≤cost c P:=
 (ddP c ν).symm.trans_le (agZ (scale c) P ν hν)
theorem mWI(c:ℕ)(h:active P 2):cost c P=P.degreeOf 2:=by
 refine le_antisymm (mWL ?_) (degreeOf_le_iff.mpr ?_)
 · intro ν hν
   have hh:=le_degreeOf_of_mem_support 3 hν
   rw[Graph.ac2 h] at hh
   rw[Nat.eq_zero_of_le_zero hh,mul_zero,add_zero]
   exact le_degreeOf_of_mem_support _ hν
 exact fun ν hν=>(Nat.le_add_right _ _).trans (mWJ c hν)
theorem mW1(c:ℕ)(P:MvPolynomial Coord E):c*P.degreeOf 3≤cost c P:=by
 by_cases h:P=0
 · simp[h]
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr h) (fun μ=>μ 3)
 rw[degreeOf_eq_sup,he]
 exact(Nat.le_add_left _ _).trans (mWJ c hν)
theorem mWK(c:ℕ)(hP:P≠0)(hQ:Q≠0):
  cost c (P*Q)=cost c P+cost c Q:=aia _ hP hQ
theorem mWT(hp:cost c P≤ m)(hq:cost c Q≤n):cost c (P*Q)≤ m+n:=
 agS.mpr ((agS.mp hp).mul (agS.mp hq))
theorem mWG(hp:cost c P≤n)(hq:cost c Q≤n):cost c (P+Q)≤n:=
 agS.mpr ((agS.mp hp).add (agS.mp hq))
theorem mW2(E:Type)[Field E](c n:ℕ):
  cost c ((MvPolynomial.X 3:MvPolynomial Coord E)^n)=c*n:=by
 have hx:abo (scale c) c (MvPolynomial.X 3:MvPolynomial Coord E):=abo.var _
 refine le_antisymm ((agS.mpr (hx.pow n)).trans_eq (Nat.mul_comm n c)) ?_
 simpa only[degreeOf_X_self_pow] using
  mW1 c ((MvPolynomial.X 3:MvPolynomial Coord E)^n)
theorem ajn(hp:active P 1):P.degreeOf 2=0:=by
 by_contra h
 exact absurd (hp 2 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
/-- On the affine chart (b=false), denominators use only X₀,X₁.
At infinity (b=true), the numerator has (1,3)-weight at most the degree of
the denominator in X₂. The numerator has degree at most n in X₃. -/
def mWF(φ:MvPolynomial Coord E →ₐ[E] Φ)(b:Bool)(n:ℕ)(x:Φ):Prop:=
 ∃P Q,active Q 2∧φ Q≠0∧φ P=x*φ Q∧P.degreeOf 3≤n ∧
  (b=false→Q.degreeOf 2=0)∧(b=true→cost 3 P≤Q.degreeOf 2)
theorem mWF.mono(h:mWF φ b m x)(hm:m≤n):mWF φ b n x:=by
 obtain⟨P,Q,hq,hn,he,hp,hf,hi⟩:=h
 exact⟨P,Q,hq,hn,he,hp.trans hm,hf,hi⟩
theorem mWF.base(hx:x∈Plane.base φ 2):mWF φ b 0 x:=by
 obtain⟨P,Q,hp,hq,hn,he⟩:=ady hx
 have hP:=hp.weaken (by decide:(1:Coord)≤2)
 refine⟨P,Q,hq.weaken (by decide),hn,he,(Graph.ac2 hP).le,
  fun _=>ajn hq,fun _=> ?_⟩
 rw[mWI _ hP,ajn hp]
 exact Nat.zero_le _
theorem mWF.mul(hx:mWF φ b m x)(hy:mWF φ b n y):
  mWF φ b (m+n) (x*y):=by
 obtain⟨P,Q,hq,hn,he,hp,hf,hi⟩:=hx
 obtain⟨A,B,hb,hu,hv,ha,hg,hj⟩:=hy
 have hQ:Q≠0:=fun h=>hn (by rw[h,map_zero])
 have hB:B≠0:=fun h=>hu (by rw[h,map_zero])
 refine⟨P*A,Q*B,acg hq hb,by rw[map_mul];exact mul_ne_zero hn hu,
  by rw[map_mul,map_mul,he,hv];ring,(degreeOf_mul_le ..).trans (Nat.add_le_add hp ha),?_,?_⟩
 · intro e
   rw[degreeOf_mul_eq hQ hB,hf e,hg e]
 intro e
 rw[degreeOf_mul_eq hQ hB]
 exact mWT (hi e) (hj e)
theorem mWF.add(hx:mWF φ b n x)(hy:mWF φ b n y):
  mWF φ b n (x+y):=by
 obtain⟨P,Q,hq,hn,he,hp,hf,hi⟩:=hx
 obtain⟨A,B,hb,hu,hv,ha,hg,hj⟩:=hy
 have hQ:Q≠0:=fun h=>hn (by rw[h,map_zero])
 have hB:B≠0:=fun h=>hu (by rw[h,map_zero])
 refine⟨P*B+A*Q,Q*B,acg hq hb,by rw[map_mul];exact mul_ne_zero hn hu,
  by rw[map_add,map_mul,map_mul,map_mul,he,hv];ring,?_,?_,?_⟩
 · exact(degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (by rw[Graph.ac2 hb,add_zero];exact hp))
    ((degreeOf_mul_le ..).trans (by rw[Graph.ac2 hq,add_zero];exact ha)))
 · intro e
   rw[degreeOf_mul_eq hQ hB,hf e,hg e]
 intro e
 rw[degreeOf_mul_eq hQ hB]
 apply mWG (mWT (hi e) (mWI _ hb).le)
 rw[add_comm]
 exact mWT (hj e) (mWI _ hq).le
theorem mWF.pow(hx:mWF φ b 1 x)(i:ℕ):mWF φ b i (x^i):=by
 induction i with
 | zero=>rw[pow_zero];exact mWF.base (one_mem _)
 | succ i ih=>rw[pow_succ];exact ih.mul hx
theorem mWF.sum{s:Finset ℕ}{f:ℕ→Φ}(h:∀i∈s,mWF φ b n (f i)):
  mWF φ b n (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[sum_empty]
  exact(mWF.base (zero_mem _)).mono (Nat.zero_le _)
 | @insert i s hi ih=>
  rw[sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem mWF.integral{R:Type} [CommRing R][Algebra R Φ](hx:IsIntegral R x)
  (h₀:∀a:R,mWF φ b 0 (algebraMap R Φ a))(h₁:mWF φ b 1 x):
  ∃n:ℕ,0<n∧mWF φ b (n-1) (-(x^n)):=by
 obtain⟨p,hp,he⟩:=hx
 have hn:0<p.natDegree:=hp.natDegree_pos.mpr (by
  intro e
  rw[e,Polynomial.eval₂_one] at he
  exact one_ne_zero he)
 refine⟨p.natDegree,hn,?_⟩
 rw[Polynomial.eval₂_eq_sum_range,sum_range_succ,hp.coeff_natDegree,map_one,one_mul,
  add_eq_zero_iff_eq_neg] at he
 rw[←he]
 apply mWF.sum
 intro i hi
 have:=mem_range.mp hi
 exact((h₀ _).mul (h₁.pow i)).mono (by omega)
theorem mWN(hm:¬ Multiplicity φ δ 2):
  ∃z,δ z=0∧Transcendental (base φ 2) z ∧
   axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
 by_contra! h
 exact hm (double h)
theorem integral_mem{K:Type} [Field K][Algebra K Φ]
  (R:Subalgebra K Φ)(hx:x∈R):IsIntegral R x:=
 isIntegral_algebraMap (R:=R) (A:=Φ) (x:=⟨x,hx⟩)
/-- The monic equation on the affine chart. -/
theorem ddO(hf:Flow φ d₀ D)
  (ht:Transcendental (base φ 2) z)(hz:D z=0)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z}):
  IsIntegral (floorRing φ) (axis φ 3):=by
 have hh:=acR.acY ht hz
  (fun a=>integral_mem (floorRing φ) ((floorRing φ).algebraMap_mem a))
  (fun a=>integral_mem (floorRing φ) (hf.polynomial a)) hs
  (integral_mem (floorRing φ) (acG φ (j:=2) le_rfl))
 rw[hf.next 2 (by decide)] at hh
 exact hh
theorem mW0(h:IsIntegral (floorRing φ) (axis φ 3)):
  ∃n:ℕ,0<n∧mWF φ false (n-1) (-(axis φ 3^n)):=by
 apply mWF.integral h
 · intro a
   obtain⟨P,Q,hp,hq,hn,he⟩:=acV a.property
   exact⟨P,Q,hq.weaken (by decide),hn,he,(Graph.ac2 hp).le,
    fun _=>ajn hq,by simp⟩
 exact⟨MvPolynomial.X 3,1,aca.mp abo.one,by simp,by simp[axis],
  by rw[degreeOf_X_self],by simp,by simp⟩
theorem mW3(hq:active Q 2)(hQ:Q≠0)(n:ℕ):
  (Q*MvPolynomial.X 3^n).degreeOf 3=n:=by
 rw[degreeOf_mul_eq hQ (pow_ne_zero _ (X_ne_zero _)),Graph.ac2 hq,
  degreeOf_X_self_pow,zero_add]
theorem mWM(hq:active Q 2)(hQ:Q≠0)(hp:P.degreeOf 3<n):
  (Q*MvPolynomial.X 3^n+P).degreeOf 3=n:=by
 have hh:=mW3 hq hQ n
 rw[degreeOf_add_eq_of_degreeOf_lt (hp.trans_eq hh.symm),hh]
theorem mWH(hq:active Q 2)(hQ:Q≠0)(c n:ℕ):
  cost c (Q*MvPolynomial.X 3^n)=Q.degreeOf 2+c*n:=by
 rw[mWK c hQ (pow_ne_zero _ (X_ne_zero _)),mWI _ hq,mW2]
theorem mW4(hn:P≠0)(hd:H∣P)
  (h:cost c P≤c*P.degreeOf 3):cost c H≤c*H.degreeOf 3:=by
 obtain⟨R,rfl⟩:=hd
 have ha:=left_ne_zero_of_mul hn
 have hb:=right_ne_zero_of_mul hn
 rw[mWK c ha hb,degreeOf_mul_eq ha hb,mul_add] at h
 have:=mW1 c R
 omega
/-- A sufficiently steep positive weight isolates the leading X₃-coefficient.
The extra 3 allows the same weight to be used on the inverse chart. -/
theorem ddN(hp:aab.principal φ H)(hi:IsIntegral (floorRing φ) (axis φ 3)):
  ∃c:ℕ,0<c∧cost (c+3) H≤(c+3)*H.degreeOf 3:=by
 obtain⟨n,hn,P,Q,hq,hQ,he,hp',hf,_⟩:=mW0 hi
 let c:=P.degreeOf 2+1
 let F:=Q*MvPolynomial.X 3^n+P
 have hQ':Q≠0:=fun e=>hQ (by rw[e,map_zero])
 have hd:F.degreeOf 3=n:=mWM hq hQ' (by omega)
 have hF:F≠0:=by intro e;rw[e,degreeOf_zero] at hd;omega
 have hdiv:H∣F:=(hp F).mp (by
  unfold F
  rw[map_add,map_mul,map_pow,he,axis]
  ring)
 refine⟨c,Nat.succ_pos _,mW4 hF hdiv ?_⟩
 rw[hd]
 apply mWG
 · rw[mWH hq hQ',hf rfl,zero_add]
 apply mWL
 intro ν hν
 have h₂:=le_degreeOf_of_mem_support 2 hν
 have h₃:=le_degreeOf_of_mem_support 3 hν
 calc
  ν 2+(c+3)*ν 3≤(c+3)+(c+3)*ν 3:=
   Nat.add_le_add_right (by unfold c;omega) _
  _=(c+3)*(ν 3+1):=by ring
  _≤_:=Nat.mul_le_mul_left _ (by omega)
end aib
open aib
/-- The leading coefficient in the last coordinate is independent of X₂. -/
theorem mW5(hp:aab.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):
  ∀ν∈H.support,ν 3=H.degreeOf 3→ν 2=0:=by
 obtain⟨D,hD,hf⟩:=ae9 hd hn
 obtain⟨z,hz,ht,hs⟩:=mWN hm
 obtain⟨c,_,hc⟩:=ddN hp (ddO hD ht (hf _ hz) hs)
 intro ν hν he
 have hh:=(mWJ (c+3) hν).trans hc
 rw[he] at hh
 omega
end aaa.Plane
end
end
section
section
section LiftFive18
/-! Lift the fifth-order contact equation after rescaling the linear coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ γ:ℕ}
variable{P₃ P₄ P₅:ahI k}
private theorem mVm(F G H P₃ P₄ P₅ Q V:ahI k)
  (hv:F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5=V):
  F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4+P₅*(Q-V)^5 =
    V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)):=by
 linear_combination hv
theorem mVe(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(hZ:Slope g (L+L) P₃)
  (hW:Slope g (L+L+L) P₄)(hX:Slope g (L+L+L+L) P₅)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope g (-L) Q∧aLr (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,aLG.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  have hVs:Slope g (-L) V:=by
   refine(((hF.aL6 hG hH hQ).add ?_).add ?_).add ?_
   · rw[show P₃*Q^3=P₃*Q*Q*Q by ring]
     exact(((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
   · rw[show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
     exact((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
   rw[show P₅*Q^5=P₅*Q*Q*Q*Q*Q by ring]
   exact(((((hX.mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
  have hx:aLr 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)):=by
   rw[aLG]
   simp[hq,hg,hv]
  rw[mVm F G H P₃ P₄ P₅ Q V rfl]
  exact h.mul hx
theorem mVo(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (hZ:Slope g ((γ:ℤ)+γ+δ) P₃)(hW:Slope g ((γ:ℤ)+γ+γ+δ) P₄)
  (hX:Slope g ((γ:ℤ)+γ+γ+γ+δ) P₅)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope (g+2*δ) (-(γ:ℤ)) Q ∧
   aLr (n+1) (aLJ (A^2) F+aLJ (A^2) G*Q+aLJ (A^2) H*Q^2+aLJ (A^2) P₃*Q^3+aLJ (A^2) P₄*Q^4+
    aLJ (A^2) P₅*Q^5):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ aL2 hG
 let L':ℤ:=γ+δ
 let U:=aMd A 2 2 F
 have hu:constantCoeff U=0:=(aMg ..).trans hf
 have hU:Slope (g+2*δ) (-L') U:=by
  have hx:=aMh ha hF (le_rfl:2≤2) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=aL1 hG (show 1≤2 by decide)
 rw[←hA] at hy
 have hz:=aMi.mpr (aJd.const ha (g+2*δ))
 have hZ':Slope (g+2*δ) (L'+L') (cc A*aLJ (A^2) P₃):=
  (hz.mul (aLM ha hZ 2)).mono (by unfold L';omega)
 have hW':Slope (g+2*δ) (L'+L'+L') (cc A*cc A*aLJ (A^2) P₄):=
  ((hz.mul hz).mul (aLM ha hW 2)).mono (by unfold L';omega)
 have hX':Slope (g+2*δ) (L'+L'+L'+L') (cc A*cc A*cc A*aLJ (A^2) P₅):=
  (((hz.mul hz).mul hz).mul (aLM ha hX 2)).mono (by unfold L';omega)
 obtain⟨Q,hq,hQ,h⟩:=mVe hu hv hU hV (aLM ha hH 2) hZ' hW' hX' n
 refine⟨cc A*Q,by rw[map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
 rw[aMf A (le_rfl:2≤2) (Or.inr hf),hy]
 convert h.left (cc (A^2)) using 1
 unfold U
 rw[map_pow]
 ring
theorem Slope.mVh(h:Slope g L F):Slope g L (5*F):=by
 rw[show(5:ahI k)*F=4*F+F by ring]
 exact h.a5C.add h
theorem Slope.mVq(h:Slope g L F):Slope g L (20*F):=by
 rw[show(20:ahI k)*F=5*(4*F) by ring]
 exact h.a5C.mVh
theorem Slope.mVn(h:Slope g L F):Slope g L (60*F):=by
 rw[show(60:ahI k)*F=5*(12*F) by ring]
 exact h.a5B.mVh
theorem mVr[CharP k 2130706433]{M:Type} [CommRing M](φ:Polynomial k →+* M):IsUnit (120:M):=by
 have hh:(120:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 120).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem mVp(hF:pderiv 3 F=0)
  (v:Coord→ahI k)(Q:ahI k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤5):
  120*aeval (raise v Q) (F*xx 3^i)=120*aeval v (F*xx 3^i)+
   (120*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   60*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
   20*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
   5*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))))*Q^5:=by
 have top (n:ℕ):pderiv 3 (F*xx 3^n)=(n:ahI k)*(F*xx 3^(n-1)):=by
  rw[pderiv_mul,hF,pderiv_pow,pderiv_X_self]
  ring
 have down (n:ℕ) (G:ahI k):pderiv 3 ((n:ahI k)*G)=(n:ahI k)*pderiv 3 G:=by
  rw[pderiv_mul,Derivation.map_natCast]
  ring
 simp only[top,down,map_mul,map_natCast]
 simp[raise] at hf
 interval_cases i<;>norm_num[raise,hf]<;>ring
theorem mVk(x:Shape)(P:Polynomial k)(v:Coord→ahI k)(Q:ahI k)
  (hi:x 3≤5):
  120*aeval (raise v Q) (monomial x P)=120*aeval v (monomial x P)+
   (120*aeval v (pderiv 3 (monomial x P)))*Q+
   60*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
   20*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
   5*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))))*Q^5:=by
 rw[aGq]
 exact mVp (aLt x P) v Q (aLu x P v Q) hi
theorem mVf(hh:Raw.index H≤17):H.degreeOf 3≤5:=by
 refine degreeOf_le_iff.mpr fun x hx=> ?_
 have h₀:ord x≤17:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ad8] at h₀
 omega
theorem mVl(hh:H.degreeOf 3≤5)(v:Coord→ahI k)(Q:ahI k):
  120*aeval (raise v Q) H=120*aeval v H+
   (120*aeval v (pderiv 3 H))*Q+
   60*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
   20*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
   5*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))*Q^5:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>mVk x _ v Q ?_
 exact(le_degreeOf_of_mem_support 3 hx).trans hh
theorem mVd(hh:H.degreeOf 3≤5)
  {Z₀:Polynomial k}
  (hf:cc B*F=2*aeval (aJH P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (aJH P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)))
  (hz:cc B*P₃=cc (W^3)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
  (hw:cc B*P₄=cc (W^4)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
  (hx:cc B*P₅=cc (W^5)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))))
  (A:Polynomial k)(Q:ahI k):
  120*aeval (aLC P Z₀ A W Q) H =
   cc B*(aLJ A (60*F)+aLJ A (60*G)*Q+aLJ A (60*R)*Q^2+aLJ A (20*P₃)*Q^3+aLJ A (5*P₄)*Q^4+
    aLJ A P₅*Q^5):=by
 have h₁:=congrArg (aLJ A) hf
 have h₂:=congrArg (aLJ A) hg
 have h₃:=congrArg (aLJ A) hr
 have h₄:=congrArg (aLJ A) hz
 have h₅:=congrArg (aLJ A) hw
 have h₆:=congrArg (aLJ A) hx
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅ h₆
 rw[aLC,mVl hh]
 simp only[aLY,map_mul,map_ofNat]
 linear_combination -60*h₁-60*Q*h₂-60*Q^2*h₃-20*Q^3*h₄-5*Q^4*h₅-Q^5*h₆
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem mVg:∃P₅:ahI k,cc (aLv pin J μ)*P₅=
  cc ((akH pin J)^5)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))) ∧
  Slope g ((γ:ℤ)+γ+γ+γ+δ) P₅:=by
 have hp (i:ι):aGg (pin i)^(μ i-5)∣aHn (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))):=by
  have hx:=abG (abG (abG (abG (abG (ctx.adO i).divides))))
  rw[Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₅,hw,hW,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=aKW 3 hh d
  have h₂:=aBT (F:=pderiv 3 (pderiv 3 H)) (fun he=>hh (by rw[he,map_zero])) d
  have h₃:=aBT (F:=H) (fun he=>hh (by rw[he,map_zero,map_zero,map_zero])) d
  omega)
 exact⟨P₅,hw,hW.mono (by push_cast;omega)⟩
/-- The linear normalization still costs 2δ for degree five in the last variable. -/
theorem mVi(hh:H.degreeOf 3≤5)(n:ℕ):
  ∃A Q,Lift P Z₀ (akH pin J) H γ g (2*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,_⟩:=ctx.high
 obtain⟨P₃,hz,hZ⟩:=ctx.arP
 obtain⟨P₄,hw,hW⟩:=ctx.aum
 obtain⟨P₅,hx,hX⟩:=ctx.mVg
 obtain⟨Q,hq,hQ,h⟩:=mVo hF.mVn (by rw[map_mul,hf₀,mul_zero]) hG.mVn hR.mVn
  hZ.mVq hW.mVh hX rfl n
 have h₃:(60:Polynomial k)≠0:=
  (isUnit_of_dvd_unit (show(60:Polynomial k)∣120 from ⟨2,by norm_num⟩)
    (mVr (RingHom.id (Polynomial k)))).ne_zero
 have hn:constantCoeff (60*G)≠0:=by rw[map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
 refine⟨constantCoeff (60*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (aL2 hG.mVn)
 obtain⟨u,hu⟩:=(mVr (cc)).exists_left_inv
 have hv:=h.left (cc (aLv pin J μ))
 rw[←mVd hh hf hg hr hz hw hx] at hv
 have hx:=hv.left u
 rwa[←mul_assoc,hu,one_mul] at hx
open aab
variable{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
variable{η:ι→ℕ}{t:ℕ}
/-- Triangle membership with extra prescribed hit multiplicities and 2j ≤ e. -/
theorem mVj(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤5)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 obtain⟨A,Q,hl⟩:=ctx.mVi hh j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.bnC hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 2 hu).trans h₂)
end Hit
end aaa.aeV
end
end LiftFive18
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
theorem nbY(hh:H.degreeOf 3≤1)(v:Coord→ahI k)(Q:ahI k):
  2*aeval (raise v Q) H=2*aeval v H+
   (2*aeval v (pderiv 3 H))*Q+
   aeval v (pderiv 3 (pderiv 3 H))*Q^2:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>aLX x _ v Q ?_
 exact(degreeOf_le_iff.mp hh _ hx).trans (by decide)
theorem nbW(hh:H.degreeOf 3≤1)
  (hf:cc B*F=2*aeval (aJH P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (aJH P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)))
  (A:Polynomial k)(Q:ahI k):
  2*aeval (aLC P Z₀ A W Q) H =
   cc B*(aLJ A F+aLJ A G*Q+aLJ A R*Q^2):=by
 have h₁:=congrArg (aLJ A) hf
 have h₂:=congrArg (aLJ A) hg
 have h₃:=congrArg (aLJ A) hr
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
 rw[aLC,nbY hh]
 simp only[aLY]
 rw[mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
  h₁,h₂,h₃]
 ring
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem nbX(hh:H.degreeOf 3≤1)(n:ℕ):
  ∃A Q,Lift P Z₀ (akH pin J) H γ g (1*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 have h₂:pderiv 3 (pderiv 3 H)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 H;omega)
 have hr:cc (aLv pin J μ)*(0:ahI k) =
   cc ((akH pin J)^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)):=by
  rw[h₂,map_zero,mul_zero,mul_zero]
 obtain⟨Q,hq,hQ,h⟩:=solve (e:=1) hF hf₀ hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) rfl n
 refine⟨constantCoeff G^1,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (aL2 hG)
 apply aLH
 rw[nbW hh hf hg hr]
 exact h.left _
theorem nbZ(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤1)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈aKo pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈ank H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:1*j≤e):
  project k φ T∈afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[aNu,aMX,aMU]
 obtain⟨A,Q,hl⟩:=ctx.nbX hh j
 refine hl.aM0 hz ctx.regular (φ:=φ.toRingHom) hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.bnC hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 1 hu).trans h₂)
end Hit
end aaa.aeV
end
end
section
/-! A contact trace for degrees 891 through 1096.
The two triangle bounds use the degree in the fourth coordinate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
structure bF6(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:ajz k):Prop where
 positive:0<D.natDegree
 anE:D.natDegree≤1096
 floor:891≤D.natDegree
 fits:adI.ajh fam (131071+D.natDegree)
 agI:∀i,IsCoprime D (aGn (aSW ρ i))
 clean:IsCoprime D S.determinant
 residue:∀z∈fam.aaR,S.residue D (ρ z) ((fam.g z).map ρ)
namespace bF6
variable(τ:bF6 ρ fam D S)
include τ
theorem nonzero:D≠0:=fun he=>τ.positive.ne' (by rw[he,Polynomial.natDegree_zero])
theorem hit(hz:z∈fam.aaR)(hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178276 ∧
   aeV.Hit (aSW ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (akH (aSW ρ) J*D)
    (131071+D.natDegree) (178276-(131071+D.natDegree)) δ 47205:=by
 obtain⟨J,hJ,akt⟩:=aTj ρ fam hz
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=aK3 (aTl ρ) hp akt hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.anE
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178276-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,aTl ρ,by omega,hp,?_,akt,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[akI,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(akJ _ _ (aTl ρ) i).mpr hi,zero_mul]
end bF6
variable{G:ahI k}{η:I→ℕ}{V:Submodule k (ahJ k)}
variable{ε:ℕ}
theorem bF6.uIF(τ:bF6 ρ fam D S)
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤5))
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,ajj (aSW ρ i) (word ρ fam i) G (η i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=ajr (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤aKo (aSW ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r))
  (hz:z∈ajR (toE H) (toE G) jets (akt fam jets H))
  (h₁:47205*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hz₀,hg⟩:=mem_filter.mp hz
 obtain⟨hz',hr⟩:=mem_filter.mp hz₀
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (aK2.mp hv) (mt aK2.mpr hr)
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (aJv (aSW ρ) J) τ.nonzero
 have hm:(∑i∈J,η i)≤altitude (131071+D.natDegree) G:=by
  refine(aLh (aTl ρ) (mt aK2.mpr hg)
   (μ:=η) (J:=J) ?_).trans (aKZ ctx.degree G)
  exact fun i hi=>aK1 (ctx.akt i hi) (hη i).divides
 have he:b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
   (178276-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold ajr
  have:=ha.fee
  omega
 apply(show aKz E (project k φ) (axa V H l a w (131071+D.natDegree) b r) ≤
  aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.nbZ hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
 exact ctx.mVj hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.agI i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end aaa.aap
end
end
section
/-! A full hypersurface is preserved by a coefficient automorphism fixing enough samples. -/
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {H:MvPolynomial (Fin 4) E}{b u:ℕ}
 {f:Family}{I:Finset K}{J:K→Fin 4→E}
theorem Full.nOU(h:Full f J H b u I)(g:MidSetup f J)(σ:E ≃+* E)
  (hfix:∀z∈I, ∀i,σ (J z i)=J z i)
  (hn:ajI b u b u<(I.card:ℚ)):
  Associated (MvPolynomial.map σ.toRingHom H) H:=by
 have hd:=Factors.aEX σ.toRingHom H
 have hframe:MvPolynomial.map σ.toRingHom H∈flat.frame E b u:=
  aCi.mpr ⟨(hd.trans h.degree).le,((Factors.aEY σ.toRingHom H).trans h.index).le⟩
 have hv (z:K) (hz:z∈I):eval (J z) (MvPolynomial.map σ.toRingHom H)=0:=by
  have he:=map_eval σ.toRingHom (J z) H
  rw[show σ.toRingHom ∘ J z=J z from funext (hfix z hz),h.afN z hz,map_zero] at he
  exact he.symm
 have hdvd:H∣MvPolynomial.map σ.toRingHom H:=by
  by_contra hh
  exact hn.not_ge (h.ajG g hframe hh hv)
 have hne:MvPolynomial.map σ.toRingHom H≠0:=
  (map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.toRingHom.injective)).mpr h.prime.ne_zero
 exact(Factors.aCc hdvd hne hd.le).symm
/-- The upper corner (42,19) realizes this bound. -/
theorem uLk(hb:b≤42)(hl:3≤u)(hu:u≤19):
  ajI b u b u≤6899467560757200:=by
 have hb':(b:ℚ)≤42:=by exact_mod_cast hb
 have hu':(u:ℚ)≤19:=by exact_mod_cast hu
 have hv:(ajQ u:ℚ)≤33:=by
  exact_mod_cast (show ajQ u≤33 by unfold ajQ;omega)
 have hs:(ajL b u:ℚ)≤1640:=by
  exact_mod_cast (show ajL b u≤1640 by unfold ajL ajQ;omega)
 have he:(ajQ u:ℚ)=2*(u:ℚ)-5:=by
  rw[ajQ,Nat.cast_sub (by omega:5≤2*u)]
  push_cast
  rfl
 have hm:(ajQ u:ℚ)*(12*b-11*u)≤9735:=by
  calc
   _≤(ajQ u:ℚ)*(12*42-11*u):=by gcongr
   _≤9735:=by
    rw[he]
    have hpos:0≤645-22*(u:ℚ):=by linarith only[hu']
    nlinarith only[mul_nonneg (sub_nonneg.mpr hu') hpos]
 calc
  _=(118040^2/720:ℚ)*ajQ u*u*
    (20*((ajQ u:ℚ)*(12*b-11*u))+12*u*ajL b u):=by
   unfold ajI aC6
   ring
  _≤(118040^2/720:ℚ)*ajQ u*u*(20*9735+12*u*ajL b u):=by gcongr
  _≤(118040^2/720:ℚ)*33*19*(20*9735+12*19*1640):=by gcongr
  _=_:=by norm_num
theorem uIE(hb:b≤42)(hl:3≤u)(hu:u≤19):
  ajI b u b u≤10000000000000000:=
 (uLk hb hl hu).trans (by norm_num)
end aaa.aeP
end
end
section
/-! Extend coefficient Frobenius to the rational function field, fixing the variable. -/
noncomputable section
namespace aaa.adI
open Polynomial abk.Protocol abk.a5m.Orbit
open ProximityPrize.Benchmark
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][IsAlgClosed k]
local notation "ν" => algebraMap (Polynomial k) E
private theorem bd7(f:k →+* k)(P:Polynomial k)(i:Fin 4):
  (state P i).map f=state (P.map f) i:=by
 fin_cases i<;>simp[state,derivative_map]
theorem bd6(ρ:K →+* k){fam:Family}{d:Derivation ℤ E E}
  (hd:afS k d)(hf:∀z∈fam.aaR,aNz (fam.g z)=fam.g z):
  ∃σ:E ≃+* E,(∀e,d (σ e)=σ (d e)) ∧
   (∀z∈fam.aaR, ∀i,σ (ajD E ρ fam z i)=ajD E ρ fam z i) ∧
   (∀z:K,σ (afd E (ρ z))=afd E (ρ z)^2130706433):=by
 let τ:=Polynomial.mapEquiv (frobeniusEquiv k 2130706433)
 let σ:E ≃+* E:=IsFractionRing.ringEquivOfRingEquiv τ
 have hσ (P:Polynomial k):σ (ν P)=ν (P.map (frobenius k 2130706433)):=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=E) (L:=E) τ P
 refine⟨σ,?_,?_,?_⟩
 · intro e
   have hp (P:Polynomial k):d (σ (ν P))=σ (d (ν P)):=by
    rw[hd,hσ,hσ,hd,derivative_map]
   obtain⟨p,q,hq,he⟩:=aun k E e
   apply mul_left_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr hq)
   have hh:=hp p
   rw[he,map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
   exact add_left_cancel hh
 · intro z hz i
   have h:=congrArg (Polynomial.map ρ) (hf z hz)
   change ((fam.g z).map (frobenius K 2130706433)).map ρ=(fam.g z).map ρ at h
   rw[Polynomial.map_map,RingHom.frobenius_comm] at h
   rw[ajD,point,hσ,bd7,Polynomial.map_map,h]
 intro z
 change σ (ν (C (ρ z)))=(ν (C (ρ z)))^2130706433
 rw[hσ,Polynomial.map_C,frobenius_def,map_pow,map_pow]
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
open Plane.a6s
namespace ai8
variable{row:ai8}{ajE:ℕ}{ρ:K →+* k₀}
def Stable(d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)
  (ζ:K →+* E):Prop:=
 ∃σ:E ≃+* E,(∀x,d (σ x)=σ (d x))∧(∀z∈I₀, ∀i,σ (J z i)=J z i) ∧
  ∀z,σ (ζ z)=ζ z^2130706433
def anK(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(row:ai8)(ajE:ℕ):Prop:=
 ∃δ,aeO φ H d δ∧(Plane.Multiplicity φ δ row.mult ∨
  (0<ajE∧row.mult=2∧3≤H.degreeOf 3))
structure nOT(φ:MvPolynomial Coord E →ₐ[E] Φ) (H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)(row:ai8)(ajE:ℕ):Prop where
 covered:anK φ H d row ajE
 width:aab.width H≤row.q
 degree:(row.aaN=1∧H.degreeOf 3≤1)∨(row.aaN=2∧H.degreeOf 3≤5)
 dGG:bGe H d J I₀ row.s row.t
def Risk(b a l ajE k:ℕ):Prop:=
 ajE=0∨(100*b*a*a<2130706433*(k+1)*(k+1)∧(2130706433+1)*l≤ajE*(k+1))
theorem anK.sieve[CharP Φ 2130706433]
  (hh:Full family J H b u₁ I₀)(g:bGa k₀ family J)
  (hc:anK φ H g.d row ajE)(hst:Stable g.d J I₀ ξ)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:ajI b u₁ b u₁<(I₀.card:ℚ))
  (ht:h≠0)(hr:h∈aab.afq φ l a w (n+1))(ha:0<a)
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hw:aab.width H*n<6*row.mult*(k+1))(hk:Risk b a l ajE k):
  ∃(δ:Derivation ℤ Φ Φ) (W:Polynomial E),aeO φ H g.d δ∧W≠0∧W.natDegree≤ajE ∧
   ∀z∈I₀,W.eval (ξ z)≠0→ ∀v:abn Φ,Gauge.Local v φ.toRingHom (J z) →
   ∀μ:ℚ,0<μ→ ∀f∈parts h,ab0 δ f=0→k<agW h f →
    f.eval (algebraMap E Φ (ξ z))≠0→lift v μ (algebraMap E Φ (ξ z)) f≤0:=by
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall hk
 obtain⟨δ,hd,hm|⟨hpos,hrow,hdg⟩⟩:=hc
 · have hg:=Plane.ae8 hφ hf hsep hd hb hsmall hm hw ht hr
   refine⟨δ,1,hd,one_ne_zero,by simp,?_⟩
   intro z _ _ v hv μ hμ f hfx he hcopies hne
   exact hv.aOa (isAlgebraic_algebraMap _) hμ (good ht hfx).1.ne_zero hne (hg f hfx he hcopies)
 obtain⟨σ,hs,hj,hz⟩:=hst
 have hm:=hh.nOU g.toMidSetup σ hj hn
 obtain⟨θ,hθ⟩:=dTp hφ hf σ hm
 have hT:a6M φ δ σ θ:=⟨hθ,dTq hφ hf hm hθ hd hs⟩
 obtain⟨hrisk,hpay⟩:=Or.resolve_left hk hpos.ne'
 rw[hrow] at hw
 obtain⟨W,hW,hdeg,hg⟩:=hT.guard hφ hf hsep hd hdg hb hsmall ha hrisk hw ht hr
  (hl.trans (by decide))
 have hw':W.natDegree≤ajE:=
  Nat.le_of_mul_le_mul_right (hdeg.trans ((Nat.mul_le_mul_left _ (aab.ag5.mp hr).1).trans hpay))
   (Nat.succ_pos k)
 refine⟨δ,W,hd,hW,hw',?_⟩
 intro z hzi he v hv μ hμ f hfx hdf hcopy hne
 exact hg _ he f hfx hdf hcopy (hz z) v _ hv (hj z hzi) μ hμ hne
theorem nOT.select
  (hh:Full family J H b u₁ I₀)(g:bGa k₀ family J)
  (fit:nOT φ H g.d J I₀ row ajE)(ok:anJ b u₁ row)
  (hst:Stable g.d J I₀ ((afd E).comp ρ))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hn:ajI b u₁ b u₁<(I₀.card:ℚ))
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:aeU k₀ H)
  (h₀:h≠0)(hr:h∈aab.afq φ l a w (n+1))(ha:0<a)
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hw:aab.width H*n<6*row.mult*(k+1))(hk:Risk b a l ajE k)
  (hμ:0<μ)(hk₀:0<k)(hk':(k:ℚ)<τ)(hτ:τ≤l)
  (hslant:∀z∈I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  (I₀.card:ℚ)≤(ajE:ℚ)+bnW l k μ τ (bn2 row b u₁ a w)
   (bn2 row b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=dSg hh g hφ hf ok.positive ok.bn4 he ht₀ ht hR
  ok.maximum ok.speed fit.dGG hc
 obtain⟨δ,Q,hd,hQ,hdeg,hguard⟩:=fit.covered.sieve hh g hst hφ hf hn h₀ hr ha hsmall hl hw hk
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.fQo hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ hQ
  (fun z hz he=>hguard z hz he _ (hSet.points z hz) μ hμ) hslant
 rw[bn5 row hB,bn5 row hB] at hsum
 exact hsum.trans (add_le_add (Nat.cast_le.mpr hdeg) le_rfl)
theorem nOT.aPM{o:aiH}
  (hh:Full family J H b u₁ I₀)(g:bGa k₀ family J)
  (fit:nOT φ H g.d J I₀ row ajE)(ok:anJ b u₁ row)
  (hst:Stable g.d J I₀ ((afd E).comp ρ))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hn:ajI b u₁ b u₁<(I₀.card:ℚ))
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:aeU k₀ H)
  (hp:o.neU row b u₁ a w l e p ajE=true)
  (ad3:(ajE:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈aab.afq φ l a w (n+1))(hn':n≤w)
  (hd:d≤1096)
  (hsl:∀z∈I₀,∀i' j':ℕ,47205*j'+d*i'≤o.aQg w u₁ (aab.width H) n →
   row.aaN*j'≤e→h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i' (j'+1)):
  h=0:=by
 by_contra h₀
 obtain⟨he',ha,_,_,_,hs,hl,_⟩:=aiH.neR hp
 obtain⟨k,hw,hk,hnode⟩:=aiH.neT hp
  ((aab.ahg H).trans hh.index.le) fit.width (Plane.aPF hh.derivative) hn'
 obtain⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc,htoll⟩:=aaZ hnode he' hl ok
 refine ad3.not_ge (le_trans
  (fit.select hh g ok hst hφ hf he hn ht₀ ht hR h₀ hr ha hs hl hw hk hμ hk₀ hk' hτ ?_)
  (add_le_add le_rfl htoll))
 intro z hz i' j' hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=(show(d:ℚ)≤1096 by exact_mod_cast hd).trans hx
 have h₃:κ*(μ*τ)<o.aQg w u₁ (aab.width H) n+1:=hb.trans_lt (by linarith)
 obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
  h₂ hμ.le h₃ hc hij
 exact hsl z hz i' j' h₅ h₆
end ai8
end aaa.aap
end
end
section
/-! Choose a divisor of exactly the degree gap and retain the residue equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open adI aab abk.Protocol abk.a5m abk.a5m.Orbit
open ProximityPrize.Benchmark
open scoped Classical
variable{k:Type} [Field k]{fam:Family}{a:ℕ}{w:K}
 {B V:Polynomial K}{F:a5j}
theorem dLN[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.aaR B V F a w)
  (lo:a+891≤B.natDegree)(hi:B.natDegree≤a+1096):
  ∃D:Polynomial k,D∣B.map ρ∧D.natDegree=B.natDegree-a ∧
   bF6 ρ fam D (axis ρ F V w):=by
 obtain⟨D,hD,he⟩:=a5v (P:=B.map ρ) (n:=B.natDegree-a)
  (by rw[Polynomial.natDegree_map_eq_of_injective ρ.injective];exact Nat.sub_le ..)
 refine⟨D,hD,he,by omega,by omega,by omega,?_,?_,?_,?_⟩
 · intro z hz
   exact(h.degree z hz).trans (by omega)
 · intro i
   apply IsCoprime.of_isCoprime_of_dvd_left _ hD
   apply IsCoprime.symm
   refine(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
   intro hx
   have hv:(B.map ρ).eval (aSW ρ i)=0:=Polynomial.dvd_iff_isRoot.mp hx
   rw[aSW,Polynomial.eval_map_apply] at hv
   exact(h.agI i) (ρ.injective (hv.trans (map_zero ρ).symm))
 · have ha:=(Polynomial.isCoprime_map ρ).mpr (h.clean w h.anchor)
   rw[h.affine w,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
   exact IsCoprime.of_isCoprime_of_dvd_left
    (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
 · intro z hz
   have ht:=(Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
   rw[h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
   unfold ajz.residue ajz.aH9 axis
   dsimp only
   apply hD.trans
   convert dvd_neg.mpr ht using 1
   rw[map_sub]
   ring
theorem bGt[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.aaR B V F a w)
  (lo:a+891≤B.natDegree)(hi:B.natDegree≤a+1096):
  ∃D S,bF6 ρ fam D S:=by
 obtain⟨D,_,_,hD⟩:=dLN ρ h lo hi
 exact⟨D,_,hD⟩
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
theorem uIH(α β:k):ajj α β 1 0:=by
 constructor
 · rw[pow_zero];exact one_dvd _
 rw[map_one,pow_one,aGg,C_dvd_iff_dvd_coeff]
 intro h
 have hh:=h 0
 simp only[coeff_one,if_pos rfl] at hh
 have:=Polynomial.natDegree_le_of_dvd hh (by simp)
 simp[aGn] at this
theorem bF6.c6I
  (τ:bF6 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:bGa k fam jets)(hR:aeU k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆akt fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (hn:ajI H.totalDegree (Raw.index H) H.totalDegree (Raw.index H)<(I₀.card:ℚ))
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hfix:ai8.Stable g.d jets I₀ ((afd E).comp ρ))
  (fit:nOT φ (toE H) g.d jets I₀ row ajE)(ok:ai8.anJ H.totalDegree (Raw.index H) row)
  (ad3:(ajE:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.neU row H.totalDegree (Raw.index H) a w l e p ajE=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:aji H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 choose μ hμ using fun i=>aIG hA (aSW ρ i) (word ρ fam i)
 have h₁:(toE H).totalDegree≤a:=(ajn _).le.trans hf₀.ajs.size
 have h₂:idx (toE H)≤w:=(ajo _).le.trans hf₀.ajs.width
 have h₄ (t:ℕ):=(ah7 hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [ajn,ajo] at h₄
 have hsav:=aiH.neS hp ((ahg (toE H)).trans h.index.le) fit.width
  (Plane.aPF h.derivative) h₄
 obtain⟨t,ht',y,hy,hy',hny⟩:=interpolate hA τ.positive (S.aAn (l:=l))
  hμ IRSProfile.card_index hφ hf₀ (bdr:=o.aQg w (Raw.index H) (width (toE H))) hsav
 refine hny (fit.aPM h g ok hfix hφ hf he hn ht₀ ht hR hp ad3 hy' ht' τ.anE ?_)
 intro z hz i' j' h1 h2
 have hg:z∈ajR (toE H) (toE (1:ahI k)) jets (akt fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:ahI k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have hdeg:=fit.degree
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact τ.uIF hdeg hμ (fun i=>uIH _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hy hg h1 h2
def ajM(b u:ℕ):=118040^2*aaq.mv b u (ajL b u) b u
theorem ajN(b u:ℕ):(ajM b u:ℚ)=720*ajI b u b u:=by
 rw[ajM,Nat.cast_mul,aaq.ajK (show 33*ajQ u≤ajL b u from le_max_left ..),aeP.ajI]
 push_cast
 ring
structure ajA(b u n p ajE:ℕ):Prop where
 ajC:720*(ajE+1000000*(p+4))+ajM b u≤720*n
 aaS:10000000000000000≤ajE+1000000*(p+4)
 smooth:2379734000000*(2*(u-3)+1)^2*b≤ajE+1000000*(p+4)
 limit:u≤19
structure uID where
 a:ℕ
 w:ℕ
 l:ℕ
 block:aap.Block
 aTa:aap.aiH
def uID.as3(b u p ajE i:ℕ)(row:ai8)(z:uID):Bool:=
 decide (z.a≤z.l) && z.block.dZq b u z.a z.w z.l z.aTa.cap i &&
  z.aTa.neU row b u z.a z.w z.l z.block.scale p ajE
def ovs(b u p ajE j:ℕ)(row:ai8):ℕ→ List uID→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>z.as3 b u p ajE i row && ovs b u p ajE j row (z.block.top+1) zs
structure uIB(b u p ajE i j:ℕ) (row:ai8):Prop where
 get:∀L h,891≤h→h≤1096→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:aiH),o.neU row b u a w l e p ajE=true ∧
   Biv.allowed (131071+h) L m e∧aji b u L h l a w m e δ o.cap
theorem uIG{zs:List uID}(h:ovs b u p ajE j row i zs=true):
  uIB b u p ajE i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[ovs,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[ovs,uID.as3,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=dZo h.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure uIC(b u n L:ℕ) (row:ai8) (ajE:ℕ):Prop where
 ok:ai8.anJ b u row
 proof:∃p,ajA b u n p ajE∧uIB b u p ajE (131962*b) L row
theorem ajA.regular{J:K→ Coord→E}{P:MvPolynomial Coord E}
  (hc:ajA b u n p ajE)(h:Full fam J P b u I₀)(g:MidSetup fam J)
  (hn:n<I₀.card):
  ajE+1000000*(p+4)<(aeZ P J I₀).card:=by
 have hs:=h.ajH g
 have he:((I₀.filter (fun z=>eval (J z) (pderiv 3 P)=0)).card:ℚ) +
   (aeZ P J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 P)=0)
 have hq:720*(↑(ajE+1000000*(p+4):ℕ):ℚ)+(ajM b u:ℚ)≤720*n:=by exact_mod_cast hc.ajC
 rw[ajN] at hq
 unfold aeP.ajF at hs
 apply(Nat.cast_lt (α:=ℚ)).mp
 linarith only[hs,he,hq,(Nat.cast_lt.mpr hn:(n:ℚ)<I₀.card)]
local notation "activeSites" => aeZ (toE H) jets (akt fam jets H)
theorem bF6.c6Q[IsAlgClosed k]
  (τ:bF6 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:bGa k fam jets)
  (hfix:∀z∈fam.aaR,abk.a5m.Orbit.aNz (fam.g z)=fam.g z)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (fit:nOT φ (toE H) g.d jets activeSites row ajE)
  (hp:uIC H.totalDegree (Raw.index H) n j row ajE)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.aaS
 have ht:=hc.aaS.trans_lt hv
 have hs:activeSites⊆akt fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:aeU k (toE H):=
  (aze (E:=E) (aFw.mp hh₁)).short hj ((ajn H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hn:ajI H.totalDegree (Raw.index H) H.totalDegree (Raw.index H) <
   ((activeSites).card:ℚ):=(uIE hp.ok.maximum hh.full.low hc.limit).trans_lt
    (by exact_mod_cast ht)
 have hd:=aFu (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 131962≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.anE (hd₀.trans hd) hh₁ hd
 obtain⟨σ,hσ,hj₀,hz⟩:=bd6 ρ g.properties.deriv hfix
 have hstable:ai8.Stable g.d jets activeSites ((afd E).comp ρ):=
  ⟨σ,hσ,fun z hz=>hj₀ z (h'.inside hz),hz⟩
 exact τ.c6I hh.toAtom h' g hR hφ hf hs he hn ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt hv) hstable fit hp.ok (by exact_mod_cast hv) htest ha hpay
end aaa.aap
end
end
section
/-! The quadratic conjugate over the first three coordinates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n r t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
structure Frame(φ:MvPolynomial Coord E →ₐ[E] Φ) (H G A B Δ:Script):Prop where
 ker:aab.principal φ H
 mdH:Fractions φ.toRingHom
 sep:φ (pd 3 H)≠0
 top:H.degreeOf 3=2
 linear:G.degreeOf 3=1
 nz:φ G≠0
 coeff:active A 1
 ddU:φ A≠0
 mid:active B 2
 ddW:active Δ 2
 sq:φ G^2=φ Δ
 form:G=A*TT+B
def j9T(φ:MvPolynomial Coord E →ₐ[E] Φ)(G:Script)(x y:Φ):Prop:=
 ∃a b d:Φ,a∈floorRing φ∧b∈floorRing φ∧d∈floorRing φ∧d≠0 ∧
  x*d=a+b*φ G∧y*d=a-b*φ G
variable(h:Frame φ H G A B Δ)
theorem t5H(hx:x∈floorRing φ)(G:Script):j9T φ G x x:=
 ⟨x,0,1,hx,zero_mem _,one_mem _,one_ne_zero,by simp,by simp⟩
theorem t5G(φ:MvPolynomial Coord E →ₐ[E] Φ)(G:Script):
  j9T φ G (φ G) (-φ G):=
 ⟨0,1,1,zero_mem _,one_mem _,one_mem _,one_ne_zero,by simp,by simp⟩
namespace j9T
theorem symm(hx:j9T φ G x y):j9T φ G y x:=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 exact⟨a,-b,d,ha,neg_mem hb,hd,hn,by rw[h₂];ring,by rw[h₁];ring⟩
theorem add(hx:j9T φ G x y)(hz:j9T φ G z w):j9T φ G (x+z) (y+w):=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 refine⟨a*r+p*d,b*r+q*d,d*r,add_mem (mul_mem ha hr) (mul_mem hp hd),
  add_mem (mul_mem hb hr) (mul_mem hq hd),mul_mem hd hr,mul_ne_zero hn hn',?_,?_⟩
 · linear_combination r*h₁+d*h₃
 linear_combination r*h₂+d*h₄
include h
theorem unique(hx:j9T φ G x y)(hz:j9T φ G x z):y=z:=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 have hf:=adg h.ker h.top h.linear
  (sub_mem (mul_mem hb hr) (mul_mem hq hd)) (sub_mem (mul_mem ha hr) (mul_mem hp hd))
  (by linear_combination d*h₃-r*h₁)
 apply mul_right_cancel₀ (mul_ne_zero hn hn')
 linear_combination r*h₂-d*h₄+hf.2-φ G*hf.1
theorem mul(hx:j9T φ G x y)(hz:j9T φ G z w):j9T φ G (x*z) (y*w):=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 refine⟨a*p+b*q*φ Δ,a*q+b*p,d*r,add_mem (mul_mem ha hp)
  (mul_mem (mul_mem hb hq) (acF φ h.ddW)),add_mem (mul_mem ha hq) (mul_mem hb hp),
  mul_mem hd hr,mul_ne_zero hn hn',?_,?_⟩
 · rw[mul_mul_mul_comm,h₁,h₃,←h.sq];ring
 rw[mul_mul_mul_comm,h₂,h₄,←h.sq];ring
theorem inv(hx:j9T φ G x y):j9T φ G x⁻¹ y⁻¹:=by
 by_cases hn:x=0
 · subst x
   have hy:y=0:=unique h hx (t5H (zero_mem _) G)
   rw[hy,inv_zero]
   exact t5H (zero_mem _) _
 have hy:y≠0:=fun he=>hn (unique h (he ▸ hx.symm:j9T φ G 0 x)
  (t5H (zero_mem _) G))
 obtain⟨a,b,d,ha,hb,hd,hd',h₁,h₂⟩:=hx
 have eq:a*a-b*b*φ Δ=(x*d)*(y*d):=by rw[h₁,h₂,←h.sq];ring
 refine⟨a*d,-(b*d),a*a-b*b*φ Δ,mul_mem ha hd,neg_mem (mul_mem hb hd),
  sub_mem (mul_mem ha ha) (mul_mem (mul_mem hb hb) (acF φ h.ddW)),
  by rw[eq];exact mul_ne_zero (mul_ne_zero hn hd') (mul_ne_zero hy hd'),?_,?_⟩
 · rw[eq,←mul_assoc,←mul_assoc x⁻¹ x d,inv_mul_cancel₀ hn,one_mul,h₂];ring
 rw[eq,mul_comm (x*d),←mul_assoc,←mul_assoc y⁻¹ y d,inv_mul_cancel₀ hy,one_mul,h₁];ring
end j9T
namespace Frame
include h
theorem lift(x:Φ):∃y,j9T φ G x y:=by
 have ht (i:Coord):∃y,j9T φ G (axis φ i) y:=by
  by_cases hi:i=3
  · subst i
    have ha:=t5H (acF φ (h.coeff.weaken (by decide:(1:Coord)≤2))) G
    have hb:=t5H (neg_mem (acF φ h.mid)) G
    have hz:=j9T.mul h ((t5G φ G).add hb) (j9T.inv h ha)
    have hv:(φ G + -φ B)*(φ A)⁻¹=axis φ 3:=by
     rw[h.form,map_add,map_mul,add_neg_cancel_right,axis,mul_comm (φ A),mul_assoc,
      mul_inv_cancel₀ h.ddU,mul_one]
    rw[hv] at hz
    exact⟨_,hz⟩
  exact⟨_,t5H (acG φ (by omega:i≤2)) G⟩
 have hf (P:Script):∃y,j9T φ G (φ P) y:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact⟨_,t5H (acF φ (aca.mp (abo.const e))) _⟩
  | add P Q hP hQ=>
   obtain⟨_,hp⟩:=hP
   obtain⟨_,hq⟩:=hQ
   rw[map_add]
   exact⟨_,hp.add hq⟩
  | mul_X P i ih=>
   obtain⟨_,hp⟩:=ih
   obtain⟨_,hq⟩:=ht i
   rw[map_mul]
   exact⟨_,j9T.mul h hp hq⟩
 obtain⟨P,Q,hq,hx⟩:=h.mdH x
 obtain⟨_,hp⟩:=hf P
 obtain⟨_,hq'⟩:=hf Q
 have he:=j9T.mul h hp (j9T.inv h hq')
 change φ P=x*φ Q at hx
 change φ Q≠0 at hq
 rw[hx,mul_assoc,mul_inv_cancel₀ hq,mul_one] at he
 exact⟨_,he⟩
def flip(h:Frame φ H G A B Δ):Φ →+* Φ where
 toFun x:=(h.lift x).choose
 map_zero':=j9T.unique h (h.lift 0).choose_spec (t5H (zero_mem _) _)
 map_one':=j9T.unique h (h.lift 1).choose_spec (t5H (one_mem _) _)
 map_add' x y:=j9T.unique h (h.lift _).choose_spec
  ((h.lift x).choose_spec.add (h.lift y).choose_spec)
 map_mul' x y:=j9T.unique h (h.lift _).choose_spec
  (j9T.mul h (h.lift x).choose_spec (h.lift y).choose_spec)
theorem rLz(hx:x∈floorRing φ):h.flip x=x:=
 j9T.unique h (h.lift x).choose_spec (t5H hx G)
theorem j8R(hP:active P 2):h.flip (φ P)=φ P:=
 h.rLz (acF φ hP)
theorem j8Q:h.flip (φ G)= -φ G:=
 j9T.unique h (h.lift _).choose_spec (t5G φ G)
theorem flip_flip(x:Φ):h.flip (h.flip x)=x:=
 j9T.unique h (h.lift _).choose_spec (h.lift x).choose_spec.symm
theorem rLA(ht:Transcendental Z z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃a b c d:Φ,a∈Z∧b∈Z∧c∈Z∧d∈Z ∧
   h.flip z*(c*z+d)=a*z+b∧c*z+d≠0:=by
 have hw:h.flip (h.flip z)∈IntermediateField.adjoin Z {h.flip z}:=by
  refine IntermediateField.adjoin_induction (F:=Z)
   (motive:=fun y _=>h.flip y∈IntermediateField.adjoin Z {h.flip z})
   ?_ ?_ ?_ ?_ ?_ (hgen (h.flip z))
  · rintro _ rfl
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  · intro a
    rw[h.rLz (floor_base (show algebraMap Z Φ a∈Z from a.property))]
    exact IntermediateField.algebraMap_mem _ _
  · intro a b _ _ ha hb
    rw[map_add];exact add_mem ha hb
  · intro a _ ha
    rw[map_inv₀];exact inv_mem ha
  intro a b _ _ ha hb
  rw[map_mul];exact mul_mem ha hb
 rw[h.flip_flip] at hw
 obtain⟨a,b,c,d,he,hn⟩:=abU ht (hgen _) hw
 exact⟨a,b,c,d,a.property,b.property,c.property,d.property,he,hn⟩
end Frame
end bnF
end aaa.Plane
end
end
section
/-! Bounding the transverse conjugate difference via an ordinary-degree ribbon. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n r t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def Low(n:ℕ)(P:Script):=active P 2∧P.totalDegree≤n
theorem Low.mono(hP:Low n P)(h:n≤m):Low m P:=⟨hP.1,hP.2.trans h⟩
theorem Low.add(hP:Low n P)(hQ:Low n Q):Low n (P+Q):=
 ⟨aca.mp ((aca.mpr hP.1).add (aca.mpr hQ.1)),
  acP ((abo.acJ hP.2).add (abo.acJ hQ.2))⟩
theorem Low.neg(hP:Low n P):Low n (-P):=
 ⟨aca.mp ((aca.mpr hP.1).neg),acP (abo.acJ hP.2).neg⟩
theorem Low.mul(hP:Low n P)(hQ:Low m Q):Low (n+m) (P*Q):=
 ⟨acg hP.1 hQ.1,acP ((abo.acJ hP.2).mul (abo.acJ hQ.2))⟩
theorem Low.zero:Low n (0:Script):=⟨aca.mp abo.zero,by simp⟩
theorem Low.one:Low n (1:Script):=⟨aca.mp abo.one,by simp⟩
theorem Low.const(c:E):Low n (MvPolynomial.C c:Script):=
 ⟨aca.mp (abo.const c),by simp⟩
def Short(φ:Script →ₐ[E] Φ)(G:Script)(n:ℕ)(x:Φ):=
 ∃P Q:Script,Low n P∧Low n Q∧x=φ P+φ Q*φ G
structure Size(A B Δ:Script) (b:ℕ):Prop where
 coeff:A.totalDegree+1≤b
 mid:B.totalDegree≤b
 ddW:Δ.totalDegree≤2*b
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)
namespace Short
theorem plain(φ:Script →ₐ[E] Φ)(G:Script)(hp:Low n P):Short φ G n (φ P):=
 ⟨P,0,hp,Low.zero,by simp⟩
theorem zero:Short φ G n 0:=⟨0,0,Low.zero,Low.zero,by simp⟩
theorem add(hx:Short φ G n x)(hy:Short φ G n y):Short φ G n (x+y):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 obtain⟨U,V,hU,hV,rfl⟩:=hy
 exact⟨_,_,hP.add hU,hQ.add hV,by rw[map_add,map_add];ring⟩
theorem neg(hx:Short φ G n x):Short φ G n (-x):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 exact⟨_,_,hP.neg,hQ.neg,by rw[map_neg,map_neg];ring⟩
theorem cast(hx:Short φ G n x)(m:ℕ):Short φ G n (x*(m:Φ)):=by
 induction m with
 | zero=>rw[Nat.cast_zero,mul_zero];exact zero
 | succ m ih=>rw[Nat.cast_succ,mul_add,mul_one];exact ih.add hx
theorem sign(hx:Short φ G n x)(m:ℕ):Short φ G n ((-1:Φ)^m*x):=by
 induction m with
 | zero=>simpa
 | succ m ih=>rw[pow_succ',mul_assoc,neg_one_mul];exact ih.neg
theorem sum{ι:Type}{S:Finset ι}{f:ι→Φ}
  (hx:∀i∈S,Short φ G n (f i)):Short φ G n (∑i∈S,f i):=by
 induction S using Finset.cons_induction with
 | empty=>rw[Finset.sum_empty];exact zero
 | cons i S hi ih=>
  rw[Finset.sum_cons]
  simp only[Finset.forall_mem_cons] at hx
  exact hx.1.add (ih hx.2)
include h
theorem flip(hx:Short φ G n x):Short φ G n (h.flip x):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 exact⟨_,_,hP,hQ.neg,by rw[map_add,map_mul,h.j8R hP.1,h.j8R hQ.1,h.j8Q,map_neg];ring⟩
theorem fixed[CharP Φ 2130706433](hx:Short φ G n x)(he:h.flip x=x):
  ∃P:Script,Low n P∧φ P=x:=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 rw[map_add,map_mul,h.j8R hP.1,h.j8R hQ.1,h.j8Q] at he
 have hn:(2:Φ)≠0:=by simpa using (CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide)
 refine⟨P,hP,mul_left_cancel₀ hn ?_⟩
 linear_combination he
include s
theorem mul(hx:Short φ G n x)(hy:Short φ G m y):
  Short φ G (n+m+2*b) (x*y):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 obtain⟨U,V,hU,hV,rfl⟩:=hy
 have hD:Low (2*b) Δ:=⟨h.ddW,s.ddW⟩
 refine⟨P*U+(Q*V)*Δ,P*V+Q*U,((hP.mul hU).mono (by omega)).add ((hQ.mul hV).mul hD),
  (((hP.mul hV).add (hQ.mul hU)).mono (by omega)),?_⟩
 simp only[map_add,map_mul,←h.sq]
 ring
theorem axis(i:Coord):Short φ G b (φ A*φ (MvPolynomial.X i)):=by
 by_cases hi:i=3
 · subst i
   have hB:Low b B:=⟨h.mid,s.mid⟩
   refine⟨_,1,hB.neg,Low.one,?_⟩
   rw[h.form,map_add,map_mul,map_neg,map_one]
   ring
 have hx:active (MvPolynomial.X i:Script) 2:=by
  intro j hj
  rw[mem_vars_iff_degreeOf_ne_zero,degreeOf_X] at hj
  split at hj<;>omega
 have hA:Low A.totalDegree A:=⟨h.coeff.weaken (by decide),le_rfl⟩
 have hi':Low 1 (MvPolynomial.X i:Script):=⟨hx,(totalDegree_X i).le⟩
 rw[←map_mul]
 exact plain _ _ ((hA.mul hi').mono s.coeff)
theorem j8P(hx:Short φ G (3*b*n) x)(hm:n≤m):
  Short φ G (3*b*m) (φ A^(m-n)*x):=by
 induction m,hm using Nat.le_induction with
 | base=>simpa
 | succ m hm ih=>
  have hA:Low b A:=⟨h.coeff.weaken (by decide),le_trans (Nat.le_succ _) s.coeff⟩
  rw[Nat.succ_sub hm,pow_succ',mul_assoc]
  convert mul h s (plain φ G hA) ih using 1<;>ring
theorem mon(ν:Coord →₀ ℕ)(e:E)(hn:((monomial ν e:Script)).totalDegree≤n):
  Short φ G (3*b*n) (φ A^n*φ (monomial ν e)):=by
 have he:∀P:Script,Short φ G (3*b*P.totalDegree) (φ A^P.totalDegree*φ P) →
   P.totalDegree≤n→Short φ G (3*b*n) (φ A^n*φ P):=by
  intro P hx hp
  have hy:=j8P h s hx hp
  rwa[←mul_assoc,←pow_add,Nat.sub_add_cancel hp] at hy
 refine he _ ?_ hn
 refine MvPolynomial.induction_on_monomial
  (motive:=fun P:Script=>Short φ G (3*b*P.totalDegree) (φ A^P.totalDegree*φ P)) ?_ ?_ ν e
 · intro e
   rw[totalDegree_C,mul_zero,pow_zero,one_mul]
   exact plain _ _ (Low.const _)
 · intro P i ih
   by_cases hp:P=0
   · rw[hp,zero_mul,map_zero,mul_zero];exact zero
   rw[totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X,pow_succ,map_mul,mul_mul_mul_comm]
   convert mul h s ih (axis h s i) using 1<;>ring
theorem expand(hp:P.totalDegree≤n):Short φ G (3*b*n) (φ A^n*φ P):=by
 rw[P.as_sum,map_sum,Finset.mul_sum]
 refine sum fun ν hν=>mon h s _ _ ?_
 exact(totalDegree_monomial_le _ _).trans ((le_totalDegree hν).trans hp)
theorem j8T(hp:∀i≤m,x*z^i∈ag9 φ (fun _=>1) (fun _=>1) n n):
  Short φ G (6*b*n+2*b) ((φ A^n*x)*h.flip (φ A^n*x)*(z-h.flip z)^m):=by
 have hv (i) (hi:i≤m):Short φ G (3*b*n) (φ A^n*x*z^i):=by
  obtain⟨P,hp,_,he⟩:=hp i hi
  rw[mul_assoc (φ A^n) x,←he]
  exact expand h s (acP hp)
 rw[sub_pow,Finset.mul_sum]
 apply sum
 intro i hi
 have hu:=flip h (hv (m-i) (by omega))
 rw[map_mul,map_pow] at hu
 have hr:=((mul h s (hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hu).sign
  (i+m)).cast (m.choose i)
 convert hr using 1<;>ring
end Short
namespace Frame
include h s
theorem j8S[CharP Φ 2130706433]
  (hp:∀i≤2*m,x*z^i∈ag9 φ (fun _=>1) (fun _=>1) n n)(hx:x≠0):
  ∃P Q:Script,Low (6*b*n+2*b) P∧Low (6*b*n+2*b) Q∧φ Q≠0 ∧
   φ P=φ Q*((z-h.flip z)^2)^m:=by
 let y:=φ A^n*x
 have hy:y≠0:=mul_ne_zero (pow_ne_zero n h.ddU) hx
 have hf:h.flip (y*h.flip y)=y*h.flip y:=by rw[map_mul,h.flip_flip,mul_comm]
 have ht:h.flip ((z-h.flip z)^2)=(z-h.flip z)^2:=by
  rw[map_pow,map_sub,h.flip_flip];ring
 have hp':=Short.j8T h s hp
 rw[pow_mul] at hp'
 obtain⟨P,hP,hp₀⟩:=Short.fixed h hp' (by
  change h.flip (y*h.flip y*_)=_
  rw[map_mul,hf,map_pow,ht])
 have ho:=Short.j8T h s (m:=0) (x:=x) (z:=z) (n:=n)
  (fun i hi=>hp i (by omega))
 rw[pow_zero,mul_one] at ho
 obtain⟨Q,hQ,hq₀⟩:=Short.fixed h ho hf
 refine⟨P,Q,hP,hQ,?_,by rw[hq₀];exact hp₀⟩
 rw[hq₀]
 exact mul_ne_zero hy ((map_ne_zero h.flip).mpr hy)
end Frame
end bnF
end aaa.Plane
end
end
section
/-! Fractional coordinates and a quadratic relation over the two-variable base. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
structure nzV(φ:Script →ₐ[E] Φ) (G:Script) (z:Φ) (P Q W:Script):Prop where
 first:active P 2
 second:active Q 2
 last:active W 2
 qnz:φ Q≠0
 wnz:φ W≠0
 eval:z*φ W=φ P+φ Q*φ G
variable(h:Frame φ H G A B Δ)
namespace Frame
include h
theorem ifz[CharP Φ 2130706433](hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  h.flip z≠z:=by
 intro he
 have hv:h.flip (φ G)=φ G:=by
  refine IntermediateField.adjoin_induction (F:=Z) (motive:=fun y _=>h.flip y=y)
   ?_ ?_ ?_ ?_ ?_ (hgen (φ G))
  · rintro _ rfl;exact he
  · intro a
    exact h.rLz (floor_base a.property)
  · intro a b _ _ ha hb
    rw[map_add,ha,hb]
  · intro a _ ha
    rw[map_inv₀,ha]
  intro a b _ _ ha hb
  rw[map_mul,ha,hb]
 rw[h.j8Q] at hv
 have hn:(2:Φ)≠0:=by simpa using (CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide)
 exact mul_ne_zero hn h.nz (by linear_combination -hv)
theorem rLx(hn:h.flip z≠z):∃P Q W,nzV φ G z P Q W:=by
 have ht:j9T φ G z (h.flip z):=(h.lift z).choose_spec
 obtain⟨x,y,t,hx,hy,ht,htn,hz,hf⟩:=ht
 have hyn:y≠0:=by
  intro he
  apply hn
  apply mul_right_cancel₀ htn
  rw[hf,hz,he,zero_mul,add_zero,sub_zero]
 obtain⟨P,U,hP,hU,hu,hp⟩:=acV hx
 obtain⟨Q,V,hQ,hV,hv,hq⟩:=acV hy
 obtain⟨W,J,hW,hJ,hj,hw⟩:=acV ht
 have a:=hU.weaken (by decide:(1:Coord)≤2)
 have b:=hV.weaken (by decide:(1:Coord)≤2)
 have c:=hJ.weaken (by decide:(1:Coord)≤2)
 refine⟨P*V*J,Q*U*J,W*U*V,acg (acg hP b) c,
  acg (acg hQ a) c,acg (acg hW a) b,?_,?_,?_⟩
 · rw[map_mul,map_mul,hq]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero hyn hv) hu) hj
 · rw[map_mul,map_mul,hw]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero htn hj) hu) hv
 simp only[map_mul,hp,hq,hw]
 linear_combination φ U*φ V*φ J*hz
theorem rLy(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃a b c:Φ,a∈Z∧b∈Z∧c∈Z∧(a≠0∨b≠0) ∧
   a*z*h.flip z+b*(z+h.flip z)=c:=by
 obtain⟨a,b,c,d,ha,hb,hc,hd,he,hdn⟩:=h.rLA ht hgen
 have hs:=congrArg h.flip he
 rw[map_mul,map_add,map_mul,map_add,map_mul,h.flip_flip,h.rLz (floor_base ha),
  h.rLz (floor_base hb),h.rLz (floor_base hc),h.rLz (floor_base hd)] at hs
 have h₀:a+d=0:=(mul_eq_zero.mp (show(h.flip z-z)*(a+d)=0 by
  linear_combination he-hs)).resolve_left (sub_ne_zero.mpr hn)
 refine⟨c,d,b,hc,hd,hb,?_,?_⟩
 · by_contra! hcd
   exact hdn (by rw[hcd.1,hcd.2,zero_mul,add_zero])
 linear_combination he+z*h₀
theorem rLw(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃L M N:Script,active L 1∧active M 1∧active N 1∧(L≠0∨M≠0) ∧
   φ L*z*h.flip z+φ M*(z+h.flip z)=φ N:=by
 obtain⟨a,b,c,ha,hb,hc,hnz,he⟩:=h.rLy ht hn hgen
 obtain⟨P,U,hP,hU,hu,hp⟩:=ady ha
 obtain⟨Q,V,hQ,hV,hv,hq⟩:=ady hb
 obtain⟨W,J,hW,hJ,hj,hw⟩:=ady hc
 refine⟨P*V*J,Q*U*J,W*U*V,acg (acg hP hV) hJ,
  acg (acg hQ hU) hJ,acg (acg hW hU) hV,?_,?_⟩
 · rcases hnz with ha|hb
   · left
     have h₀:φ (P*V*J)≠0:=by
      rw[map_mul,map_mul,hp]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hu) hv) hj
     exact fun h=>h₀ (by rw[h,map_zero])
   right
   have h₀:φ (Q*U*J)≠0:=by
    rw[map_mul,map_mul,hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hv) hu) hj
   exact fun h=>h₀ (by rw[h,map_zero])
 simp only[map_mul,hp,hq,hw]
 linear_combination φ U*φ V*φ J*he
end Frame
namespace nzV
variable(r:nzV φ G z P Q W)
include r
theorem rLB:Q≠0∧W≠0:=
 ⟨fun hz=>r.qnz (by rw[hz,map_zero]),fun hz=>r.wnz (by rw[hz,map_zero])⟩
include h
theorem conjugate:h.flip z*φ W=φ P-φ Q*φ G:=by
 have he:=congrArg h.flip r.eval
 rw[map_mul,h.j8R r.last,map_add,map_mul,h.j8R r.first,h.j8R r.second,
  h.j8Q,mul_neg,←sub_eq_add_neg] at he
 exact he
theorem square:(z-h.flip z)^2*φ (W^2)=φ ((2*Q)^2*Δ):=by
 have he:(z-h.flip z)*φ W=2*φ Q*φ G:=by linear_combination r.eval-r.conjugate h
 rw[map_pow,←mul_pow,he,mul_pow,map_mul,map_pow,map_mul,map_ofNat,h.sq]
theorem relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃L M N:Script,active L 1∧active M 1∧active N 1∧(L≠0∨M≠0) ∧
   L*(P^2-Δ*Q^2)+2*M*P*W=N*W^2:=by
 obtain⟨L,M,N,hL,hM,hN,h₀,he⟩:=h.rLw ht hn hgen
 refine⟨L,M,N,hL,hM,hN,h₀,ac3 h.ker h.sep ?_ ?_ ?_⟩
 · apply aca.mp
   have ha:=aca.mpr r.first
   have hb:=aca.mpr r.second
   have hc:=aca.mpr r.last
   have hd:=aca.mpr h.ddW
   have h₁:=aca.mpr (hL.weaken (by decide:(1:Coord)≤2))
   have h₂:=aca.mpr (hM.weaken (by decide:(1:Coord)≤2))
   have h₃:abo (mask (2:Coord)) 0 (2:Script):=by
    simpa only[map_ofNat] using abo.const (w:=mask (2:Coord)) (2:E)
   exact(h₁.mul ((ha.pow 2).sub (hd.mul (hb.pow 2)))).add (((h₃.mul h₂).mul ha).mul hc)
 · exact acg (hN.weaken (by decide)) (aca.mp ((aca.mpr r.last).pow 2))
 simp only[map_add,map_mul,map_sub,map_pow,map_ofNat,←h.sq]
 have hv:φ P^2-φ G^2*φ Q^2=z*φ W*(h.flip z*φ W):=by rw[r.eval,r.conjugate h];ring
 rw[hv]
 linear_combination φ W^2*he-φ M*φ W*r.eval-φ M*φ W*r.conjugate h
end nzV
end bnF
end aaa.Plane
end
end
section
/-! Elementary orders of factors in the three free coordinates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def Exact(F:Script)(n:ℕ)(P:Script):= ∃U:Script,P=F^n*U∧ ¬ F∣U
theorem nLA(hF:Prime F):0<F.totalDegree:=by
 by_contra! h
 obtain he:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
 have hn:F.coeff 0≠0:=fun h=>hF.ne_zero (he.trans (by rw[h,map_zero]))
 exact hF.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
theorem nLB(hF:Prime F)(hp:P≠0)(hd:F^n∣P):n≤P.totalDegree:=by
 induction n generalizing P with
 | zero=>omega
 | succ n ih=>
  obtain⟨Q,hQ⟩:=hd
  rw[pow_succ',mul_assoc] at hQ
  rw[hQ] at hp ⊢
  have hn:=right_ne_zero_of_mul hp
  have ht:=ih hn (dvd_mul_right ..)
  rw[totalDegree_mul_of_isDomain hF.ne_zero hn]
  have:=nLA hF
  omega
theorem nLz(hF:Prime F){c:E}(hc:c≠0):¬ F∣MvPolynomial.C c:=by
 intro he
 have hn:(MvPolynomial.C c:Script)≠0:=(map_ne_zero_iff _ (C_injective Coord E)).mpr hc
 have h:=nLB (n:=1) hF hn (by rwa[pow_one])
 rw[totalDegree_C] at h
 omega
theorem prime_two[CharP E 2130706433](hF:Prime F):¬ F∣(2:Script):=by
 have hn:(2:E)≠0:=by simpa using (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
 simpa only[map_ofNat] using nLz hF hn
namespace Exact
theorem get(hF:Prime F)(hp:P≠0):∃n,Exact F n P:=
 ⟨_,(FiniteMultiplicity.of_prime_left hF hp).exists_eq_pow_mul_and_not_dvd⟩
theorem lower(hp:Exact F n P):F^n∣P:=by
 obtain⟨U,hU,_⟩:=hp
 exact⟨U,hU⟩
theorem upper(hp:Exact F n P)(hF:Prime F)(hd:F^m∣P):m≤n:=by
 by_contra! hn
 obtain⟨U,hU,hu⟩:=hp
 have ht:=(pow_dvd_pow F (Nat.succ_le_of_lt hn)).trans hd
 rw[hU,pow_succ] at ht
 exact hu ((mul_dvd_mul_iff_left (pow_ne_zero n hF.ne_zero)).mp ht)
theorem zero(hp:¬ F∣P):Exact F 0 P:=⟨_,by rw[pow_zero,one_mul],hp⟩
theorem mul(hp:Exact F n P)(hq:Exact F m Q)(hF:Prime F):
  Exact F (n+m) (P*Q):=by
 obtain⟨U,rfl,hu⟩:=hp
 obtain⟨V,rfl,hv⟩:=hq
 exact⟨U*V,by rw[pow_add,mul_mul_mul_comm],fun h=>(hF.dvd_or_dvd h).elim hu hv⟩
theorem pow(hp:Exact F n P)(hF:Prime F)(m:ℕ):Exact F (n*m) (P^m):=by
 obtain⟨U,rfl,hu⟩:=hp
 exact⟨U^m,by rw[mul_pow,pow_mul],fun h=>hu (hF.dvd_of_dvd_pow h)⟩
theorem compare(hp:Exact F n P)(hq:Exact F m Q)(hF:Prime F)(hu:U≠0)
  (he:P*U=Q*V):m≤n+U.totalDegree:=by
 obtain⟨a,ha⟩:=get hF hu
 have hv:F^m∣P*U:=by rw[he];exact dvd_mul_of_dvd_left hq.lower _
 exact((hp.mul ha hF).upper hF hv).trans
  (Nat.add_le_add_left (nLB hF hu ha.lower) n)
end Exact
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)(r:nzV φ G z P Q W)
theorem dd0(hP:active P 2)(hQ:active Q 2):active (P*Q) 2:=acg hP hQ
theorem dd1(hP:active P 2)(n:ℕ):active (P^n) 2:=
 aca.mp ((aca.mpr hP).pow n)
include h s r
theorem nzV.agx[CharP E 2130706433][CharP Φ 2130706433]
  (hn:h.flip z≠z)(hr:aOL φ (fun _=>1) z m t)(hm:0<m)
  (hF:Prime F)(hΔ:Exact F 1 Δ)(hq:Exact F i Q)(hw:Exact F j W):
  2*i+1≤2*j+12*b*t∧2*j≤2*i+1+12*b*t:=by
 obtain⟨c,hc⟩:=hr
 have hh (n:ℕ):
   (2*i+1)*n≤(2*j)*n+(6*b*(2*n*t+c)+2*b) ∧
   (2*j)*n≤(2*i+1)*n+(6*b*(2*n*t+c)+2*b):=by
  obtain⟨d,hd,hd'⟩:=hc (2*n)
  obtain⟨U,V,hU,hV,hv,hu⟩:=h.j8S s (z:=z) (m:=n) (n:=2*n*t+c)
   (fun i hi=>hd' i (hi.trans (Nat.le_mul_of_pos_right _ hm))) hd
  have hv':V≠0:=fun e=>hv (by rw[e,map_zero])
  have hu':U≠0:=fun e=>mul_ne_zero hv
   (pow_ne_zero n (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hn)))) (hu.symm.trans (by rw[e,map_zero]))
  have hs:active (2:Script) 2:=aca.mp (by
   simpa only[map_ofNat] using abo.const (w:=mask (2:Coord)) (2:E))
  have he:(W^2)^n*U=((2*Q)^2*Δ)^n*V:=by
   apply ac3 h.ker h.sep
    (dd0 (dd1 (dd1 r.last _) _) hU.1)
    (dd0 (dd1 (dd0 (dd1 (dd0 hs r.second) _) h.ddW) _) hV.1)
   rw[map_mul,map_mul,map_pow φ (W^2),map_pow φ ((2*Q)^2*Δ),hu,←r.square h,mul_pow]
   ring
  have he₁:=(hw.pow hF 2).pow hF n
  have he₂:=((((Exact.zero (prime_two hF)).mul hq hF).pow hF 2).mul hΔ hF).pow hF n
  rw[zero_add,mul_comm i 2] at he₂
  rw[mul_comm j 2] at he₁
  exact⟨(he₁.compare he₂ hF hu' he).trans (Nat.add_le_add_left hU.2 _),
   (he₂.compare he₁ hF hv' he.symm).trans (Nat.add_le_add_left hV.2 _)⟩
 constructor
 · refine aO1 (c:=6*b*c+2*b) fun n=> ?_
   convert (hh n).1 using 1<;>ring
 refine aO1 (c:=6*b*c+2*b) fun n=> ?_
 convert (hh n).2 using 1<;>ring
end bnF
end aaa.Plane
end
end
section
/-! The derivative of the trace cannot create a pole along a vertical divisor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B D₀₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
theorem adl(hf:dx F=0)(hP:F^n∣P):F^n∣dx P:=by
 obtain⟨U,rfl⟩:=hP
 rw[pderiv_mul,Derivation.leibniz_pow,hf,smul_zero,smul_zero,zero_mul,zero_add]
 exact dvd_mul_right ..
def cross(P W:Script):Script:=dx P*W-P*dx W
theorem vfS[CharP E 2130706433](hF:Prime F)(hf:dx F=0)
  (hQ:F^i∣Q)(hW:F^j∣W)(hΔ:F∣Δ)(hn:W≠0)
  (hL:dx L=0)(hM:dx M=0)(hN:dx N=0)(hl:L≠0∨M≠0)
  (h:L*(P^2-Δ*Q^2)+2*M*P*W=N*W^2):
  F^(i+j)∣cross P W:=by
 let Y₀:=L*P+M*W
 let D₀:=(dx (Δ*Q^2))*W-2*(Δ*Q^2)*dx W
 have h₀:=congrArg dx h
 have htwo:dx (2:Script)=0:=by
  rw[show(2:Script)=1+1 by norm_num,map_add,Derivation.map_one_eq_zero,add_zero]
 simp only[map_add,map_sub,pderiv_mul,htwo,hL,hM,hN,zero_mul,mul_zero,zero_add,add_zero] at h₀
 have hP:dx (P^2)=2*P*dx P:=by rw[sq,pderiv_mul];ring
 have hW':dx (W^2)=2*W*dx W:=by rw[sq,pderiv_mul];ring
 rw[hP,hW'] at h₀
 have he:2*Y₀*cross P W=L*D₀:=by
  unfold Y₀ cross D₀
  rw[pderiv_mul]
  linear_combination W*h₀-2*dx W*h
 have hu:L*cross P W=dx Y₀*W-Y₀*dx W:=by
  unfold cross Y₀
  rw[map_add,pderiv_mul,pderiv_mul,hL,hM]
  ring
 by_cases hv:cross P W=0
 · rw[hv];exact dvd_zero _
 have hy:Y₀≠0:=by
  intro hY
  rw[hY,map_zero,zero_mul,zero_mul,sub_zero] at hu
  have hL':=(mul_eq_zero.mp hu).resolve_right hv
  unfold Y₀ at hY
  rw[hL',zero_mul,zero_add] at hY
  exact hl.elim (fun h=>h hL') (fun h=>mul_ne_zero h hn hY)
 obtain⟨r,hr⟩:=Exact.get hF hy
 obtain⟨t,ht⟩:=Exact.get hF hv
 have hQ':F^(1+i*2)∣Δ*Q^2:=by
  rw[pow_add,pow_one,pow_mul]
  exact mul_dvd_mul hΔ (pow_dvd_pow_of_dvd hQ 2)
 have hC:F^(1+i*2+j)∣D₀:=by
  rw[pow_add _ _ j]
  exact dvd_sub (mul_dvd_mul (adl hf hQ') hW)
   (mul_dvd_mul (dvd_mul_of_dvd_right hQ' _) (adl hf hW))
 have hd:F^(r+j)∣ L*cross P W:=by
  rw[hu,pow_add]
  exact dvd_sub (mul_dvd_mul (adl hf hr.lower) hW)
   (mul_dvd_mul hr.lower (adl hf hW))
 have hd':F^((1+i*2+j)+(r+j))∣2*Y₀*(cross P W)^2:=by
  rw[pow_add _ _ (r+j),show(2:Script)*Y₀*(cross P W)^2=D₀*(L*cross P W) by
   linear_combination cross P W*he]
  exact mul_dvd_mul hC hd
 have ht':=(((Exact.zero (prime_two hF)).mul hr hF).mul (ht.pow hF 2) hF).upper hF hd'
 exact(pow_dvd_pow F (show i+j≤t by omega)).trans ht.lower
end bnF
end aaa.Plane
end
end
section
/-! The odd component of the stationary equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B D₀₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
theorem Frame.chain(h:Frame φ H G A B Δ)(hf:Flow φ d₀ δ)(hp:active P 2):
  φ A*δ (φ P)=φ (abO d₀ A B P)+φ G*φ (dx P):=by
 rewrite [hf.acN hp,abP,map_sub,map_mul,map_mul,h.form,map_add,map_mul]
 ring
theorem Frame.arh(h:Frame φ H G A B Δ)(hf:Flow φ d₀ δ):
  2*φ Δ*(φ A*δ (φ G))=φ G*(φ (abO d₀ A B Δ)+φ G*φ (dx Δ)):=by
 have hu:=congrArg δ h.sq
 rw[pow_two,δ.leibniz,smul_eq_mul] at hu
 rw[←h.chain hf h.ddW]
 linear_combination φ G*φ A*hu-2*φ A*δ (φ G)*h.sq
theorem nzY:active (0:Script) 2:=aca.mp abo.zero
theorem nzW(hP:active P 2)(hQ:active Q 2):active (P+Q) 2:=
 aca.mp ((aca.mpr hP).add (aca.mpr hQ))
theorem dd2(hP:active P 2)(hQ:active Q 2):active (P-Q) 2:=
 aca.mp ((aca.mpr hP).sub (aca.mpr hQ))
theorem abD:active (2:Script) 2:=
 aca.mp (by simpa only[map_ofNat] using abo.const (w:=mask (2:Coord)) (2:E))
theorem Frame.nzX(h:Frame φ H G A B Δ)(d:Derivation ℤ E E)(hp:active P 2):
  active (abO d A B P) 2:=
 dd2 (dd0 (h.coeff.weaken (by decide)) hp.aef) (dd0 h.mid (acB hp))
private theorem nzZ{a b d e f g l p q t u v x s:Φ}
  (h:s^2=d)(hv:2*d*v=s*(e+s*f))
  (he:t*(a+s*b+(g+s*l)*s+q*v)-(p+q*s)*(u+s*x)=0):
  (2*d*(b*t-p*x+(t*g-q*u))+t*q*e)*s+
   (2*d*(t*a-p*u+d*(t*l-q*x))+t*q*d*f)=0:=by
 linear_combination 2*d*he-t*q*hv-(2*d*(t*l-q*x)+t*q*f)*h
theorem nzV.odd(h:Frame φ H G A B Δ)(r:nzV φ G z P Q W)
  (hf:Flow φ d₀ δ)(hz:δ z=0):
  2*Δ*(cross P W+(W*abO d₀ A B Q-Q*abO d₀ A B W)) +
   W*Q*abO d₀ A B Δ=0:=by
 let U₀:=abO d₀ A B
 have h₀:φ W*(φ (U₀ P)+φ G*φ (dx P)+(φ (U₀ Q)+φ G*φ (dx Q))*φ G+
   φ Q*(φ A*δ (φ G)))-(φ P+φ Q*φ G)*(φ (U₀ W)+φ G*φ (dx W))=0:=by
  unfold U₀
  rw[←h.chain hf r.first,←h.chain hf r.second,←h.chain hf r.last,←r.eval]
  have hu:=congrArg δ r.eval
  rw[δ.leibniz,hz,smul_zero,add_zero,map_add,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hu
  linear_combination -φ W*φ A*hu
 have he:=nzZ h.sq (h.arh hf) h₀
 let V₀:=2*Δ*(cross P W+(W*U₀ Q-Q*U₀ W))+W*Q*U₀ Δ
 let V₁:=2*Δ*(W*U₀ P-P*U₀ W+Δ*(W*dx Q-Q*dx W))+W*Q*Δ*dx Δ
 have hV₀:active V₀ 2:=nzW
  (dd0 (dd0 abD h.ddW) (nzW (dd2 (dd0 (acB r.first) r.last)
   (dd0 r.first (acB r.last))) (dd2
    (dd0 r.last (h.nzX d₀ r.second))
    (dd0 r.second (h.nzX d₀ r.last)))))
  (dd0 (dd0 r.last r.second) (h.nzX d₀ h.ddW))
 have hV₁:active V₁ 2:=nzW
  (dd0 (dd0 abD h.ddW) (nzW (dd2
   (dd0 r.last (h.nzX d₀ r.first)) (dd0 r.first (h.nzX d₀ r.last)))
   (dd0 h.ddW (dd2 (dd0 r.last (acB r.second))
    (dd0 r.second (acB r.last))))))
  (dd0 (dd0 (dd0 r.last r.second) h.ddW) (acB h.ddW))
 have he₁:φ V₀*φ G+φ V₁=0:=by
  simp only[V₀,V₁,cross,map_mul,map_ofNat,map_add,map_sub]
  exact he
 have hg:=adg h.ker h.top h.linear (acF φ hV₀) (acF φ hV₁) he₁
 exact ac3 h.ker h.sep hV₀ nzY (by rw[hg.1,map_zero])
end bnF
end aaa.Plane
end
end
section
/-! Vertical prime divisors in the discriminant. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem vu1(D:Derivation ℤ (Script) (Script))(F U:Script)(i:ℕ):
  F*D (F^i*U)=F^i*((i:Script)*U*D F+F*D U):=by
 cases i with
 | zero=>simp
 | succ i=>
  rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
   Nat.succ_sub_one,pow_succ]
  ring
theorem vu0[CharP E 2130706433](hF:Prime F)(hi:i≠j)
  (h₁:i<j+2130706433)(h₂:j< i+2130706433):¬ F∣(i:Script)-j:=by
 have he:(i:E)-(j:E)≠0:=by
  rcases lt_or_gt_of_ne hi with hm|hm
  · have hp:((j-i:ℕ):E)≠0:=(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
     (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw[Nat.cast_sub hm.le] at hp
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hp))
  rw[←Nat.cast_sub hm.le]
  exact(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
 simpa only[map_sub,map_natCast] using nLz hF he
theorem vuZ[CharP E 2130706433](D:Derivation ℤ (Script) (Script))
  (hF:Prime F)(hΔ:Exact F 1 Δ)(hq:Exact F i Q)(hw:Exact F j W)
  (hJ:F^(i+j)∣J)(hp:2*i+1<2*j+2130706433)(hp':2*j<2*i+1+2130706433)
  (he:2*Δ*(J+(W*D Q-Q*D W))+W*Q*D Δ=0):F∣D Δ:=by
 obtain⟨T,hT,ht⟩:=hΔ
 rw[pow_one] at hT
 obtain⟨U,hU,hu⟩:=hq
 obtain⟨V,hV,hv⟩:=hw
 obtain⟨J₀,hJ₀⟩:=hJ
 subst Q W Δ J
 have ha:2*T*(F*(F^(i+j)*J₀)+((F^j*V)*(F*D (F^i*U))-
   (F^i*U)*(F*D (F^j*V))))+(F^j*V)*(F^i*U)*(F*D T+T*D F)=0:=by
  rw[D.leibniz F T,smul_eq_mul,smul_eq_mul] at he
  linear_combination he
 rw[vu1 D F U i,vu1 D F V j] at ha
 have hb:V*U*T*((↑(2*i+1):Script)-↑(2*j))*D F =
   F*(-(2*T*(J₀+(V*D U-U*D V))+V*U*D T)):=by
  apply mul_left_cancel₀ (pow_ne_zero (i+j) hF.ne_zero)
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_add] at ha ⊢
  linear_combination ha
 have hc:F∣D F:=(hF.dvd_or_dvd (show F∣V*U*T*((↑(2*i+1):Script)-↑(2*j))*D F
  from ⟨_,hb⟩)).resolve_left (by
   rw[hF.dvd_mul,hF.dvd_mul,hF.dvd_mul]
   exact not_or_intro (not_or_intro (not_or_intro hv hu) ht)
    (vu0 hF (by omega) hp hp'))
 rw[D.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right hc _)
theorem uIK[CharP E 2130706433][CharP Φ 2130706433]
  (h:Frame φ H G A B Δ)(s:Size A B Δ b)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hs:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t)(hm:0<m)(hp:12*b*t<2130706433)
  (hF:Prime F)(hfv:pd 2 F=0)(hΔ:Exact F 1 Δ):
  F∣abO d₀ A B Δ:=by
 have hgen:=hf.generated h.mdH hz hs
 have hn:=h.ifz hgen
 obtain⟨P,Q,W,r⟩:=h.rLx hn
 obtain⟨i,hi⟩:=Exact.get hF r.rLB.1
 obtain⟨j,hj⟩:=Exact.get hF r.rLB.2
 obtain⟨hh,h₀⟩:=r.agx h s hn hr hm hF hΔ hi hj
 obtain⟨L,M,N,hL,hM,hN,hl,he⟩:=r.relation h ht hn hgen
 have ht₀:=hΔ.lower
 rw[pow_one] at ht₀
 have hx:=vfS hF hfv hi.lower hj.lower ht₀ r.rLB.2
  (hL.silent (by decide:(1:Coord)<2)) (hM.silent (by decide:(1:Coord)<2))
  (hN.silent (by decide:(1:Coord)<2)) hl he
 exact vuZ _ hF hΔ hi hj hx (by omega) (by omega) (r.odd h hf hz)
end bnF
end aaa.Plane
end
end
section
/-! A common part of the two logarithmic derivative numerators. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
/-- Remove the largest common factor of all three polynomials. -/
theorem uIM(Δ U V:Script):
  ∃W R P Q:Script,Δ=W*R∧U=P*R∧V=Q*R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 obtain⟨J,W,P,hW,hP,hp⟩:=peel Δ U
 obtain⟨R,L,Q,hL,hQ,hq⟩:=peel J V
 refine⟨W*L,R,P*L,Q,by rw[hW,hL];ring,by rw[hP,hL];ring,by rw[hQ];ring,?_⟩
 intro F hF hW' hP' hQ'
 have hn:¬F∣L:=fun h=>hF.not_isUnit (hq h hQ')
 exact hF.not_isUnit (hp ((hF.dvd_or_dvd hW').resolve_right hn)
  ((hF.dvd_or_dvd hP').resolve_right hn))
theorem rNB(D:Derivation ℤ (Script) (Script))
  (hd:F^(n+2)∣Δ):F^(n+1)∣D Δ:=by
 obtain⟨P,rfl⟩:=hd
 rw[D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,
  show n+2-1=n+1 by omega]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _)
theorem uIL(hΔ:Δ≠0)
  (h₁:∀F:Script,Prime F→Exact F 1 Δ→F∣U∧F∣V)
  (h₂:∀(F:Script)(n:ℕ),F^(n+2)∣Δ→F^(n+1)∣U∧F^(n+1)∣V):
  ∃W R P Q:Script,Δ=W*R∧U=P*R∧V=Q*R∧W∣R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 obtain⟨W,R,P,Q,hW,hP,hQ,hg⟩:=uIM Δ U V
 refine⟨W,R,P,Q,hW,hP,hQ,?_,hg⟩
 have hn:W*R≠0:=hW ▸ hΔ
 apply(UniqueFactorizationMonoid.dvd_iff_multiplicity_le
  (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)).mpr
 intro F hF
 have hm:Exact F (multiplicity F W) W:=
  (FiniteMultiplicity.of_prime_left hF (left_ne_zero_of_mul hn)).exists_eq_pow_mul_and_not_dvd
 have hn':Exact F (multiplicity F R) R:=
  (FiniteMultiplicity.of_prime_left hF (right_ne_zero_of_mul hn)).exists_eq_pow_mul_and_not_dvd
 let i:=multiplicity F W
 let j:=multiplicity F R
 change Exact F i W at hm
 change Exact F j R at hn'
 change i≤j
 by_contra! he
 have hd:Exact F (i+j) Δ:=hW.symm ▸ hm.mul hn' hF
 have hv:F^(j+1)∣U∧F^(j+1)∣V:=by
  by_cases hi:2≤ i
  · exact h₂ F j ((pow_dvd_pow _ (show j+2≤ i+j by omega)).trans hd.lower)
  rw[show j+1=1 by omega,pow_one]
  exact h₁ F hF (by rwa[show i+j=1 by omega] at hd)
 have hm₀:F∣W:=by
  have:=(pow_dvd_pow F (show 1≤ i by omega)).trans hm.lower
  rwa[pow_one] at this
 obtain⟨R₀,hR,hr⟩:=hn'
 have car (S:Script) (hs:F^(j+1)∣S*R):F∣S:=by
  rw[pow_succ,hR,mul_left_comm S] at hs
  exact(hF.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero j hF.ne_zero)).mp hs)).resolve_right hr
 exact hg F hF hm₀ (car P (hP ▸ hv.1)) (car Q (hQ ▸ hv.2))
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)
include h s
theorem Frame.dd4[CharP E 2130706433][CharP Φ 2130706433]
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hs:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t)(hm:0<m)(hp:12*b*t<2130706433)
  (he:Δ=B^2-A*C₀):
  ∃W R P Q:Script,Δ=W*R ∧
   A*abH d₀ Δ-B*pd 2 Δ=P*R∧abH d₀ Δ*B-pd 2 Δ*C₀=Q*R∧W∣R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 have hn:Δ≠0:=fun he=>pow_ne_zero 2 h.nz (h.sq.trans (by rw[he,map_zero]))
 obtain⟨T,hT,htn,hd⟩:=hf.adN h.ker h.mdH h.sep hz ht hs
  h.coeff h.mid h.ddW h.nz h.sq h.form
 apply uIL hn
 · intro F hF hΔ
   have hi:=hΔ.lower
   rw[pow_one] at hi
   have hu:F∣A*abH d₀ Δ-B*pd 2 Δ:=by
    rcases hF.dvd_or_dvd (hi.trans hd) with h|ht'
    · exact hF.dvd_of_dvd_pow h
    obtain⟨U,hU⟩:=ht'
    have hh:T=F*U:=hU
    have hx:active F 1:=by
     intro i hi'
     have hv:=mem_vars_iff_degreeOf_ne_zero.mp hi'
     apply hT
     rw[mem_vars_iff_degreeOf_ne_zero,hh,degreeOf_mul_eq hF.ne_zero
      (right_ne_zero_of_mul (show F*U≠0 by rwa[←hh]))]
     omega
    exact uIK h s hf hz ht hs hr hm hp hF (hx.silent (by decide)) hΔ
   refine⟨hu,?_⟩
   by_cases ha:F∣A
   · have hb:F∣B:=hF.dvd_of_dvd_pow (show F∣B^2 by
      rw[he] at hi
      exact(dvd_sub_left (dvd_mul_of_dvd_left ha C₀)).mp hi)
     have hc:F∣pd 2 Δ:=by
      rw[he,map_sub,pow_two,pderiv_mul,pderiv_mul,h.coeff.silent (by decide:(1:Coord)<2),
       zero_mul,zero_add]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hb _))
       (dvd_mul_of_dvd_left ha _)
     exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hc _)
   have h₀:A*(abH d₀ Δ*B-pd 2 Δ*C₀) =
     B*(A*abH d₀ Δ-B*pd 2 Δ)+Δ*pd 2 Δ:=by linear_combination -pd 2 Δ*he
   exact(hF.dvd_or_dvd (show F∣A*(abH d₀ Δ*B-pd 2 Δ*C₀) from
    h₀.symm ▸ dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left hi _))).resolve_left ha
 intro F n hF
 have h₀:=rNB (abH d₀) hF
 have h₁:=rNB ((pd 2).restrictScalars ℤ) hF
 exact⟨dvd_sub (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _),
  dvd_sub (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _)⟩
end bnF
end aaa.Plane
end
end
section
/-! Residues along divisors through the lower coordinates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
local notation "XX" => (MvPolynomial.X 2 : Script)
theorem rNA(hd:F∣A)(hn:A≠0)(i:Coord):F.degreeOf i≤A.degreeOf i:=by
 obtain⟨P,rfl⟩:=hd
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 omega
theorem rNC(hA:A.degreeOf 1≠0):∃F:Script,Prime F∧F∣A∧F.degreeOf 1≠0:=by
 induction A using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hA (degreeOf_zero _)).elim
 | h₂ A h=>
  have hn:A.degreeOf 1≤(1:Script).degreeOf 1:=rNA h.dvd one_ne_zero 1
  exact(hA (by simpa using hn)).elim
 | h₃ A F ha hf ih=>
  by_cases hh:F.degreeOf 1=0
  · rw[degreeOf_mul_eq hf.ne_zero ha,hh,zero_add] at hA
    obtain⟨Q,hq,hd,ht⟩:=ih hA
    exact⟨Q,hq,dvd_mul_of_dvd_right hd _,ht⟩
  exact⟨F,hf,dvd_mul_right ..,hh⟩
section
variable{S:Type} [CommRing S]
def reduce(f:Script →+* S):Script →+* Polynomial S:=
 eval₂Hom ((Polynomial.C.comp f).comp MvPolynomial.C)
  (fun i:Coord=>if i=2 then Polynomial.X else Polynomial.C (f (MvPolynomial.X i)))
theorem fAd(f:Script →+* S)(i:Coord):
  reduce f (MvPolynomial.X i) =
   if i=2 then Polynomial.X else Polynomial.C (f (MvPolynomial.X i)):=by
 unfold reduce
 exact eval₂_X ..
theorem restore(f:Script →+* S):
  (Polynomial.evalRingHom (f XX)).comp (reduce f)=f:=by
 refine MvPolynomial.ringHom_ext (fun a=> ?_) (fun i=> ?_)
 · change Polynomial.eval (f XX) (reduce f (MvPolynomial.C a))=_
   rw[reduce,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,Polynomial.eval_C]
 change Polynomial.eval (f XX) (reduce f (MvPolynomial.X i))=_
 rw[fAd]
 split
 · subst i
   exact Polynomial.eval_X
 exact Polynomial.eval_C
theorem rNF(f:Script →+* S)(hp:P.degreeOf 2=0):
  reduce f P=Polynomial.C (f P):=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun ν hν=> ?_
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod,map_mul,map_prod,map_mul,map_prod]
 congr 1
 · rw[reduce,eval₂Hom_C]
   rfl
 refine Finset.prod_congr rfl fun i hi=> ?_
 have hn:i≠2:=by
  intro h
  subst i
  exact mem_vars_iff_degreeOf_ne_zero.mp ((mem_vars_iff_mem_support _).mpr ⟨_,hν,hi⟩) hp
 rw[map_pow,map_pow,map_pow,fAd,if_neg hn]
theorem rNG[CharP E 2130706433][IsDomain S](f:Script →+* S)
  (hp:P.degreeOf 2≤1)(hn:f (dx P)≠0):
  (reduce f P).natDegree=1:=by
 have hd:(dx P).degreeOf 2=0:=by
  have:=degreeOf_pderiv_le_sub_one 2 P
  omega
 have hs:(P-XX*dx P).degreeOf 2=0:=by
  have hl:(P-XX*dx P).degreeOf 2≤1:=by
   refine(degreeOf_sub_le ..).trans (max_le hp ((degreeOf_mul_le ..).trans ?_))
   rw[degreeOf_X_self,hd]
  by_contra h
  apply abG (by omega:(P-XX*dx P).degreeOf 2<2130706433) h
  have hh:dx (dx P)=0:=
   pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hd)
  rw[map_sub,pderiv_mul,pderiv_X_self,hh,mul_zero,one_mul,add_zero,sub_self]
 have he:reduce f P=Polynomial.C (f (P-XX*dx P))+Polynomial.X*Polynomial.C (f (dx P)):=by
  rw[←rNF f hs,←rNF f hd,map_sub,map_mul,fAd,if_pos rfl,sub_add_cancel]
 have hX:(Polynomial.X*Polynomial.C (f (dx P))).natDegree=1:=by
  rw[Polynomial.natDegree_X_mul (Polynomial.C_ne_zero.mpr hn),Polynomial.natDegree_C]
 rw[he,Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw[Polynomial.natDegree_C,hX];decide),hX]
end
theorem rNE[CharP E 2130706433](hF:Prime F)
  (hfx:F.degreeOf 2=0)(hf:F∣A)
  (ht:P.degreeOf 2≤1)(ht':¬F∣dx P)
  (he:W^2*P=B^2-A*C₀):F∣W:=by
 let I:Ideal (Script):=Ideal.span {F}
 letI:I.IsPrime:=(Ideal.span_singleton_prime hF.ne_zero).mpr hF
 let f:=Ideal.Quotient.mk I
 have hzero (U:Script):f U=0↔F∣U:=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 have hφ:reduce f F=0:=by rw[rNF f hfx,(hzero F).mpr dvd_rfl,map_zero]
 have hA:reduce f A=0:=by
  obtain⟨Q,rfl⟩:=hf
  rw[map_mul,hφ,zero_mul]
 have hp:(reduce f P).natDegree=1:=rNG f ht ((hzero _).not.mpr ht')
 have hv:=congrArg (reduce f) he
 rw[map_mul,map_pow,map_sub,map_pow,map_mul,hA,zero_mul,sub_zero] at hv
 by_contra hw
 have hw':reduce f W≠0:=by
  intro h
  have h₀:=DFunLike.congr_fun (restore f) W
  rw[RingHom.comp_apply,h,map_zero] at h₀
  exact hw ((hzero _).mp h₀.symm)
 have hn:reduce f P≠0:=by intro h;rw[h,Polynomial.natDegree_zero] at hp;omega
 have hy:=congrArg Polynomial.natDegree hv
 rw[Polynomial.natDegree_mul (pow_ne_zero _ hw') hn,Polynomial.natDegree_pow,
  Polynomial.natDegree_pow,hp] at hy
 omega
theorem rND(hF:Prime F)(hfx:F.degreeOf 2=0)(hf:F∣A)
  (hW:F∣W)(hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*abH d₀ Δ-B*dx Δ=U*Q)
  (hv:abH d₀ Δ*B-dx Δ*C₀=V*Q):
  F∣U∧F∣V:=by
 have hΔ:F∣Δ:=by rw[hd'];exact dvd_mul_of_dvd_left hW _
 have hb:F∣B:=hF.dvd_of_dvd_pow (show F∣B^2 by
  rw[he] at hΔ
  exact(dvd_sub_left (dvd_mul_of_dvd_left hf C₀)).mp hΔ)
 have hq:=right_ne_zero_of_mul (show W*Q≠0 by rwa[←hd'])
 obtain⟨j,hj⟩:=Exact.get hF hq
 have ht:F^(j+1)∣Δ:=by
  rw[hd',pow_succ',mul_comm _ (F^j)]
  rw[mul_comm W]
  exact mul_dvd_mul hj.lower hW
 have hx:F^(j+1)∣dx Δ:=adl
  (pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hfx)) ht
 have hz:F^j∣abH d₀ Δ:=by
  cases j with
  | zero=>rw[pow_zero];exact one_dvd _
  | succ j=>exact rNB _ ht
 have hu':F^(j+1)∣U*Q:=by
  rw[←hu]
  exact dvd_sub (by rw[pow_succ'];exact mul_dvd_mul hf hz)
   (dvd_mul_of_dvd_right hx _)
 have hv':F^(j+1)∣V*Q:=by
  rw[←hv]
  exact dvd_sub (by rw[pow_succ];exact mul_dvd_mul hz hb)
   (dvd_mul_of_dvd_left hx _)
 obtain⟨Q₀,hQ,hQ₀⟩:=hj
 have h₀ (S:Script) (hs:F^(j+1)∣S*Q):F∣S:=by
  rw[hQ,pow_succ,mul_left_comm S] at hs
  exact(hF.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero j hF.ne_zero)).mp hs)).resolve_right hQ₀
 exact⟨h₀ U hu',h₀ V hv'⟩
theorem bnN[CharP E 2130706433]
  (ha:active A 1)(han:A≠0)
  (hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*abH d₀ Δ-B*dx Δ=U*Q)
  (hv:abH d₀ Δ*B-dx Δ*C₀=V*Q)
  (hmin:∀F:Script,Prime F→F∣W→F∣U→F∣V→False)
  (hq:W∣Q)(hdeg:W.degreeOf 2<Q.degreeOf 2)
  (hΔ:Δ.weightedTotalDegree Fin.val≤2*u-6)(h₀:7≤u):
  A.weightedTotalDegree Fin.val=0∨W.weightedTotalDegree Fin.val≤u-5:=by
 by_cases hA:A.degreeOf 1=0
 · left
   exact acQ (by
    intro i hi
    have hi':=ha i hi
    by_contra hh
    have h₁:i=1:=by omega
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (h₁.symm ▸ hA))
 right
 by_contra! hw
 obtain⟨F,hF,hf,hfn⟩:=rNC hA
 have hfx:F.degreeOf 2=0:=by
  have hx:A.degreeOf 2=0:=by
   by_contra h
   have:=ha 2 (mem_vars_iff_degreeOf_ne_zero.mpr h)
   contradiction
  exact Nat.eq_zero_of_le_zero ((rNA hf han 2).trans hx.le)
 obtain⟨T,hT⟩:=hq
 have hwq:W*Q≠0:=hd' ▸ hd
 have hW:=left_ne_zero_of_mul hwq
 have hQ:=right_ne_zero_of_mul hwq
 have ht:T≠0:=right_ne_zero_of_mul (show W*T≠0 by rwa[←hT])
 rw[hd',weightedTotalDegree_mul _ _ _ hW hQ,hT,weightedTotalDegree_mul _ _ _ hW ht] at hΔ
 rw[hT,degreeOf_mul_eq hW ht] at hdeg
 have hc:T.weightedTotalDegree Fin.val≤2:=by omega
 have hx:T.degreeOf 2=1:=by have:=abR T;omega
 have hdx:dx T≠0:=abG (by omega) (by omega)
 have hs:¬F∣dx T:=by
  intro hf'
  have hh:(dx T).weightedTotalDegree Fin.val≤0:=
   Finset.sup_le_iff.mpr ((show abo Fin.val 2 T from Finset.sup_le_iff.mp hc).pd 2)
  have h₁:=abQ (dx T) 1
  change 1*_≤_ at h₁
  have:=rNA hf' hdx 1
  omega
 have hy:W^2*T=B^2-A*C₀:=by rw[pow_two,mul_assoc,←hT,←hd',he]
 have hm:=rNE hF hfx hf hx.le hs hy
 obtain⟨h₁,h₂⟩:=rND hF hfx hf hm hd hd' he hu hv
 exact hmin F hF hm h₁ h₂
end bnF
end aaa.Plane
end
end
section
/-! Refining the weighted degree by the X₂-degree resolves ties in a square. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def bnG(i:Coord):ℕ:=16*i.val+if i=2 then 1 else 0
theorem bnH(ν:Coord →₀ ℕ):
  Finsupp.weight bnG ν=16*Finsupp.weight Fin.val ν+ν 2:=by
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,bnG,smul_eq_mul]
 omega
theorem bnK(P:Script):
  16*P.weightedTotalDegree Fin.val≤P.weightedTotalDegree bnG:=by
 by_cases h:P=0
 · simp[h,weightedTotalDegree]
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr h)
  (Finsupp.weight Fin.val)
 rw[weightedTotalDegree,he]
 have:=agZ bnG P ν hν
 rw[bnH] at this
 omega
theorem bnI(P:Script):
  P.weightedTotalDegree bnG≤16*P.weightedTotalDegree Fin.val+P.degreeOf 2:=by
 refine agS.mpr fun ν hν=> ?_
 rw[bnH]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ (agZ Fin.val P ν hν))
  (le_degreeOf_of_mem_support _ hν)
theorem bnJ(hx:P.degreeOf 2=1)(hp:P.weightedTotalDegree Fin.val≤2):
  P.weightedTotalDegree bnG=33:=by
 have hu:=bnI P
 have hn:P≠0:=fun h=>by rw[h,degreeOf_zero] at hx;omega
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun μ=>μ 2)
 rw[degreeOf_eq_sup,he] at hx hu
 have hm:=agZ bnG P ν hν
 rw[bnH] at hm
 have hs:Finsupp.weight Fin.val ν=ν 1+2*ν 2+3*ν 3:=by
  rw[Finsupp.weight_eq_sum]
  simp[Fin.sum_univ_succ,smul_eq_mul]
  omega
 omega
theorem bnL(hn:Q.weightedTotalDegree bnG<P.weightedTotalDegree bnG):
  P.weightedTotalDegree bnG=(P+Q).weightedTotalDegree bnG:=by
 have hu:(P+Q-Q).weightedTotalDegree bnG≤ max ((P+Q).weightedTotalDegree bnG)
   (Q.weightedTotalDegree bnG):=
  agS.mpr ((agS.mp (le_max_left _ _)).sub (agS.mp (le_max_right _ _)))
 rw[add_sub_cancel_right] at hu
 exact le_antisymm ((le_max_iff.mp hu).resolve_right hn.not_ge)
  (agS.mpr ((agS.mp le_rfl).add (agS.mp hn.le)))
theorem bnO(hA:A.weightedTotalDegree Fin.val=0)(hc:abo Fin.val u C₀)
  (hB:W^2*P=B^2-A*C₀)(hn:W≠0)(h₀:7≤u)(hx:P.degreeOf 2=1)
  (hP:P.weightedTotalDegree Fin.val≤2):
  W.weightedTotalDegree Fin.val≤u-5:=by
 by_contra! hw
 have hp:P≠0:=fun h=>by rw[h,degreeOf_zero] at hx;omega
 have hh:(W^2*P).weightedTotalDegree bnG=2*W.weightedTotalDegree bnG+33:=by
  rw[weightedTotalDegree_mul _ _ _ (pow_ne_zero 2 hn) hp,pow_two,
   weightedTotalDegree_mul _ _ _ hn hn,bnJ hx hP,two_mul]
 have hz:(A*C₀).weightedTotalDegree bnG<(W^2*P).weightedTotalDegree bnG:=by
  have ha:A.weightedTotalDegree bnG≤0:=by
   have:=bnI A
   have:=abR A
   omega
  have hc':=bnI C₀
  have h₁:=abR C₀
  have h₂:C₀.weightedTotalDegree Fin.val≤u:=agS.mpr hc
  have ht:=bnK W
  apply lt_of_le_of_lt (show(A*C₀).weightedTotalDegree bnG≤0+C₀.weightedTotalDegree bnG from
   agS.mpr ((agS.mp ha).mul (agS.mp le_rfl)))
  omega
 have he:=bnL hz
 rw[show W^2*P+A*C₀=B^2 by rw[hB,sub_add_cancel],hh] at he
 by_cases hb:B=0
 · simp[hb,weightedTotalDegree] at he
 rw[pow_two B,weightedTotalDegree_mul bnG B B hb hb] at he
 omega
theorem bnM[CharP E 2130706433]
  (ha:active A 1)(han:A≠0)(hc:abo Fin.val u C₀)
  (hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*abH d₀ Δ-B*pd 2 Δ=U*Q)
  (hv:abH d₀ Δ*B-pd 2 Δ*C₀=V*Q)
  (hmin:∀F:Script,Prime F→F∣W→F∣U→F∣V→False)
  (hq:W∣Q)(hdeg:W.degreeOf 2<Q.degreeOf 2)
  (hΔ:Δ.weightedTotalDegree Fin.val≤2*u-6)(h₀:7≤u):
  W.weightedTotalDegree Fin.val≤u-5:=by
 rcases bnN ha han hd hd' he hu hv hmin hq hdeg hΔ h₀ with hA|hA
 · by_contra! hw
   obtain⟨T,hT⟩:=hq
   have hwq:W*Q≠0:=hd' ▸ hd
   have hW:=left_ne_zero_of_mul hwq
   have hQ:=right_ne_zero_of_mul hwq
   have ht:T≠0:=right_ne_zero_of_mul (show W*T≠0 by rwa[←hT])
   rw[hd',weightedTotalDegree_mul _ _ _ hW hQ,hT,weightedTotalDegree_mul _ _ _ hW ht] at hΔ
   rw[hT,degreeOf_mul_eq hW ht] at hdeg
   have h₁:T.weightedTotalDegree Fin.val≤2:=by omega
   have hx:T.degreeOf 2=1:=by have:=abR T;omega
   have hy:W^2*T=B^2-A*C₀:=by rw[pow_two,mul_assoc,←hT,←hd',he]
   exact hw.not_ge (bnO hA hc hy hW h₀ hx h₁)
 exact hA
end bnF
end aaa.Plane
end
end
section
/-! Improved speed of a quadratic chart with a small stationary generator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{v:ℕ}
def discr(H:Script):=middle H^2-pd 3 (pd 3 H)*acM H
theorem qsL[CharP E 2130706433]
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤39):
  active (middle H) 2∧active (acM H) 2:=by
 obtain⟨h₄,h₅,h₆⟩:=acL (abo.acJ hb) (by decide)
 have hb':active (middle H) 2:=by
  apply acC (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (acP h₅)) (by decide))
  rw[middle,map_sub,pderiv_mul,ha.silent (show(1:Coord)<3 by decide)]
  simp
 refine⟨hb',acC (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (acP h₆)) (by decide)) ?_⟩
 simp only[acM,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(1:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem ddX{w:Coord→ℕ}(hw:abo w b H)(hh:2*w 3≤b):
  abo w (2*b-2*w 3) (discr H):=by
 obtain⟨ha,hb,hc⟩:=acL hw hh
 exact((hb.pow 2).mono (by omega)).sub ((ha.mul hc).mono (by omega))
theorem package[CharP E 2130706433](hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:2≤b)(hu:b≤39):
  Frame φ H (pd 3 H) (pd 3 (pd 3 H)) (middle H) (discr H) ∧
  Size (pd 3 (pd 3 H)) (middle H) (discr H) b ∧
  discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H):=by
 have he:discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H):=by unfold discr acM middle;ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ (pd 3 H)^2=φ (discr H):=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:(pd 3 H).degreeOf 3=1:=by
  have:=acX ha₀
  have:=degreeOf_pderiv_le_sub_one 3 H
  omega
 obtain⟨hB,hC⟩:=qsL ha (hb.trans hu)
 have hAn:=acb hp hH (ha.weaken (by decide:(1:Coord)≤2)) ha₀
 have hΔ:=dd2 (dd1 hB 2) (dd0 (ha.weaken (by decide)) hC)
 obtain⟨ha₁,hb₁,hc₁⟩:=acL (abo.acJ hb) (show 2*1≤b by omega)
 have hd₁:(pd 3 (pd 3 H)).totalDegree≤b-2:=acP ha₁
 have hd₂:(middle H).totalDegree≤b-1:=acP hb₁
 have hd₃:(discr H).totalDegree≤2*b-2:=acP (ddX (abo.acJ hb) hl)
 exact⟨⟨hp,hφ,hH,hd,hg,hH,ha,hAn,hB,hΔ,he',by unfold middle;ring⟩,
  ⟨by omega,by omega,by omega⟩,he⟩
theorem ddV(hΔ:Δ=W*Q)(hn:Δ≠0)(hd:W∣Q)
  (hg:W.degreeOf 2<Q.degreeOf 2)
  (h₀:Δ.totalDegree≤2*b-2)
  (h₁:Δ.weightedTotalDegree Fin.val≤2*u-6)
  (hs:6≤u)(he:v=1∨v=2∧Δ.degreeOf 2%2=0):
  W.totalDegree≤b-2∧W.weightedTotalDegree Fin.val≤u-3-v:=by
 obtain⟨P,hP⟩:=hd
 rw[hΔ] at hn h₀ h₁ he
 have hW:=left_ne_zero_of_mul hn
 have hQ:=right_ne_zero_of_mul hn
 rw[hP] at hQ
 have hR:=right_ne_zero_of_mul hQ
 have hQ':=right_ne_zero_of_mul hn
 rw[degreeOf_mul_eq hW hQ',hP,degreeOf_mul_eq hW hR] at he
 rw[hP,degreeOf_mul_eq hW hR] at hg
 rw[totalDegree_mul_of_isDomain hW hQ',hP,totalDegree_mul_of_isDomain hW hR] at h₀
 rw[weightedTotalDegree_mul _ _ _ hW hQ',hP,weightedTotalDegree_mul _ _ _ hW hR] at h₁
 have:=degreeOf_le_totalDegree P 2
 have:=abR P
 omega
theorem quick[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:abo Fin.val u H)(hs:6≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433)
  (he:v=1∨v=2∧((discr H).degreeOf 2%2=0∨7≤u)):
  ∃R V,adJ d₀ H R V (2*b-4) (2*u-8-v):=by
 obtain⟨h,s,heq⟩:=package hp hφ hH hd ha₀ ha hb (by omega) hh
 obtain⟨W,Q,U,V,hW,hu,hv,hwq,hsharp⟩:=h.dd4 s hf hz ht hx hr hm ht₀ (C₀:=acM H) rfl
 let A₀:=pd 3 (pd 3 H)
 let B₀:=middle H
 let Δ₀:=discr H
 have hn:discr H≠0:=fun e=>pow_ne_zero 2 hH (h.sq.trans (by rw[e,map_zero]))
 have hn':W*Q≠0:=hW ▸ hn
 have hl':active (W*Q) 2:=hW ▸ h.ddW
 have hdeg:=hf.abu hp hφ hH hz ht hx hH hl' (W:=1)
  (aca.mp abo.one) one_ne_zero (h.sq.trans (congrArg φ hW))
  (abJ hp hd h.linear) (by rwa[mul_one])
 have hdeg':1≤Δ₀.degreeOf 2:=by
  unfold Δ₀
  rw[hW,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
  omega
 have h₀:Δ₀.totalDegree≤2*b-2:=
  acP (ddX (abo.acJ hb) (by change 2*1≤b;omega))
 have h₁:Δ₀.weightedTotalDegree Fin.val≤2*u-6:=
  Finset.sup_le_iff.mpr (ddX hw hs)
 have hvv:v≤2:=by omega
 obtain⟨hWb,hWu⟩:W.totalDegree≤b-2∧W.weightedTotalDegree Fin.val≤u-3-v:=by
  rcases he with he|⟨he,he' | he'⟩
  · exact ddV hW hn hwq hdeg h₀ h₁ hs (Or.inl he)
  · exact ddV hW hn hwq hdeg h₀ h₁ hs (Or.inr ⟨he,he'⟩)
  have hwb:=(ddV hW hn hwq hdeg h₀ h₁ hs (v:=1) (Or.inl rfl)).1
  have hwu:=bnM h.coeff ha₀ (acL hw hs).2.2 hn hW rfl hu hv hsharp hwq hdeg h₁ he'
  exact⟨hwb,by omega⟩
 let L:=2*A₀*(W*1)
 let N:=abE d₀ A₀ B₀ 1 W U V
 have hL:active L 2:=dd0
  (dd0 abD (h.coeff.weaken (by decide))) (by rw[mul_one];exact(abB hl' hn').1)
 have he':Δ₀=W*(1*Q):=by rw[one_mul];exact hW
 have hu':U*(1*Q)=A₀*abH d₀ Δ₀-B₀*pd 2 Δ₀:=by rw[one_mul];exact hu.symm
 have hv':Q*V=abH d₀ Δ₀*B₀-pd 2 Δ₀*acM H:=by rw[mul_comm];exact hv.symm
 have hm':φ N=φ L*δ (φ TT):=
  hf.aeC h.coeff h.ddU h.mid h.ddW h.sq h.form h.nz rfl he' hu' hv'
 refine⟨L,N,hL,?_,?_,aee he' heq,aed hp hH hf hm'⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=acL (abo.acJ hb) (show 2*1≤b by omega)
   have ha':abo (fun _=>1) (b-2) (W*1):=by rw[mul_one];exact abo.acJ hWb
   exact ad1 he' hn hu' hv' ha₁ hb₁ hc₁ ha'
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change b-2+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[aeD];exact hdeg'.trans (degreeOf_le_totalDegree Δ₀ 2)) (adL 3)
 obtain⟨ha₁,hb₁,hc₁⟩:=acL hw hs
 have ha':abo Fin.val (u-3-v) (W*1):=by rw[mul_one];exact Finset.sup_le_iff.mp hWu
 exact ad1 he' hn hu' hv' ha₁ hb₁ hc₁ ha' hs (by decide:(2:Coord).val+1=(3:Coord).val)
  (by change u-3-v+(u-6)+1≤_;omega) (Nat.zero_le _)
  (by have:=abR Δ₀;change 2≤_;omega) (adK 3)
end bnF
end aaa.Plane
end
end
section
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem ddQ[CharP E 2130706433](hd:H.degreeOf 3=2):pd 3 (pd 3 H)≠0:=by
 intro h
 have hb:H.degreeOf 3≤1:=by
  rw[degreeOf_le_iff]
  intro m hm
  by_contra! he
  have hu:=le_degreeOf_of_mem_support 3 hm
  have h₁:Finsupp.single 3 1≤ m:=
   Finsupp.single_le_iff.mpr (by omega)
  obtain⟨ν,rfl⟩:=exists_add_of_le h₁
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu he
  have h₂:Finsupp.single 3 1≤ν:=
   Finsupp.single_le_iff.mpr (by omega)
  obtain⟨ν,rfl⟩:=exists_add_of_le h₂
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu he
  have hz:ν 3=0:=by omega
  have hv:=congrArg (fun F:Script=>F.coeff ν) h
  change (pd 3 (pd 3 H)).coeff ν=_ at hv
  rw[coeff_pderiv,coeff_pderiv] at hv
  have hv':(2:E)≠0:=by
   rw[show(2:E)=(↑(2:ℕ)) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433]
   decide
  have hv₀:H.coeff (ν+Finsupp.single 3 1+Finsupp.single 3 1)≠0:=
   mem_support_iff.mp (by simpa only[add_comm,add_left_comm,add_assoc] using hm)
  exact(mul_ne_zero hv₀ hv') (by simpa[hz,one_add_one_eq_two] using hv)
 omega
theorem speed[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:abo Fin.val u H)(hs:7≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433):
  ∃R V,adJ d₀ H R V (2*b-4) (2*u-10):=by
 obtain⟨c,_,hc⟩:=aib.ddN hp (aib.ddO hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:abo (aib.scale (c+3)) ((c+3)*2) H:=agS.mp hc
  have cap₀:abo (aib.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[aib.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[aib.ddP] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=quick hp hφ hH hd (ddQ hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=2) (.inr ⟨rfl,.inr hs⟩)
 rwa[show 2*u-8-2=2*u-10 by omega] at hv
def ddM(φ:Script →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(b:ℕ):=
 ∀{z:Φ} {m t:ℕ},δ z=0→Transcendental (base φ 2) z→aOL φ (fun _=>1) z m t →
  0<m→12*b*t<2130706433 →
  ∃v:Fin 2→Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {z}) v
theorem hKG[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:aeO φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:abo Fin.val u H)(hs:7≤u):
  (∃R V,adJ d₀ H R V (2*b-4) (2*u-10))∨ddM φ δ b:=by
 by_cases hq:∃R V,adJ d₀ H R V (2*b-4) (2*u-10)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=ae9 hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (speed hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
end bnF
end aaa.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
namespace ai5
open aaf
variable{δ₀:Derivation ℤ Φ Φ}
def ajO(b u:ℕ):=118040^2*aaq.mv b u (ajL b u) (b-2) (u-6)
theorem ajP(b u:ℕ):(ajO b u:ℚ)=720*ajI b u (b-2) (u-6):=by
 rw[ajO,Nat.cast_mul,aaq.ajK (show 33*ajQ u≤ajL b u from le_max_left ..),aeP.ajI]
 push_cast
 ring
theorem regular{J:K→ Coord→E}{P G:MvPolynomial Coord E}
  (hc:ajA b u m p 0)(h:Full fam J P b u I₀)(g:MidSetup fam J)
  (hn:n<I₀.card)(ad3:720*m+ajO b u≤720*n)
  (hf:G∈flat.frame E (b-2) (u-6))(hd:¬ P∣G):
  0+1000000*(p+4)<(ajR P G J I₀).card:=by
 have hs:=h.ajH g
 let T:=(aeZ P J I₀).filter fun z=>eval (J z) G=0
 have ht:(T.card:ℚ)≤ajI b u (b-2) (u-6):=by
  rcases T.eq_empty_or_nonempty with he|he
  · rw[he,card_empty,Nat.cast_zero]
    exact ajJ h.low h.small _ _
  have sub:T⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
  exact(h.restrict sub he).ajG g hf hd (fun z hz=>(mem_filter.mp hz).2)
 have hv:(T.card:ℚ)+(ajR P G J I₀).card=(aeZ P J I₀).card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=aeZ P J I₀)
   (fun z=>eval (J z) G=0)
 have he:((I₀.filter (fun z=>eval (J z) (pderiv 3 P)=0)).card:ℚ) +
   (aeZ P J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 P)=0)
 have hq:720*(↑(0+1000000*(p+4):ℕ):ℚ)+(ajM b u:ℚ)≤720*m:=by exact_mod_cast hc.ajC
 have hw:720*(m:ℚ)+(ajO b u:ℚ)≤720*n:=by exact_mod_cast ad3
 rw[ajN] at hq
 rw[ajP] at hw
 unfold aeP.ajF at hs
 apply(Nat.cast_lt (α:=ℚ)).mp
 linarith only[hs,he,hq,ht,hv,hw,(Nat.cast_lt.mpr hn:(n:ℚ)<I₀.card)]
end ai5
end aaa.aap
end
end
section
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{r k l p:ℕ}{h:Polynomial Φ}
def cfr(φ:Script →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(q:ℕ):=
 ∀{a w l n k:ℕ} {h:Polynomial Φ},a≤4000000→ q*n<6*2*(k+1) →
   h≠0→h∈aab.afq φ l a w (n+1)→agQ E δ h k
theorem ddM.guard[CharP Φ 2130706433](hp:aab.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pd 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hb:H.totalDegree≤b)(hh:b≤39)
  (hm:ddM φ δ b):cfr φ δ (aab.width H):=by
 intro a w l n k h ha hu hne hr f hf he hk i
 have hv:H.totalDegree<2130706433:=by omega
 have ht:12*b*a<2130706433:=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) ha) (by decide)
 have ht₀:H.totalDegree*a<2130706433:=lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega:H.totalDegree≤12*b)) ht
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 refine agV hp hφ hn hd hv (ag7 hφ hne hf hr i) (agX hf) ht₀ ?_ hz
 by_contra hx
 obtain⟨v,hi⟩:=hm hz hx (ag7 hφ hne hf hr i) (agX hf) ht
 have hc:Cut φ 2 aab.scale (aab.width H):=
  ag4 (by decide) (by decide) (by decide) (abk.agR.agS.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.ahg hφ (ag6 hφ hne hf (ag3 hr) i) (ahd hx hi)
 change 2*agW h f*(2*3)≤_ at hw
 rw[show 2*agW h f*(2*3)=6*2*agW h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (6*2) hk).trans hw)
theorem hKH[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:aeO φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:abo Fin.val u H)(hs:7≤u):
  (∃R V,adJ d₀ H R V (2*b-4) (2*u-10))∨cfr φ δ (aab.width H):=
 (hKG hp hφ hn hd hdeg hb hl hh hw hs).imp_right
  (ddM.guard hp hφ hn hd hb hh)
end bnF
end aaa.Plane
end
end
section
/-! A screened motion for quadratic interpolation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
open aaf
namespace bnF
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => ajR P G₂ J₀ I₀
theorem cfx(hp:Full fam J₀ P b u I₀)(hdg:P.degreeOf 3=2):
  G₂∈flat.frame E (b-2) (u-6)∧ ¬ P∣G₂:=by
 have hw:abo Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 constructor
 · rw[flat.azZ,aCj.first,aCj.second]
   exact⟨(((abo.acJ hp.degree.le).pd 3).pd 3).mono
    (by change b-1-1≤b-2;omega),((hw.pd 3).pd 3).mono (by change u-3-3≤u-6;omega)⟩
 have hn:=Plane.bnF.ddQ hdg
 rintro ⟨Q,hQ⟩
 have hv:P*Q≠0:=hQ ▸ hn
 have h₁:=degreeOf_pderiv_le_sub_one 3 (pderiv 3 P)
 have h₂:=degreeOf_pderiv_le_sub_one 3 P
 rw[hQ,degreeOf_mul_eq (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)] at h₁
 omega
end bnF
end aaa.aap
end
end
section
/-! Pad only the speed upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
open aaf
namespace cfq
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => ajR P G₂ J₀ I₀
theorem c7d
  (hp:Full fam J₀ P b u I₀)(g:bGa k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:aeO φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hh:b≤39):
  bGe P g.d J₀ screen (2*max b 8-4) (2*max u 7-10)∨Plane.bnF.cfr φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  afh hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:abo Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.bnF.hKH hφ hf hn hd hdg (b:=max b 8)
   (u:=max u 7) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (bGe.c7a (g.afc (hs.trans hp.inside)) (fun z hz=>hp.afN z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
end cfq
end aaa.aap
end
end
section
/-! The bounded multiplicity argument extends to 42 since
12 * 42 * 4000000 < 2130706433. Specializations of QuickBound18,
Flux18, FluxGuard18 and PaddedBridge18. -/
/-! Improved speed42 of a quadratic chart with a small stationary generator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{v:ℕ}
theorem ddZ[CharP E 2130706433]
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤42):
  active (middle H) 2∧active (acM H) 2:=by
 obtain⟨h₄,h₅,h₆⟩:=acL (abo.acJ hb) Dp
 have hb':active (middle H) 2:=by
  apply acC (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (acP h₅)) Dp)
  rw[middle,map_sub,pderiv_mul,ha.silent (show(1:Coord)<3 by decide)]
  simp
 refine⟨hb',acC (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (acP h₆)) Dp) ?_⟩
 simp only[acM,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(1:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem dd3[CharP E 2130706433](hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:2≤b)(hu:b≤42):
  Frame φ H (pd 3 H) (pd 3 (pd 3 H)) (middle H) (discr H) ∧
  Size (pd 3 (pd 3 H)) (middle H) (discr H) b ∧
  discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H):=by
 have he:discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H):=by unfold discr acM middle;ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ (pd 3 H)^2=φ (discr H):=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:(pd 3 H).degreeOf 3=1:=by
  have:=acX ha₀
  have:=degreeOf_pderiv_le_sub_one 3 H
  omega
 obtain⟨hB,hC⟩:=ddZ ha (hb.trans hu)
 have hAn:=acb hp hH (ha.weaken (by decide:(1:Coord)≤2)) ha₀
 have hΔ:=dd2 (dd1 hB 2) (dd0 (ha.weaken Dp) hC)
 obtain⟨ha₁,hb₁,hc₁⟩:=acL (abo.acJ hb) (show 2*1≤b by omega)
 have hd₁:(pd 3 (pd 3 H)).totalDegree≤b-2:=acP ha₁
 have hd₂:(middle H).totalDegree≤b-1:=acP hb₁
 have hd₃:(discr H).totalDegree≤2*b-2:=acP (ddX (abo.acJ hb) hl)
 exact⟨⟨hp,hφ,hH,hd,hg,hH,ha,hAn,hB,hΔ,he',by unfold middle;ring⟩,
  ⟨by omega,by omega,by omega⟩,he⟩
theorem dd5[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤42)
  (hw:abo Fin.val u H)(hs:6≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433)
  (he:v=1∨v=2∧((discr H).degreeOf 2%2=0∨7≤u)):
  ∃R V,adJ d₀ H R V (2*b-4) (2*u-8-v):=by
 obtain⟨h,s,heq⟩:=dd3 hp hφ hH hd ha₀ ha hb (by omega) hh
 obtain⟨W,Q,U,V,hW,hu,hv,hwq,hsharp⟩:=h.dd4 s hf hz ht hx hr hm ht₀ (C₀:=acM H) rfl
 let A₀:=pd 3 (pd 3 H)
 let B₀:=middle H
 let Δ₀:=discr H
 have hn:discr H≠0:=fun e=>pow_ne_zero 2 hH (h.sq.trans (by rw[e,map_zero]))
 have hn':W*Q≠0:=hW ▸ hn
 have hl':active (W*Q) 2:=hW ▸ h.ddW
 have hdeg:=hf.abu hp hφ hH hz ht hx hH hl' (W:=1)
  (aca.mp abo.one) one_ne_zero (h.sq.trans (congrArg φ hW))
  (abJ hp hd h.linear) (by rwa[mul_one])
 have hdeg':1≤Δ₀.degreeOf 2:=by
  unfold Δ₀
  rw[hW,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
  omega
 have h₀:Δ₀.totalDegree≤2*b-2:=
  acP (ddX (abo.acJ hb) (by change 2*1≤b;omega))
 have h₁:Δ₀.weightedTotalDegree Fin.val≤2*u-6:=
  Finset.sup_le_iff.mpr (ddX hw hs)
 have hvv:v≤2:=by omega
 obtain⟨hWb,hWu⟩:W.totalDegree≤b-2∧W.weightedTotalDegree Fin.val≤u-3-v:=by
  rcases he with he|⟨he,he' | he'⟩
  · exact ddV hW hn hwq hdeg h₀ h₁ hs (Or.inl he)
  · exact ddV hW hn hwq hdeg h₀ h₁ hs (Or.inr ⟨he,he'⟩)
  have hwb:=(ddV hW hn hwq hdeg h₀ h₁ hs (v:=1) (Or.inl rfl)).1
  have hwu:=bnM h.coeff ha₀ (acL hw hs).2.2 hn hW rfl hu hv hsharp hwq hdeg h₁ he'
  exact⟨hwb,by omega⟩
 let L:=2*A₀*(W*1)
 let N:=abE d₀ A₀ B₀ 1 W U V
 have hL:active L 2:=dd0
  (dd0 abD (h.coeff.weaken Dp)) (by rw[mul_one];exact(abB hl' hn').1)
 have he':Δ₀=W*(1*Q):=by rw[one_mul];exact hW
 have hu':U*(1*Q)=A₀*abH d₀ Δ₀-B₀*pd 2 Δ₀:=by rw[one_mul];exact hu.symm
 have hv':Q*V=abH d₀ Δ₀*B₀-pd 2 Δ₀*acM H:=by rw[mul_comm];exact hv.symm
 have hm':φ N=φ L*δ (φ TT):=
  hf.aeC h.coeff h.ddU h.mid h.ddW h.sq h.form h.nz rfl he' hu' hv'
 refine⟨L,N,hL,?_,?_,aee he' heq,aed hp hH hf hm'⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=acL (abo.acJ hb) (show 2*1≤b by omega)
   have ha':abo (fun _=>1) (b-2) (W*1):=by rw[mul_one];exact abo.acJ hWb
   exact ad1 he' hn hu' hv' ha₁ hb₁ hc₁ ha'
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change b-2+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[aeD];exact hdeg'.trans (degreeOf_le_totalDegree Δ₀ 2)) (adL 3)
 obtain⟨ha₁,hb₁,hc₁⟩:=acL hw hs
 have ha':abo Fin.val (u-3-v) (W*1):=by rw[mul_one];exact Finset.sup_le_iff.mp hWu
 exact ad1 he' hn hu' hv' ha₁ hb₁ hc₁ ha' hs (by decide:(2:Coord).val+1=(3:Coord).val)
  (by change u-3-v+(u-6)+1≤_;omega) (Nat.zero_le _)
  (by have:=abR Δ₀;change 2≤_;omega) (adK 3)
end bnF
end aaa.Plane
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem dd6[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤42)
  (hw:abo Fin.val u H)(hs:7≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:aOL φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433):
  ∃R V,adJ d₀ H R V (2*b-4) (2*u-10):=by
 obtain⟨c,_,hc⟩:=aib.ddN hp (aib.ddO hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:abo (aib.scale (c+3)) ((c+3)*2) H:=agS.mp hc
  have cap₀:abo (aib.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[aib.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[aib.ddP] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=dd5 hp hφ hH hd (ddQ hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=2) (.inr ⟨rfl,.inr hs⟩)
 rwa[show 2*u-8-2=2*u-10 by omega] at hv
theorem dd7[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:aeO φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤42)
  (hw:abo Fin.val u H)(hs:7≤u):
  (∃R V,adJ d₀ H R V (2*b-4) (2*u-10))∨ddM φ δ b:=by
 by_cases hq:∃R V,adJ d₀ H R V (2*b-4) (2*u-10)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=ae9 hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (dd6 hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
end bnF
end aaa.Plane
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace bnF
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{r k l p:ℕ}{h:Polynomial Φ}
theorem ddM.ddY[CharP Φ 2130706433](hp:aab.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pd 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hb:H.totalDegree≤b)(hh:b≤42)
  (hm:ddM φ δ b):cfr φ δ (aab.width H):=by
 intro a w l n k h ha hu hne hr f hf he hk i
 have hv:H.totalDegree<2130706433:=by omega
 have ht:12*b*a<2130706433:=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) ha) Dp
 have ht₀:H.totalDegree*a<2130706433:=lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega:H.totalDegree≤12*b)) ht
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 refine agV hp hφ hn hd hv (ag7 hφ hne hf hr i) (agX hf) ht₀ ?_ hz
 by_contra hx
 obtain⟨v,hi⟩:=hm hz hx (ag7 hφ hne hf hr i) (agX hf) ht
 have hc:Cut φ 2 aab.scale (aab.width H):=
  ag4 Dp Dp Dp (abk.agR.agS.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.ahg hφ (ag6 hφ hne hf (ag3 hr) i) (ahd hx hi)
 change 2*agW h f*(2*3)≤_ at hw
 rw[show 2*agW h f*(2*3)=6*2*agW h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (6*2) hk).trans hw)
theorem dcr[CharP E 2130706433][CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:aeO φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤42)
  (hw:abo Fin.val u H)(hs:7≤u):
  (∃R V,adJ d₀ H R V (2*b-4) (2*u-10))∨cfr φ δ (aab.width H):=
 (dd7 hp hφ hn hd hdeg hb hl hh hw hs).imp_right
  (ddM.ddY hp hφ hn hd hb hh)
end bnF
end aaa.Plane
/-! Pad only the speed42 upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open ai8
variable{I₀:Finset K}{row:ai8}{ajE:ℕ}{o:aiH}
open aaf
namespace cfq
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => ajR P G₂ J₀ I₀
theorem cfw
  (hp:Full fam J₀ P b u I₀)(g:bGa k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:aeO φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hh:b≤42):
  bGe P g.d J₀ screen (2*max b 8-4) (2*max u 7-10)∨Plane.bnF.cfr φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  afh hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:abo Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.bnF.dcr hφ hf hn hd hdg (b:=max b 8)
   (u:=max u 7) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (bGe.c7a (g.afc (hs.trans hp.inside)) (fun z hz=>hp.afN z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
end cfq
end aaa.aap
end
end
end
end
end
end
section
section
/-! Adapted from the Banner filtration of Arc024 and Arc025. -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQq
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
abbrev scale:=Plane.fti.aOD
def tail(x:Shape):=Finsupp.weight scale x
theorem aen(x:Shape):tail x=x 2+3*x 3:=Plane.fti.fEQ x
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem ahg(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine agS.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=agZ Fin.val F _ hx
 change tail x≤_
 rw[aen]
 rw[ad8] at hh
 omega
def aha(a w r:ℕ):=(adI.entries a w w).filter (fun x=>tail x<r)
def ahb(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(aha a w r):Set Shape)
theorem afA:x∈aha a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[aha,mem_filter,entry,ad8]
 omega
theorem afC:F∈ahb E a w r↔ ∀x∈F.support,x∈aha a w r:=
 mem_restrictSupport_iff E
theorem ah2(a w:ℕ):Monotone (ahb E a w):=by
 intro r s hrs F hF
 refine afC.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=afA.mp (afC.mp hF x hx)
 exact afA.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem ah0(hn:F≠0):F∈ahb E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[afC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(afA.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(afA.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(afA.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact afA.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ scale F _ hx).trans_lt hr⟩
instance ahZ:Module.Finite E (ahb E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem ah5(E:Type)[Field E](a w r:ℕ):
  finrank E (ahb E a w r)=(aha a w r).card:=by
 rw[ahb,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end aaa.aab.fQq
end
end
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQq
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def ahT(H:MvPolynomial Coord E)(a w r:ℕ):=
 ahb E (a-H.totalDegree) (w-idx H) (r-width H)
def ahc(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (ahb E a w r).map φ.toLinearMap
instance ah6:Module.Finite E (ahc φ a w r):=by
 unfold ahc
 infer_instance
theorem ah3(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈ahb E a w r↔F∈ahT H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[ah0 (mul_ne_zero hh he),ahT,ah0 he,totalDegree_mul_of_isDomain hh he,
  idx,width,aia _ hh he,aia _ hh he]
 unfold idx width at *
 omega
theorem ah1(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):ahb E a w r⊓LinearMap.ker φ.toLinearMap =
   (ahT H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈ahb E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(ah3 hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(ah3 hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem ah4(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (ahc φ a w r)+(aha (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (aha a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (ahb E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,ah1 hp hh hb hu,ahM _ hx,
  ahT,ah5,ah5] at hg
 exact hg
end aaa.aab.fQq
end
end
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQq
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(adI.entries a w w).filter (fun x=>tail x+q=t)
theorem ahY(a w q t:ℕ):
  (aha a w (t+1-q)).card=(aha a w (t-q)).card+(row a w q t).card:=by
 have he:aha a w (t+1-q)=aha a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈adI.entries a w w<;>simp[row,aha,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem ah8(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (ahc φ a w):=
 fun _ _ hrs=>Submodule.map_mono (ah2 a w hrs)
theorem ah9(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  ahc φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((ah0 he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem ah7(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (ahc φ a w (t+1))=finrank E (ahc φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (ah8 φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=ah4 hp hh hb hu t
 have h₂:=ah4 hp hh hb hu (t+1)
 have he:=ahY a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 unfold increment
 omega
def afq(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 ahN l (ahc φ a w t)
theorem ahW(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (afq φ l a w):=fun _ _ ht=>afg le_rfl (ah8 φ a w ht)
theorem ahX(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):afq φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afq,ah9] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance ahU:Module.Finite E (afq φ l a w t):=ahP
theorem ahV(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (afq φ l a w (t+1))=finrank E (afq φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[afq,afq,ahO,ahO,(ah7 hp hh hb hu t).1,mul_add]
end aaa.aab.fQq
end
end
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQq
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem ahQ(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈ahS k l a w):
  project k φ P∈afq φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=ahL.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply afC.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact afA.mpr ⟨ha,hw,by rw[aen];rw[ad8] at hw;omega⟩
end aaa.aab.fQq
end
end
end
section
/-! Relate the new roof to the full space and the cubic guard. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQq
open Finset Module aaf Gauge abm abk.Geometry abk.agR MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {k l a w n m p:ℕ}{h:Polynomial Φ}
theorem ahh(hn:pderiv 3 H≠0):3≤width H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.acX hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 3).mp hi
 have ht:tail ν≤width H:=agZ scale H _ hν
 rw[aen] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem vdu(hn:pderiv 3 H≠0)
  (ht:∀ν∈H.support,ν 2+3*ν 3≤3):width H=3:=by
 refine le_antisymm (Finset.sup_le fun ν hν=> ?_) (ahh hn)
 change tail ν≤3
 rw[aen]
 exact ht ν hν
theorem ag8(hr:h∈afq φ l a w n):h∈aab.afq φ l a w (w+1):=by
 obtain⟨hh,hp⟩:=ag5.mp hr
 refine ag5.mpr ⟨hh,fun i=> ?_⟩
 obtain⟨P,hP,he⟩:=hp i
 refine⟨P,aab.afC.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=afA.mp (afC.mp hP x hx)
 exact aab.afA.mpr ⟨ha,hw,by rw[aab.aen];rw[adI.ad8] at hw;omega⟩
theorem vdt(hr:h∈afq φ l a w (n+1)):
  agT E h≤ag9 φ Fin.val scale w n:=by
 refine agU.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(ag5.mp hr).2 i
 exact⟨P,fun x hx=>(afA.mp (afC.mp hP x hx)).2.1,
  fun x hx=>Nat.le_of_lt_succ (afA.mp (afC.mp hP x hx)).2.2,he⟩
theorem ae8[CharP Φ p](hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (hw:abo Fin.val 7 H)(ht:width H=3)(hq:4<aab.width H)
  (hh:h≠0)(hr:h∈afq φ l a w (n+1))
  (hk:n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1))):
  agQ E δ h k:=by
 refine Plane.fti.ae8 hp hφ hn hd hv ha hw
  (agS.mp ht.le) hq hh ?_ (vdt hr) hk
 refine agU.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(ag5.mp hr).2 i
 have hA:abo (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(afA.mp (afC.mp hP x hx)).1
 exact⟨P,hA,hA,he⟩
end aaa.aab.fQq
end
end
section
/-! Kernel-computable prefixes for the weight (1,3). -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.fQq
open Finset adI
open scoped Classical
def «prefix» (a w h : ℕ) := aib.aid 3 a w h
theorem aic{a w:ℕ}(ha:w≤a)(h:ℕ):
  (aha a w h).card = «prefix» a w h := by
 rw [«prefix»,←aib.aie (Or.inr rfl) ha]
 congr 1
 ext x
 simp only[aha,mem_filter,aen,aib.aha,aib.grade]
end aaa.aab.fQq
end
section
/-! Tiers with inclusive thresholds in the (1,3) weight. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.fQq
open Finset Biv adI aap.aiH
open scoped Classical
variable{a b u w i j t z n k q:ℕ}{o:aap.aiH}
theorem aiO(ha:w≤a):(aha a w (w+1)).card=aiJ a w:=by
 rw[←aGo ha,aHc]
 refine congrArg Finset.card (filter_true_of_mem ?_)
 intro x hx
 rw[aen]
 rw[entry,ad8] at hx
 omega
theorem row_sum(a w q j:ℕ):
  (∑t∈range j,(row a w q t).card)=(aha a w (j-q)).card:=by
 induction j with
 | zero=>simp[aha]
 | succ j ih=>rw[sum_range_succ,ih,ahY]
theorem j9f(hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)(j:ℕ):
  (∑t∈range j,increment a w b u q t) =
   (aha a w j).card-(aha (a-b) (w-u) (j-q)).card:=by
 have he:=sum_congr (s₁:=range j) rfl (fun t _=>
  show increment a w b u q t+(row (a-b) (w-u) q t).card=(row a w 0 t).card from
   Nat.sub_add_cancel (hf t))
 rw[sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
 omega
theorem j9w(a w:ℕ)(h:i≤ j):
  (aha a w i).card≤(aha a w j).card:=
 card_le_card (fun _ hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
  (mem_filter.mp hx).2 h⟩)
theorem j9d(hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:q≤u)(hu:u≤w):
  (∑t∈range (w+1),increment a w b u q t)≤aiJ a w-aiJ (a-b) (w-u):=by
 rw[j9f hf,aiO ha,←aiO hr]
 exact Nat.sub_le_sub_left (j9w _ _ (by omega)) _
def aL8(w r:ℕ):=min w r
def aqL(w r:ℕ):=min r ((4*w+r)/8)
def j9c(w z t:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::ps=>if t≤aL8 w p.1 then p.2 else j9c w z t ps
def aQg(o:aap.aiH)(w t:ℕ):=j9c w o.z t o.levels
def fui(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=aL8 w p.1
  («prefix» a w (s+1) - «prefix» (a-b) (w-u) (s+1-q))*(first z ps-p.2) +
   fui a w b u z q ps
theorem j9g{ps:List (ℕ×ℕ)}(hv:valid z ps):
  first z ps≤j9c w z t ps:=by
 induction ps with
 | nil=>exact le_rfl
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw[j9c,first]
  split
  · exact le_rfl
  exact hv.1.trans (ih hv.2)
theorem bg3{ps:List (ℕ×ℕ)}
  (hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hu:q≤u)(huw:u≤w)
  (hv:valid z ps):
  (∑t∈range (w+1),increment a w b u q t*j9c w z t ps) +
   fui a w b u z q ps≤(aiJ a w-aiJ (a-b) (w-u))*z:=by
 induction ps with
 | nil=>
  simp only[fui,j9c,add_zero,←sum_mul]
  exact Nat.mul_le_mul_right _ (j9d hf ha hr hu huw)
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  let s:=aL8 w p.1
  have hs:s≤w:=min_le_left ..
  let g:=first z ps-p.2
  let f:=increment a w b u q
  have h₁:=sum_le_sum (s:=range (w+1)) (fun t _=>
   show f t*j9c w z t (p::ps)+f t*(if t≤s then g else 0) ≤
    f t*j9c w z t ps by
    rw[←mul_add,j9c]
    have ht:=j9g (w:=w) (t:=t) hv.2
    change f t*((if t≤s then p.2 else _)+_)≤_
    apply Nat.mul_le_mul_left
    unfold g
    split<;>omega)
  rw[sum_add_distrib,aap.j9i f (by omega:s≤w)] at h₁
  have h₂:=ih hv.2
  unfold f g at h₁
  rw[j9f hf,aic ha,aic hr] at h₁
  unfold s at h₁
  rw[fui]
  omega
def test(o:aap.aiH)(N:ℕ→ℕ→Bool)(a w b u:ℕ):Bool:=
 decide (w≤a∧3≤u∧u≤w∧w-u≤a-b) &&
 (valid o.z o.levels &&
  decide ((aiJ a w-aiJ (a-b) (w-u))*o.z≤o.cap+fui a w b u o.z 3 o.levels)) &&
 N (aqL w w) o.z &&
 o.levels.all (fun p=>N (aqL w (aL8 w p.1)) p.2)
theorem bound{N:ℕ→ℕ→Bool}(h:test o N a w b u=true)
  (hf:∀t,(row (a-b) (w-u) 3 t).card≤(row a w 0 t).card):
  (∑t∈range (w+1),increment a w b u 3 t*aQg o w t)≤o.cap:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨ha,h3,hu,hr⟩,hv,hc⟩,_⟩,_⟩:=h
 exact Nat.le_of_add_le_add_right ((bg3 hf ha hr h3 hu hv).trans hc)
theorem veR(hn:n≤t)(ht:t≤w):
  n≤aqL w t∨(n<2*(aqL w t+1)∧4*w+n<8*(aqL w t+1)):=by
 unfold aqL
 omega
theorem node{N:ℕ→ℕ→Bool}(h:test o N a w b u=true)(hn:n≤w):
  ∃k,(n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1)))∧N k (aQg o w n)=true:=by
 simp only[test,Bool.and_eq_true] at h
 obtain⟨⟨_,hz⟩,hs⟩:=h
 unfold aQg
 generalize o.levels=xs at hs ⊢
 induction xs with
 | nil=>exact⟨aqL w w,veR hn le_rfl,hz⟩
 | cons p ps ih=>
  simp only[List.all_cons,Bool.and_eq_true] at hs
  rw[j9c]
  split
  · rename_i ht
    exact⟨_,veR ht (min_le_left ..),hs.1⟩
  exact ih hs.2
end aaa.aab.fQq
end
section
/-! Strengthening the (1,3) slice by adjoining a narrow strip on each higher row. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQp
open Finset Module adI Biv aae MvPolynomial abk.Geometry abk.agR
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F H:MvPolynomial Coord E}
 {x:Shape}{a b u w i j t z n k q r l p:ℕ}
def aha(a w k n:ℕ):=
 (fQq.aha a w (n+1)).filter (fun x=>fQq.tail x≤k∨x 2<3∧x 1≤k)
def box(E:Type)[Field E](a w k n:ℕ):=
 restrictSupport E (↑(aha a w k n):Set Shape)
def view(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):=
 (box E a w k n).map φ.toLinearMap
theorem afA:x∈aha a w k n↔x.degree≤a∧ord x≤w∧fQq.tail x≤n ∧
  (fQq.tail x≤k∨x 2<3∧x 1≤k):=by
 rw[aha,mem_filter,fQq.afA]
 omega
theorem ba9:F∈box E a w k n↔ ∀x∈F.support,x∈aha a w k n:=
 mem_restrictSupport_iff E
instance kY5:Module.Finite E (box E a w k n):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance sDd:Module.Finite E (view φ a w k n):=by unfold view;infer_instance
theorem hNf(E:Type)[Field E](a w k n:ℕ):
  finrank E (box E a w k n)=(aha a w k n).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem fto(E:Type)[Field E](a w k n:ℕ):
  box E a w k n≤fQq.ahb E a w (n+1):=by
 intro P hP
 exact fQq.afC.mpr (fun x hx=>(mem_filter.mp (ba9.mp hP x hx)).1)
theorem sCI(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):
  view φ a w k n≤fQq.ahc φ a w (n+1):=
 Submodule.map_mono (fto ..)
theorem ahf(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):
  view φ a w k n≤aab.ahc φ a w (w+1):=by
 apply Submodule.map_mono
 intro P hP
 refine aab.afC.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=afA.mp (ba9.mp hP x hx)
 exact aab.afA.mpr ⟨ha,hw,by rw[aab.aen];rw[ad8] at hw;omega⟩
theorem sDh(E:Type)[Field E](a w k n:ℕ)(h:k≤n):
  fQq.ahb E a w (k+1)≤box E a w k n:=by
 intro P hP
 refine ba9.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,ht⟩:=fQq.afA.mp (fQq.afC.mp hP x hx)
 exact afA.mpr ⟨ha,hw,by omega,Or.inl (by omega)⟩
def slope(k:ℕ)(i:Coord):ℕ:=if i=2 then k+2 else if i=3 then 3*(k+1) else 0
theorem aei(k:ℕ)(x:Shape):
  Finsupp.weight (slope k) x=(k+1)*fQq.tail x+x 2:=by
 rw[Finsupp.weight_eq_sum,fQq.aen]
 simp[Fin.sum_univ_succ,smul_eq_mul,slope]
 ring
theorem sDf(ht:fQq.width H=3)(hq:4<aab.width H)(k:ℕ):
  (k+1)*3+3≤weightedTotalDegree (slope k) H:=by
 have hh:H≠0:=fun he=>by simp[he,aab.width,weightedTotalDegree] at hq
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh)
  (fun x=>Finsupp.weight aab.scale x)
 have hz:4<aab.tail x:=by rw[aab.width,weightedTotalDegree,he] at hq;exact hq
 have hu:fQq.tail x≤3:=(agZ fQq.scale H _ hx).trans ht.le
 rw[aab.aen] at hz
 rw[fQq.aen] at hu
 refine le_trans ?_ (agZ (slope k) H _ hx)
 rw[aei,fQq.aen,show x 2=3 by omega,show x 3=0 by omega]
theorem sDe(hF:F≠0)(k:ℕ):
  (k+1)*fQq.width F≤weightedTotalDegree (slope k) F:=by
 obtain⟨x,hx,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
  (fun x=>Finsupp.weight fQq.scale x)
 refine le_trans ?_ (agZ (slope k) F _ hx)
 rw[aei,fQq.width,weightedTotalDegree,he]
 exact Nat.le_add_right ..
theorem sDg(hf:F∈box E a w k n)(hr:k<fQq.width F):
  weightedTotalDegree (slope k) F≤(k+1)*fQq.width F+2:=by
 refine Finset.sup_le fun x hx=> ?_
 rw[aei]
 have ht:fQq.tail x≤fQq.width F:=agZ fQq.scale F _ hx
 rcases (afA.mp (ba9.mp hf x hx)).2.2.2 with h|h
 · have hh:=Nat.mul_le_mul_left (k+1) (show fQq.tail x+1≤fQq.width F by omega)
   rw[Nat.mul_add,Nat.mul_one] at hh
   rw[fQq.aen] at h hh ⊢
   omega
 exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (by omega)
theorem product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ht:fQq.width H=3)(hq:4<aab.width H):
  H*F∈box E a w k (2*k)↔F∈fQq.ahT H a w (k+1):=by
 rw[←fQq.ah3 hh hb hu]
 refine⟨fun hf=> ?_,fun hf=>sDh E a w k (2*k) (by omega) hf⟩
 by_cases hF:F=0
 · rw[hF,mul_zero];exact zero_mem _
 have hc:=fto _ _ _ _ _ hf
 rw[fQq.ah0 (mul_ne_zero hh hF)] at hc ⊢
 refine⟨hc.1,hc.2.1,?_⟩
 by_contra! hn
 have h:=sDg hf (by omega)
 rw[aia _ hh hF,fQq.width,aia _ hh hF] at h
 have he:weightedTotalDegree fQq.scale H=3:=ht
 rw[he,Nat.mul_add] at h
 have h₀:=sDf ht hq k
 have h₁:=sDe hF k
 unfold fQq.width at h₁
 omega
theorem hNj(hp:aab.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:fQq.width H=3)(hq:4<aab.width H)(k:ℕ):
  finrank E (view φ a w k (2*k))+
   (fQq.aha (a-H.totalDegree) (w-idx H) (k+1-3)).card =
   (aha a w k (2*k)).card:=by
 have hk:box E a w k (2*k)⊓LinearMap.ker φ.toLinearMap =
   (fQq.ahT H a w (k+1)).map (LinearMap.mulLeft E H):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change F∈box E a w k (2*k)∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact⟨G,(product hh hb hu ht hq).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact⟨(product hh hb hu ht hq).mpr hG,dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E a w k (2*k))).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,ahM _ hx,
  fQq.ahT,fQq.ah5,hNf,ht] at hg
 exact hg
end aaa.aab.fQp
end
end
section
/-! Leading coefficients at x=∞ of rational functions with a prescribed degree ceiling. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fth
open Finset Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]
 {u v w a b c d:K}{x y z:L}{i j m n:ℕ}
/-- The coefficient at degree n, allowing an arbitrary rational denominator in x. -/
def Top(x:L)(n:ℕ)(z:L)(u:K):Prop:=
 ∃P Q:K[X],Q≠0∧aeval x P=z*aeval x Q ∧
  P.natDegree≤n+Q.natDegree∧P.coeff (n+Q.natDegree)=u*Q.leadingCoeff
theorem Top.poly{P:K[X]}(x:L)(hp:P.natDegree≤n):
  Top x n (aeval x P) (P.coeff n):=
 ⟨P,1,one_ne_zero,by simp,by simpa using hp,by simp⟩
theorem Top.const(x:L)(u:K):Top x 0 (algebraMap K L u) u:=
 ⟨C u,1,one_ne_zero,by simp,by simp,by simp⟩
theorem Top.zero(x:L)(n:ℕ):Top x n 0 (0:K):=
 ⟨0,1,one_ne_zero,by simp,by simp,by simp⟩
theorem Top.one(x:L):Top x 0 1 (1:K):=by
 simpa using (Top.const x (1:K))
theorem Top.unique(hx:Transcendental K x)(h:Top x n z u)(h':Top x n z v):u=v:=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 have hmul:P*S=R*Q:=by
  apply transcendental_iff_injective.mp hx
  rw[map_mul,map_mul,he,hf,mul_right_comm]
 have heq:=congrArg (fun A:K[X]=>A.coeff (n+Q.natDegree+S.natDegree)) hmul
 rw[coeff_mul_add_eq_of_natDegree_le hp le_rfl,add_right_comm n,
  coeff_mul_add_eq_of_natDegree_le hr le_rfl,hc,hd,coeff_natDegree,coeff_natDegree,
  mul_right_comm v] at heq
 exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hs) heq)
theorem Top.add(h:Top x n y u)(h':Top x n z v):Top x n (y+z) (u+v):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 refine⟨P*S+R*Q,Q*S,mul_ne_zero hq hs,?_,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,he,hf]
   ring
 · rw[natDegree_mul hq hs]
   exact(natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 · rw[natDegree_mul hq hs,←add_assoc,coeff_add,coeff_mul_add_eq_of_natDegree_le hp le_rfl,
    add_right_comm n Q.natDegree S.natDegree,coeff_mul_add_eq_of_natDegree_le hr le_rfl,hc,hd,
    coeff_natDegree,coeff_natDegree,leadingCoeff_mul]
   ring
theorem Top.neg(h:Top x n z u):Top x n (-z) (-u):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 exact⟨-P,Q,hq,by rw[map_neg,he,neg_mul],by rwa[natDegree_neg],
  by rw[coeff_neg,hc,neg_mul]⟩
theorem Top.sub(h:Top x n y u)(h':Top x n z v):Top x n (y-z) (u-v):=by
 rw[sub_eq_add_neg,sub_eq_add_neg]
 exact h.add h'.neg
theorem Top.mul(h:Top x n y u)(h':Top x m z v):Top x (n+m) (y*z) (u*v):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 refine⟨P*R,Q*S,mul_ne_zero hq hs,?_,?_,?_⟩
 · rw[map_mul,map_mul,he,hf,mul_mul_mul_comm]
 · rw[natDegree_mul hq hs]
   exact natDegree_mul_le.trans (by omega)
 · rw[natDegree_mul hq hs,add_add_add_comm,coeff_mul_add_eq_of_natDegree_le hp hr,hc,hd,
    leadingCoeff_mul]
   ring
theorem Top.pow(h:Top x n z u)(i:ℕ):Top x (i*n) (z^i) (u^i):=by
 induction i with
 | zero=>rw[zero_mul,pow_zero,pow_zero];exact Top.one _
 | succ i ih=>rw[Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem Top.raise(h:Top x n z u)(hn:n<m):Top x m z (0:K):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 exact⟨P,Q,hq,he,by omega,by rw[zero_mul];exact coeff_eq_zero_of_natDegree_lt (by omega)⟩
theorem Top.abU(ha:a≠0)(hc:c≠0)
  (he:z*(algebraMap K L c*x+algebraMap K L d) =
    algebraMap K L a*x+algebraMap K L b):
  Top x 0 z (a/c):=by
 have hq:C c*Polynomial.X+C d≠0:=fun h=>by
  have h':=natDegree_linear (b:=d) hc
  rw[h,natDegree_zero] at h'
  omega
 refine⟨C a*Polynomial.X+C b,C c*Polynomial.X+C d,hq,?_,?_,?_⟩
 · simp only[map_add,map_mul,aeval_C,aeval_X,he]
 · rw[natDegree_linear ha,natDegree_linear hc]
 · rw[natDegree_linear hc,zero_add,←(natDegree_linear (b:=b) ha),
    coeff_natDegree,leadingCoeff_linear ha,leadingCoeff_linear hc,div_mul_cancel₀ _ hc]
theorem Top.sum{ι:Type}{s:Finset ι}{f:ι→ L}{g:ι→K}
  (h:∀i∈s,Top x n (f i) (g i)):
  Top x n (∑i∈s,f i) (∑i∈s,g i):=by
 induction s using Finset.induction_on with
 | empty=>simp only[sum_empty];exact Top.zero ..
 | @insert a s ha ih=>
  rw[sum_insert ha,sum_insert ha]
  exact(h a (mem_insert_self ..)).add (ih (fun i hi=>h _ (mem_insert_of_mem hi)))
end aaa.Plane.fth
end
end
section
/-! Monic division passes to the leading form at a rational pole. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fth
open Finset Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]
 {x z:L}{u:K}{d n m:ℕ}{f g h:L[X]}{F G H:K[X]}
def Lift(x:L)(n:ℕ)(h:L[X])(H:K[X]):= ∀i,Top x n (h.coeff i) (H.coeff i)
theorem Lift.exists_of(hh:∀i, ∃u:K,Top x n (h.coeff i) u):
  ∃H:K[X],Lift x n h H:=by
 choose a ha using hh
 refine⟨∑i∈h.support,monomial i (a i),fun j=> ?_⟩
 rw[finsetSum_coeff]
 by_cases hj:j∈h.support
 · simpa only[coeff_monomial_apply,sum_ite_eq',if_pos hj] using ha j
 · rw[notMem_support_iff.mp hj]
   simpa only[coeff_monomial_apply,sum_ite_eq',if_neg hj] using (Top.zero (K:=K) x n)
theorem Lift.monomial(hu:Top x n z u)(i:ℕ):
  Lift x n (Polynomial.monomial i z) (Polynomial.monomial i u):=by
 intro j
 rw[coeff_monomial_apply,coeff_monomial_apply]
 split
 · exact hu
 exact Top.zero ..
theorem Lift.one(x:L):Lift x 0 1 (1:K[X]):=by
 simpa using Lift.monomial (Top.one (K:=K) x) 0
theorem Lift.sub(hf:Lift x n f F)(hg:Lift x n g G):Lift x n (f-g) (F-G):=by
 intro i
 rw[coeff_sub,coeff_sub]
 exact(hf i).sub (hg i)
theorem Lift.mul(hf:Lift x n f F)(hg:Lift x m g G):Lift x (n+m) (f*g) (F*G):=by
 intro i
 rw[coeff_mul,coeff_mul]
 exact Top.sum fun _ _=>(hf _).mul (hg _)
theorem Lift.pow(hf:Lift x 0 f F)(m:ℕ):Lift x 0 (f^m) (F^m):=by
 induction m with
 | zero=>rw[pow_zero,pow_zero];exact Lift.one _
 | succ m ih=>rw[pow_succ,pow_succ];exact ih.mul hf
theorem Lift.dvd_mul(hx:Transcendental K x)(hf:Lift x 0 f F)(hm:f.Monic)
  (h:Lift x n (f*g) H):F∣H:=by
 induction hdg:g.support.card using Nat.strong_induction_on generalizing g H with
 | ind d ih=>
  by_cases hg:g=0
  · have hz:H=0:=by
     ext j
     rw[coeff_zero]
     have ht:=h j
     rw[hg,mul_zero,coeff_zero] at ht
     exact ht.unique hx (Top.zero ..)
    rw[hz]
    exact dvd_zero _
  let a:=H.coeff (f*g).natDegree
  have htop:Top x n g.leadingCoeff a:=by
   have ht:=h (f*g).natDegree
   rw[coeff_natDegree,leadingCoeff_mul,hm.leadingCoeff,one_mul] at ht
   exact ht
  let B:=Polynomial.monomial g.natDegree a
  have hr:=hf.mul (Lift.monomial htop g.natDegree)
  rw[zero_add] at hr
  have hs:=h.sub hr
  rw[←mul_sub,show g-Polynomial.monomial g.natDegree g.leadingCoeff=g.eraseLead
    from sub_eq_iff_eq_add.mpr (eraseLead_add_monomial_natDegree_leadingCoeff g).symm] at hs
  have hd:g.eraseLead.support.card<d:=by
   have:=card_support_eraseLead_add_one hg
   omega
  have hsub:F∣H-F*B:=ih _ hd hs rfl
  exact(dvd_sub_left (dvd_mul_right F B)).mp hsub
theorem Lift.dvd(hx:Transcendental K x)(hf:Lift x 0 f F)(hm:f.Monic)
  (hh:Lift x n h H)(hd:f∣h):F∣H:=by
 obtain⟨g,rfl⟩:=hd
 exact hf.dvd_mul hx hm hh
end aaa.Plane.fth
end
end
section
/-! A rational function in v cannot be a coefficient of a repeated monic
factor to multiplicity larger than the common v-degree ceiling. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fth
open Finset Polynomial fti
open scoped Classical Pointwise
variable{F K:Type} [Field F][Field K][Algebra F K]
 {x y z u v:K}{a b c d i j m n k:ℕ}{f g h:K[X]}{S T:Submodule F K}
def Covers(v:K)(k:ℕ)(u:K)(S:Submodule F K):=
 ∀z∈S,fti.Small F v k (u*z)
theorem Covers.span{s:Set K}(hs:∀z∈s,fti.Small F v k (u*z)):
  Covers v k u (Submodule.span F s):=by
 intro z hz
 induction hz using Submodule.span_induction with
 | mem z h=>exact hs z h
 | zero=>rw[mul_zero];exact fti.Small.zero
 | add z t _ _ h g=>rw[mul_add];exact h.add g
 | smul a z _ h=>
  rw[Algebra.smul_def,mul_left_comm]
  simpa using (fti.Small.const a).mul h
theorem Covers.agT(hv:∀i,fti.Small F v k (u*h.coeff i)):
  Covers v k u (abm.agT F h):=by
 apply Covers.span
 rintro _ ⟨i,rfl⟩
 exact hv i
theorem Covers.mul(hs:Covers v a x S)(ht:Covers v b y T):
  Covers v (a+b) (x*y) (S*T):=by
 intro z hz
 refine Submodule.mul_induction_on hz (fun p hp q hq=> ?_) (fun p q hp hq=> ?_)
 · rw[mul_mul_mul_comm]
   exact(hs _ hp).mul (ht _ hq)
 rw[mul_add]
 exact hp.add hq
theorem Covers.pow(hs:Covers v a x S)(n:ℕ):
  Covers v (n*a) (x^n) (S^n):=by
 induction n with
 | zero=>
  rw[zero_mul,pow_zero,pow_zero,Submodule.one_eq_span]
  apply Covers.span
  rintro _ rfl
  simpa using (fti.Small.const (v:=v) (1:F))
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,pow_succ]
  exact ih.mul hs
theorem common(F:Type)[Field F][Algebra F K]
  (hv:∀r:K,r∈IntermediateField.adjoin F {v}){s:Set K}(hs:s.Finite):
  ∃u k,u≠0∧fti.Small F v k u∧ ∀z∈s,fti.Small F v k (u*z):=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>exact⟨1,0,one_ne_zero,by simpa using (fti.Small.const (v:=v) (1:F)),by simp⟩
 | @insert z s hz hs ih=>
  obtain⟨u,k,hu,hc,h⟩:=ih
  obtain⟨y,t,hy,hg,hw⟩:∃y t,y≠0∧fti.Small F v t y∧fti.Small F v t (y*z):=by
   obtain⟨P,Q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F z).mp (hv z)
   by_cases hn:aeval v Q=0
   · have hz':z=0:=by simpa[hn] using he
     exact⟨1,0,one_ne_zero,by simpa using (fti.Small.const (v:=v) (1:F)),
      by rw[hz',mul_zero];exact fti.Small.zero⟩
   refine⟨aeval v Q,max P.natDegree Q.natDegree,hn,
    ⟨Q,le_max_right ..,rfl⟩,P,le_max_left ..,?_⟩
   rw[he,mul_div_cancel₀ _ hn]
  refine⟨u*y,k+t,mul_ne_zero hu hy,hc.mul hg,?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|hr
  · rw[mul_assoc];exact hc.mul hw
  rw[mul_right_comm]
  exact(h _ hr).mul hg
theorem ftj(F:Type)[Field F][Algebra F K]
  (hv:∀r:K,r∈IntermediateField.adjoin F {v})(f:K[X]):
  ∃u k,u≠0∧Covers v k u (abm.agT F f):=by
 obtain⟨u,k,hu,_,hs⟩:=common F hv f.finite_range_coeff
 exact⟨u,k,hu,Covers.span hs⟩
theorem azI(hv:∀r:K,r∈IntermediateField.adjoin F {v})
  (hx:x≠0)(hh:h≠0)(hc:∀i,fti.Small F v k (x*h.coeff i))
  (hf:(1:K)∈abm.agT F f)(ht:Transcendental F (f.coeff i))
  (hd:f^m∣h):m≤k:=by
 obtain⟨g,rfl⟩:=hd
 have hg:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr
  (right_ne_zero_of_mul hh)
 let S:=(abm.agT F f)^m*abm.agT F g
 let T:=abm.agT F (f^m*g)
 have hr:abm.aMz S T:=
  ((abm.aMG F f m).mul (abm.aMz.refl (abm.agT F g))).trans (abm.product F _ _)
 obtain⟨d,hc₀,hclear⟩:=hr.clear (abm.aMB F _ (f^m*g).natDegree)
  (leadingCoeff_ne_zero.mpr hh)
 obtain⟨α,a,hα,hf'⟩:=ftj F hv f
 obtain⟨β,b,hβ,hg'⟩:=ftj F hv g
 have hcover:Covers v (d*(m*a+b)) ((α^m*β)^d) (S^d):=
  ((hf'.pow m).mul hg').pow d
 apply aO1 (c:=d*(m*a+b))
 intro n
 have hn:=((Covers.agT hc).pow n).mul hcover
 let u:=x^n*(α^m*β)^d*((f^m*g).leadingCoeff^d*g.leadingCoeff^n)
 have hu:u≠0:=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx)
   (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hα) hβ))) (mul_ne_zero hc₀ (pow_ne_zero n hg))
 refine fti.Small.ate ht hu (v:=v) ?_
 intro j hj
 have hs:g.leadingCoeff^n*f.coeff i^j∈S^n:=by
  unfold S
  rw[mul_pow,←pow_mul,mul_comm m n,mul_comm]
  exact Submodule.mul_mem_mul
   (Submodule.pow_mem_pow _ (abm.aMB F g g.natDegree) _)
   (abm.aM5 hf hj (Submodule.pow_mem_pow _ (abm.aMB F f i) _))
 have hz:=hn _ (hclear n _ hs)
 simpa only[u,leadingCoeff,mul_assoc] using hz
end aaa.Plane.fth
end
end
section
/-! Above the unmodified rows a single pair of last-axis exponents occurs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQp
open Finset Module adI Biv aae abk.Geometry abk.agR Plane Plane.fth Plane.fti
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w k n i j:ℕ}{z y:Φ}{h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
local notation "v" => uv φ 1
local notation "Y" => axis φ 2
local notation "Z" => axis φ 3
def factor(φ:MvPolynomial Coord E →ₐ[E] Φ)(n:ℕ):=
 axis φ 2^(n%3)*axis φ 3^(n/3)
theorem nzY{L:K}(ht:Top Y 3 Z L)(hz:z∈view φ a w k n):
  Top Y (n+1) z (0:K):=by
 have hx:Top Y 1 Y (1:K):=by
  simpa using Top.poly Y (P:=(Polynomial.X:Polynomial K)) (n:=1) (by simp)
 obtain⟨P,hP,rfl⟩:=hz
 change Top Y (n+1) (φ P) (0:K)
 have hh (ν) (hν:ν∈P.support):
   Top Y (n+1) (φ (MvPolynomial.monomial ν (P.coeff ν))) (0:K):=by
  rw[fEN]
  have hd:=(afA.mp (ba9.mp hP ν hν)).2.2.1
  rw[fQq.aen] at hd
  exact(((Top.const Y _).mul (hx.pow _)).mul (ht.pow _)).raise (by omega)
 have h:=Top.sum (s:=P.support) (f:=fun ν=>φ (MvPolynomial.monomial ν (P.coeff ν)))
  (g:=fun _=>(0:K)) hh
 rw[←map_sum,←MvPolynomial.as_sum,sum_const_zero] at h
 exact h
theorem split(hk:k<n+1)(hz:z∈view φ a w k (n+1)):
  ∃y∈view φ a w k n, ∃u,fti.Small F v k u∧z=y+κ u*factor φ (n+1):=by
 obtain⟨P,hP,rfl⟩:=hz
 have hs (s:Finset Shape) (hs:s⊆P.support):
   ∃y∈view φ a w k n, ∃u,fti.Small F v k u ∧
    φ (∑ν∈s,MvPolynomial.monomial ν (P.coeff ν))=y+κ u*factor φ (n+1):=by
  induction s using Finset.induction_on with
  | empty=>exact⟨0,zero_mem _,0,fti.Small.zero,by simp⟩
  | @insert ν s hn ih=>
   obtain⟨y,hy,u,hu,he⟩:=ih (fun _ h=>hs (mem_insert_of_mem h))
   have hν:=hs (mem_insert_self ν s)
   obtain⟨ha,hw,ht,hv⟩:=afA.mp (ba9.mp hP _ hν)
   rw[sum_insert hn,map_add,he]
   by_cases h0:fQq.tail ν≤n
   · have hmono:(MvPolynomial.monomial ν (P.coeff ν))∈box E a w k n:=by
      apply ba9.mpr
      intro x hx
      have heq:=MvPolynomial.support_monomial_subset (a:=P.coeff ν) (s:=ν) hx
      rw[mem_singleton] at heq
      rw[heq]
      exact afA.mpr ⟨ha,hw,h0,hv⟩
     exact⟨_,add_mem (show φ (MvPolynomial.monomial ν (P.coeff ν))∈view φ a w k n from
       ⟨_,hmono,rfl⟩) hy,u,hu,(add_assoc _ _ _).symm⟩
   have hi:ν 2<3∧ν 1≤k:=hv.resolve_left (by omega)
   rw[fQq.aen] at h0 ht
   have h₂:ν 2=(n+1)%3:=by omega
   have h₃:ν 3=(n+1)/3:=by omega
   refine⟨y,hy,entry φ (P.coeff ν) ν+u,
    ((fEM _ _).mono hi.2).add hu,?_⟩
   rw[fEN,map_add,h₂,h₃,factor]
   ring
 simpa only[←MvPolynomial.as_sum,AlgHom.toLinearMap_apply] using hs P.support (fun _ h=>h)
theorem advance{L:K}(ht:Top Y 3 Z L)(hL:L≠0)(hk:k<n+1)
  (hz:z∈view φ a w k (n+1)):
  ∃u:K,Top Y (n+1) z u∧fti.Small F v k ((L^((n+1)/3))⁻¹*u) ∧
   (u=0→z∈view φ a w k n):=by
 obtain⟨y,hy,u,hu,rfl⟩:=split hk hz
 have hx:Top Y 1 Y (1:K):=by
  simpa using Top.poly Y (P:=(Polynomial.X:Polynomial K)) (n:=1) (by simp)
 have he:=(Top.const Y u).mul ((hx.pow ((n+1)%3)).mul (ht.pow ((n+1)/3)))
 rw[show 0+((n+1)%3*1+(n+1)/3*3)=n+1 by omega,one_pow,one_mul] at he
 have he':=(nzY ht hy).add he
 rw[zero_add] at he'
 refine⟨_,he',?_,?_⟩
 · rw[mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hL),mul_one]
   exact hu
 · intro h
   have hu':=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hL)
   rwa[hu',map_zero,zero_mul,add_zero]
end aaa.aab.fQp
end
end
section
/-! A factor with nonconstant symbol on the first rational axis. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fth
open Finset Polynomial
open scoped Classical
variable{F K L:Type} [Field F][Field K][Field L][Algebra F K][Algebra K L]
 {x:L}{v u c:K}{i d m k:ℕ}{f h:L[X]}{H:K[X]}
theorem bound(hx:Transcendental K x)(hv:∀r:K,r∈IntermediateField.adjoin F {v})
  (hc:c≠0)(hH:H≠0)(hl:Lift x d h H)
  (hs:∀j,fti.Small F v k (c*H.coeff j))
  (hf:f.Monic)(hr:∀j, ∃w:K,Top x 0 (f.coeff j) w)
  (hz:Top x 0 (f.coeff i) u)(ht:Transcendental F u)
  (hd:f^m∣h):m≤k:=by
 obtain⟨G,hG⟩:=Lift.exists_of hr
 have htop:G.coeff f.natDegree=1:=by
  have ha:=hG f.natDegree
  rw[coeff_natDegree,hf.leadingCoeff] at ha
  exact ha.unique hx (Top.one _)
 refine azI hv hc hH hs (f:=G) (i:=i) ?_ ?_
  ((hG.pow m).dvd hx (hf.pow m) hl hd)
 · rw[←htop];exact abm.aMB F G _
 · rwa[(hG i).unique hx hz]
end aaa.Plane.fth
end
end
section
/-! Each label either belongs to the old layer or has a nonzero restricted leading form. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQp
open Finset Module adI Biv aae abk.Geometry abk.agR Plane Plane.fth Plane.fti
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w k n i j:ℕ}{z y:Φ}{h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
local notation "v" => uv φ 1
local notation "Y" => axis φ 2
local notation "Z" => axis φ 3
theorem choice{L:K}(ht:Top Y 3 Z L)(hL:L≠0)(hx:Transcendental K Y)
  (hz:∀i,h.coeff i∈view φ a w k n):
  (∀i,h.coeff i∈fQq.ahc φ a w (k+1)) ∨
  ∃(d:ℕ) (c:K) (P:Polynomial K),c≠0∧P≠0∧Lift Y d h P ∧
    ∀i,fti.Small F v k (c*P.coeff i):=by
 induction n with
 | zero=>
  left
  exact fun i=>fQq.ah8 φ a w (show 0+1≤k+1 by omega)
   (sCI _ _ _ _ _ (hz i))
 | succ n ih=>
  by_cases hk:k<n+1
  · have hf:=fun i=>advance ht hL hk (hz i)
    choose u hu hs hzero using hf
    obtain⟨P,hP⟩:=Lift.exists_of (fun i=>⟨u i,hu i⟩)
    have hcoeff (i:ℕ):P.coeff i=u i:=(hP i).unique hx (hu i)
    by_cases hp:P=0
    · exact ih (fun i=>hzero i (by rw[←hcoeff,hp,Polynomial.coeff_zero]))
    refine Or.inr ⟨n+1,_,P,inv_ne_zero (pow_ne_zero ((n+1)/3) hL),hp,hP,fun i=> ?_⟩
    rw[hcoeff];exact hs i
  left
  exact fun i=>fQq.ah8 φ a w (show n+1+1≤k+1 by omega)
   (sCI _ _ _ _ _ (hz i))
end aaa.aab.fQp
end
end
section
/-! Bijection for the additional rows of the (1,3) layer. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.fQp
open Finset adI
open scoped Classical
variable{a w k i j m:ℕ}
noncomputable def sCJ(a w k:ℕ):=
 (aha a w k (2*k)).filter (fun x=>k<fQq.tail x)
theorem sCQ(a w k:ℕ):
  (aha a w k (2*k)).card=(fQq.aha a w (k+1)).card+(sCJ a w k).card:=by
 have he:aha a w k (2*k)=fQq.aha a w (k+1) ∪ sCJ a w k:=by
  ext x
  rw[sCJ,mem_union,mem_filter,fQq.afA,afA]
  omega
 rw[he,card_union_of_disjoint]
 apply disjoint_left.mpr
 intro x hx hy
 exact(mem_filter.mp hy).2.not_ge (Nat.le_of_lt_succ (fQq.afA.mp hx).2.2)
def lo(k i:ℕ):=(k+3-i)/3
def top(w k i:ℕ):=max (lo k i) (min ((2*k+3-i)/3) ((w+3-2*i)/3))
def mid(w k i:ℕ):=min (top w k i) (max (lo k i) ((w+3-2*i-k)/3))
def sCS(w k i j:ℕ):=min (k+1) (w+1-2*i-3*j)
def sCK(a i j m:ℕ):=a+1-i-j-m
abbrev hOd:=(Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ)
def slots(a w k:ℕ):Finset hOd:=
 (range 3).sigma fun i=>(Ico (lo k i) (top w k i)).sigma fun j=>
  (range (sCS w k i j)).sigma fun m=>range (sCK a i j m)
theorem sDb(x:Shape):
  x∈sCJ a w k↔x 0+x 1+x 2+x 3≤a∧x 1+2*x 2+3*x 3≤w ∧
   k<x 2+3*x 3∧x 2+3*x 3≤2*k∧x 2<3∧x 1≤k:=by
 rw[sCJ,mem_filter,afA,fQq.aen,adW,ad8]
 omega
theorem sDc(q:hOd):
  q∈slots a w k↔q.1<3∧(lo k q.1≤q.2.1∧q.2.1<top w k q.1) ∧
   q.2.2.1<sCS w k q.1 q.2.1∧q.2.2.2<sCK a q.1 q.2.1 q.2.2.1:=by
 rw[slots,mem_sigma,mem_range,mem_sigma,mem_Ico,mem_sigma,mem_range,mem_range]
private noncomputable def akM(q:hOd):Shape:=
 Finsupp.equivFunOnFinite.symm ![q.2.2.2,q.2.2.1,q.1,q.2.1]
theorem sCO(a w k:ℕ):
  (sCJ a w k).card= ∑i∈range 3, ∑j∈Ico (lo k i) (top w k i),
   ∑m∈range (sCS w k i j),sCK a i j m:=by
 have he:(sCJ a w k).card=(slots a w k).card:=by
  refine card_nbij' (fun x=>⟨x 2,x 3,x 1,x 0⟩) akM ?_ ?_ ?_ ?_
  · intro x hx
    have hx':=(sDb x).mp hx
    apply(sDc _).mpr
    dsimp only[lo,top,sCS,sCK]
    omega
  · intro q hq
    have ht:=(sDc _).mp hq
    unfold top lo sCS sCK at ht
    apply(sDb _).mpr
    change q.2.2.2+q.2.2.1+q.1+q.2.1≤a∧q.2.2.1+2*q.1+3*q.2.1≤w ∧
     k<q.1+3*q.2.1∧q.1+3*q.2.1≤2*k∧q.1<3∧q.2.2.1≤k
    omega
  · intro x _
    ext i
    fin_cases i<;>rfl
  · intro q _
    rfl
 rw[he,slots,card_sigma]
 simp only[card_sigma,card_range]
theorem sCR(ha:w≤a)(hj:j∈Ico (lo k i) (top w k i)):
  2*(∑m∈range (sCS w k i j),(sCK a i j m:ℤ)) =
   sCS w k i j*(2*(a:ℤ)+3-2*i-2*j-sCS w k i j):=by
 have hu:sCS w k i j≤a+1-i-j:=by
  rw[mem_Ico] at hj
  unfold top sCS at *
  omega
 have hh (n:ℕ) (hn:n≤a+1-i-j) (hp:i+j≤a+1):
   2*(∑m∈range n,(sCK a i j m:ℤ)) =
    n*(2*(a:ℤ)+3-2*i-2*j-n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have he:(sCK a i j n:ℤ)=a+1-(i:ℤ)-j-n:=by unfold sCK;omega
   rw[sum_range_succ,mul_add,ih (by omega),he]
   push_cast
   ring
 exact hh _ hu (by rw[mem_Ico] at hj;unfold top at hj;omega)
end aaa.aab.fQp
end
section
/-! Exact arithmetic for the added monomials. The count uses two quadratic
pieces in the third exponent and rational summation with denominator 24. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.fQp
open Finset adI
open scoped Classical
variable{a w k i j m n:ℕ}
def item(a i c d j:ℤ):=
 (c-d*j)*(2*a+3-2*i-2*j-(c-d*j))
def sCP(a i c d n:ℤ):=
 let z:=2*a+3-2*i-c
 aib.sCM (c*z) (c*(d-2)-d*z) (-(d*(d-2))) 0 n
def group(a w k i:ℕ):ℤ:=
 let s:=lo k i
 let t:=top w k i
 let r:=mid w k i
 let c:ℤ:=(w:ℤ)+1-2*i
 sCP a i (k+1) 0 r-sCP a i (k+1) 0 s +
  (sCP a i c 3 t-sCP a i c 3 r)
def extra(a w k:ℕ):=
 (group a w k 0+group a w k 1+group a w k 2).toNat/24
theorem mIK(a i c d:ℤ)(n:ℕ):
  sCP a i c d n=12 * ∑j∈range n,item a i c d j:=by
 induction n with
 | zero=>simp[sCP,aib.sCM]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  unfold sCP
  dsimp only
  rw[Nat.cast_succ,aib.sCN]
  unfold item
  ring
theorem sCL(a i c d:ℤ)(h:m≤n):
  sCP a i c d n-sCP a i c d m =
    12 * ∑j∈Ico m n,item a i c d j:=by
 rw[mIK,mIK,←mul_sub,←sum_Ico_eq_sub _ h]
theorem mZV(ha:w≤a)(k i:ℕ):
  group a w k i=24 * ∑j∈Ico (lo k i) (top w k i),
   ∑m∈range (sCS w k i j),(sCK a i j m:ℤ):=by
 have hmid:lo k i≤ mid w k i:=by unfold mid top;omega
 have htop:mid w k i≤top w k i:=min_le_left ..
 rw[←sum_Ico_consecutive _ hmid htop,mul_add]
 unfold group
 dsimp only
 rw[sCL _ _ _ _ hmid,sCL _ _ _ _ htop]
 congr 1
 · rw[mul_sum,mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj':j∈Ico (lo k i) (top w k i):=
    mem_Ico.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans_le htop⟩
   have he:sCS w k i j=k+1:=by
    rw[mem_Ico] at hj
    unfold mid at hj
    unfold sCS
    omega
   rw[show(24:ℤ)=12*2 by decide,mul_assoc,sCR ha hj',he]
   unfold item
   push_cast
   ring
 · rw[mul_sum,mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj':j∈Ico (lo k i) (top w k i):=
    mem_Ico.mpr ⟨hmid.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
   have he:(sCS w k i j:ℤ)=(w:ℤ)+1-2*i-3*j:=by
    rw[mem_Ico] at hj
    unfold mid top at hj
    unfold sCS
    omega
   rw[show(24:ℤ)=12*2 by decide,mul_assoc,sCR ha hj',he]
   rfl
theorem mFB(ha:w≤a)(k:ℕ):(sCJ a w k).card=extra a w k:=by
 have h:24*((sCJ a w k).card:ℤ) =
   group a w k 0+group a w k 1+group a w k 2:=by
  rw[sCO]
  push_cast
  rw[mul_sum]
  simp only[←mZV ha,sum_range_succ,sum_range_zero,zero_add]
 unfold extra
 omega
def aNg(a w b u k:ℕ):=
 fQq.prefix a w (k+1)+extra a w k-fQq.prefix (a-b) (w-u) (k+1-3)
def left(a w b u l k:ℕ):=
 (l-k)*(Biv.aiJ a w-Biv.aiJ (a-b) (w-u)-aNg a w b u k)
open Module aae MvPolynomial in
theorem rank_eq{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
  (hp:aab.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:fQq.width H=3)(hq:4<aab.width H)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)(k:ℕ):
  finrank E (view φ a w k (2*k))=aNg a w H.totalDegree (idx H) k:=by
 have hc:=hNj hp hh hb hu ht hq k
 rw[sCQ,fQq.aic ha,fQq.aic hr,mFB ha] at hc
 unfold aNg
 omega
end aaa.aab.fQp
end
section
/-! Specialization at the new rows forces a multiplicity bound. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab.fQp
open Plane Plane.fti Plane.fth
open Finset Module aaf Gauge abm abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k W T M a w n m p:ℕ}{z u:Φ}{f h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
private theorem fEF(hφ:Fractions φ.toRingHom){Y₃:Polynomial K}
  (hy:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)(z:Φ):z∈aPO φ:=by
 have hi (i:Coord):axis φ i∈aPO φ:=by
  by_cases h:i=3
  · rw[h,←hy]
    apply floor_le
    rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval]
    exact⟨Y₃,rfl⟩
  exact floor_le (acG φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈aPO φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (acF φ (aca.mp (abo.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
open Polynomial in
private theorem fEz{F₀ L:Type} [Field F₀][Field L][Algebra F₀ L]
  {v r:L}(hz:Transcendental F₀ v)
  (ha:r∈IntermediateField.adjoin F₀ {v})(hy:IsAlgebraic F₀ r):
  ∃c:F₀,r=algebraMap F₀ L c:=by
 obtain⟨R,hR⟩:=acr hz
 obtain⟨p,q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F₀ r).mp ha
 let f:=aeval (RatFunc.X:RatFunc F₀) p/aeval (RatFunc.X:RatFunc F₀) q
 have hf:R f=r:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic F₀ f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
theorem sCV(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(ht:fQq.width H=3)
  (hh:h≠0)(hf:f∈parts h)
  (hr:∀j,h.coeff j∈fQq.ahc φ a w (n+1))
  (hx:Transcendental K (f.coeff i)){r:ℕ}{s:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin K {f.coeff i}) s):
  r*agW h f≤n:=by
 have hc:Cut φ 2 aOD 3:=ag4 (by decide) (by decide) (by decide)
  (agS.mp ht.le) ((hp H).mpr (dvd_refl _)) hn
 have hs:agT E h≤ag9 φ aOD aOD n n:=by
  refine agU.mpr fun j=> ?_
  obtain⟨P,hP,he⟩:=hr j
  have hw:abo aOD n P:=fun x hx=>
   Nat.le_of_lt_succ (fQq.afA.mp (fQq.afC.mp hP x hx)).2.2
  exact⟨P,hw,hw,he⟩
 have h:=hc.ahg hφ (ag6 hφ hh hf hs i) (ahd hx hi)
 change r*agW _ _*(1*3)≤3*n at h
 omega
theorem symbol(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (ht:fQq.width H=3){P:Polynomial K}(hP:P.natDegree=3)
  (he:Polynomial.aeval (axis φ 2) P=axis φ 3)
  (hh:h≠0)(hf:f∈parts h)(hz:δ (f.coeff i)=0)
  (hr:∀j,h.coeff j∈view φ a w k (2*k))(hm:k<agW h f)
  (hx:Transcendental K (f.coeff i)):
  ∃u:K,Top (axis φ 2) 0 (f.coeff i) u∧Transcendental F u:=by
 have hi:=independent hp hn
 have hy:Transcendental K (axis φ 2):=acT hi 2
 have hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}:=by
  by_contra hbad
  have hi':LinearIndependent (IntermediateField.adjoin K {f.coeff i})
    (fun j:Fin 2=>if j=0 then axis φ 2 else 1):=by
   apply linearIndependent_fin2.mpr
   simp only[one_ne_zero,↓reduceIte]
   refine⟨one_ne_zero,fun b hb=>hbad ?_⟩
   rw[←hb,Algebra.smul_def,mul_one]
   exact b.property
  have:=sCV hp hφ hn ht hh hf (fun j=>sCI _ _ _ _ _ (hr j)) hx hi'
  omega
 obtain⟨D,hD,hDz⟩:=ae9 hd hn
 obtain⟨a,b,c,d,hm',hne⟩:=abU hy (fEF hφ he _) hg
 have hxy:Polynomial.aeval (axis φ 2) P=D (axis φ 2):=by
  rw[hD.next 2 (by decide)]
  exact he
 obtain⟨ha,hc,_,htrans⟩:=fEE hy hP hxy (fEv hD)
  (fEx hi hD) hx (hDz _ hz) hm' hne
 exact⟨_,Top.abU ha hc hm',htrans⟩
open Polynomial in
theorem sCU(hp:aab.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (ht:abo aOD 3 H)(h:4<aab.width H):
  ∃Y₃:Polynomial K,Y₃.natDegree=3∧Polynomial.aeval (axis φ 2) Y₃=axis φ 3:=by
 let a:=part φ H 0 1
 let b:=part φ H 3 0
 let c:=part φ H 2 0
 let d:=part φ H 1 0
 let e:=part φ H 0 0
 let Q:Polynomial K:=C b*Polynomial.X^3+C c*Polynomial.X^2+C d*Polynomial.X+C e
 have hb:b≠0:=fER hp hn ht h
 have hQ:Q.natDegree=3:=natDegree_cubic hb
 have he:κ a*axis φ 3+aeval (axis φ 2) Q=0:=by
  unfold Q
  rw[map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
   aeval_X,aeval_C,aeval_C,aeval_C,aeval_C]
  rw[←add_assoc,←add_assoc,←add_assoc]
  exact(fEP (φ:=φ) ht).symm.trans ((hp H).mpr (dvd_refl _))
 have ha:a≠0:=by
  intro ha
  rw[ha,map_zero,zero_mul,zero_add] at he
  have hz:Transcendental K (axis φ 2):=acT (independent hp hn) 2
  have he':Q=0:=transcendental_iff_injective.mp hz (by rw[he,map_zero])
  rw[he',natDegree_zero] at hQ
  omega
 let Y₃:=C (-a⁻¹)*Q
 have hd:Y₃.natDegree=3:=by
  unfold Y₃
  rwa[natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero ha))]
 refine⟨Y₃,hd,?_⟩
 have hne:κ a≠0:=(map_ne_zero_iff _ (algebraMap (base φ 2) Φ).injective).mpr ha
 unfold Y₃
 rw[map_mul,aeval_C,map_neg,map_inv₀,eq_neg_of_add_eq_zero_right he]
 field_simp
theorem ae8[CharP Φ p](hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (ht:fQq.width H=3)(hq:4<aab.width H)
  (hh:h≠0)(hr:∀j,h.coeff j∈view φ a w k (2*k)):agQ E δ h k:=by
 intro f hf hfix hm i
 have hz (j):δ (f.coeff j)=0:=by rw[←ab2,hfix,Polynomial.coeff_zero]
 have hr₀:h∈aab.afq φ h.natDegree a w (w+1):=
  ag5.mpr ⟨le_rfl,fun j=>ahf _ _ _ _ _ (hr j)⟩
 refine agV hp hφ hn hd hv (ag7 hφ hh hf hr₀ i)
  (agX hf) ha ?_ (hz i)
 by_contra hx
 change Transcendental K (f.coeff i) at hx
 obtain⟨P,hP,he⟩:=sCU hp hn (agS.mp ht.le) hq
 have hy:Transcendental K (axis φ 2):=acT (independent hp hn) 2
 have hL:P.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr
  (fun he=>by rw[he,Polynomial.natDegree_zero] at hP;omega)
 have hs:Top (axis φ 2) 3 (axis φ 3) P.leadingCoeff:=by
  have hg:=Top.poly (axis φ 2) (P:=P) le_rfl
  rwa[he,Polynomial.coeff_natDegree,hP] at hg
 rcases choice hs hL hy hr with low|⟨d,c,A,hc,hA,hl,hsmall⟩
 · obtain⟨s,hi⟩:=single φ δ _ (hz i) hx
   have:=sCV hp hφ hn ht hh hf low hx hi
   omega
 obtain⟨u,hu,htrans⟩:=symbol hp hφ hn hd ht hP he hh hf (hz i) hr hm hx
 have hregular (j):∃u:K,Top (axis φ 2) 0 (f.coeff j) u:=by
  by_cases h:IsAlgebraic K (f.coeff j)
  · obtain⟨u,hu⟩:=fEz hy (fEF hφ he _) h
    exact⟨u,by rw[hu];exact Top.const ..⟩
  obtain⟨u,hu,_⟩:=symbol hp hφ hn hd ht hP he hh hf (hz j) hr hm h
  exact⟨u,hu⟩
 exact hm.not_ge (fth.bound hy fEw hc hA hl hsmall
  (good hh hf).2.1 hregular hu htrans ⟨adu h f,(abm.join hf).symm⟩)
end aaa.aab.fQp
end
end
section
/-! Three rank bounds for the degree-one branch with full boxes. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.fQp
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w n i p l k r:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
theorem fQu(hn:pderiv 3 H≠0)(ht:fQq.width H=3)
  (hq:aab.width H≤4):agP.width H=2:=by
 refine le_antisymm (Finset.sup_le fun ν hν=> ?_) (agP.ahh hn)
 have h₁:aab.tail ν≤4:=(agZ aab.scale H _ hν).trans hq
 have h₂:fQq.tail ν≤3:=(agZ fQq.scale H _ hν).trans ht.le
 rw[aab.aen] at h₁
 rw[fQq.aen] at h₂
 change agP.tail ν≤2
 rw[agP.aen]
 omega
theorem sDa(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w n:ℕ):
  fQq.ahc φ a w n≤aab.ahc φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine aab.afC.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=fQq.afA.mp (fQq.afC.mp hF x hx)
 exact aab.afA.mpr ⟨ha,hw,by rw[aab.aen];rw[ad8] at hw;omega⟩
theorem fQs(hr:h∈aab.afq φ l a w (w+1)):
  ∀j,h.coeff j∈fQq.ahc φ a w (w+1):=by
 intro j
 obtain⟨P,hP,he⟩:=(ag5.mp hr).2 j
 refine⟨P,fQq.afC.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=aab.afA.mp (aab.afC.mp hP x hx)
 exact fQq.afA.mpr ⟨ha,hw,by rw[fQq.aen];rw[ad8] at hw;omega⟩
theorem fQr(hr:h∈aab.afq φ l a w (w+1)):
  h∈agP.afq φ l a w (2*w/3+1):=by
 refine ag5.mpr ⟨(ag5.mp hr).1,fun j=> ?_⟩
 obtain⟨P,hP,he⟩:=(ag5.mp hr).2 j
 refine⟨P,agP.afC.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=aab.afA.mp (aab.afC.mp hP x hx)
 exact agP.afA.mpr ⟨ha,hw,by rw[agP.aen];rw[ad8] at hw;omega⟩
theorem fQw[CharP Φ p](hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)(ht:fQq.width H=3)
  (hh:h≠0)(hr:∀j,h.coeff j∈fQq.ahc φ a w (k+1)):
  agQ E δ h k:=by
 intro f hf he hm i
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 have h₀:h∈aab.afq φ h.natDegree a w (w+1):=
  ag5.mpr ⟨le_rfl,fun j=>sDa _ _ _ _ (hr j)⟩
 refine agV hp hφ hn hd hv (ag7 hφ hh hf h₀ i)
  (agX hf) ha ?_ hz
 by_contra htr
 obtain⟨x,hx⟩:=single φ δ _ hz htr
 have:=sCV hp hφ hn ht hh hf hr htr hx
 omega
variable[Infinite E][CharP Φ p]
theorem sC9(hk:0<k)(hl:l<p)
  (hv:V≤aab.afq φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬agQ E δ P k)
  {U:Submodule E Φ}(hu:U≤aab.ahc φ a w (w+1))
  (ht:∀P:Polynomial Φ,P≠0→(∀i,P.coeff i∈U)→agQ E δ P k):
  finrank E V≤(l-k)*(finrank E (aab.ahc φ a w (w+1))-finrank E U):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 refine ai7.narrow hu hk hl (fun _ h=>(ag5.mp (hv h)).1)
  (fun _ h=>(ag5.mp (hv h)).2) ?_
 intro P hP hne
 have hb:=hbad P hP hne
 unfold agQ at hb
 push Not at hb
 obtain⟨f,hf,he,hm,i,hi⟩:=hb
 refine⟨f,hf,hm,?_⟩
 intro R hR hmem hf'
 exact le_of_not_gt (fun hg=>hi (ht R hR hmem f hf' he hg i))
theorem arf(hk:0<k)(hl:l<p)
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:fQq.width H=3)(hq:4<aab.width H)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤aab.afq φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬agQ E δ P k):
  finrank E V≤left a w H.totalDegree (idx H) l k:=by
 unfold left
 rw[←agP.aiM hp hh hb hu ha hr,←rank_eq hp hh hb hu ht hq ha hr]
 exact sC9 hk hl hs hbad (ahf ..)
  (fun _=>ae8 hp hφ hn hd hv hc ht hq)
def fQv(a w b u l k:ℕ):=
 (l-k)*(aiJ a w-aiJ (a-b) (w-u)-
  (fQq.prefix a w (k+1)-fQq.prefix (a-b) (w-u) (k+1-3)))
theorem fQx(hk:0<k)(hl:l<p)
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:fQq.width H=3)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤aab.afq φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬agQ E δ P k):
  finrank E V≤fQv a w H.totalDegree (idx H) l k:=by
 have hx:=fQq.ah4 hp hh hb hu (k+1)
 rw[ht,fQq.aic ha,fQq.aic hr] at hx
 unfold fQv
 rw[←agP.aiM hp hh hb hu ha hr,←hx,Nat.add_sub_cancel]
 exact sC9 hk hl hs hbad (sDa ..)
  (fun _=>fQw hp hφ hn hd hv hc ht)
theorem fQt(hk:0<k)(hl:l<p)
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:fQq.width H=3)(hq:aab.width H≤4)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤aab.afq φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬agQ E δ P k):
  finrank E V≤agP.left a w H.totalDegree (idx H) 2 1 l k:=by
 have hq':=fQu (show pderiv 3 H≠0 from fun h=>hn (by rw[h,map_zero])) ht hq
 rw[←hq']
 exact ai7.angle hk hl (by decide) hp hφ hn hh hb hu ha hr hs
  (fun _ hP hne=>ai7.witness hp hφ hn hd hv hc (single φ δ) hne (hs hP) (hbad _ hP hne))
end aaa.aab.fQp
end
section
/-! The reciprocal chart bounds every exponent of a relation, without a
restriction on the degree of the last coordinate or the characteristic. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}
namespace aib
def a5d(φ:MvPolynomial Coord E →ₐ[E] Φ):=
 Algebra.adjoin (base φ 2) ({(axis φ 2)⁻¹}:Set Φ)
theorem mWO(φ:MvPolynomial Coord E →ₐ[E] Φ):(axis φ 2)⁻¹∈a5d φ:=
 Algebra.subset_adjoin (Set.mem_singleton _)
theorem inv_base(hx:x∈base φ 2):x∈a5d φ:=
 (a5d φ).algebraMap_mem ⟨x,hx⟩
/-- With D' = X₂⁻¹D the base field moves polynomially in X₂⁻¹. -/
theorem mWP(hf:Flow φ d₀ D)(hx:axis φ 2≠0)(e:base φ 2):
  ((axis φ 2)⁻¹•D) (algebraMap (base φ 2) Φ e)∈a5d φ:=by
 let U:=(axis φ 2)⁻¹•D
 have hu (a:Φ):U a=(axis φ 2)⁻¹*D a:=rfl
 change U e.val∈a5d φ
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>U x∈a5d φ)
  ?_ ?_ ?_ ?_ ?_ e.property
 · rintro _ ⟨i,hi,rfl⟩
   obtain⟨hi,hj⟩:=hi
   rcases (show i=0∨i=1 by omega) with rfl|rfl
   · rw[hu,hf.next 0 (by decide)]
     exact mul_mem (mWO φ) (inv_base (acU φ (j:=1) ⟨by decide,by decide⟩))
   rw[hu,hf.next 1 (by decide)]
   change (axis φ 2)⁻¹*axis φ 2∈a5d φ
   rw[inv_mul_cancel₀ hx]
   exact one_mem _
 · intro a
   rw[hu,hf.start]
   exact mul_mem (mWO φ) (inv_base ((base φ 2).algebraMap_mem _))
 · intro x y _ _ ha hb
   rw[map_add]
   exact add_mem ha hb
 · intro x ha h
   rw[U.leibniz_inv,smul_eq_mul]
   exact mul_mem (neg_mem (pow_mem (inv_base (inv_mem ha)) _)) h
 intro x y ha hb h k
 rw[U.leibniz,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem (inv_base ha) k) (mul_mem (inv_base hb) h)
theorem mWQ(hf:Flow φ d₀ D)(hx:axis φ 2≠0)
  (ht:Transcendental (base φ 2) z)(hz:D z=0)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z}):
  IsIntegral (a5d φ) (axis φ 3/(axis φ 2)^3):=by
 let U:=(axis φ 2)⁻¹•D
 have hu:U z=0:=by change (axis φ 2)⁻¹*D z=0;rw[hz,mul_zero]
 have hh:=acR.acY ht hu
  (fun a=>integral_mem (a5d φ) ((a5d φ).algebraMap_mem a))
  (fun a=>integral_mem (a5d φ) (mWP hf hx a))
  (inv_mem hs) (integral_mem (a5d φ) (mWO φ))
 have he: -U (axis φ 2)⁻¹=axis φ 3/(axis φ 2)^3:=by
  change -((axis φ 2)⁻¹*D (axis φ 2)⁻¹)=_
  rw[D.leibniz_inv,smul_eq_mul,hf.next 2 (by decide),div_eq_mul_inv,←inv_pow]
  change -((axis φ 2)⁻¹*(-(axis φ 2)⁻¹^2*axis φ 3))=_
  ring
 rw[←he]
 exact hh.neg
theorem mWU(hx:axis φ 2≠0)(ha:x∈a5d φ):
  mWF φ true 0 x:=by
 refine Algebra.adjoin_induction (p:=fun x _=>mWF φ true 0 x)
  ?_ (fun e=>mWF.base e.property) (fun _ _ _ _=>mWF.add)
  (fun _ _ _ _=>mWF.mul) ha
 rintro _ rfl
 refine⟨1,MvPolynomial.X 2,aca.mp (abo.var 2),hx,?_,by simp,by simp,?_⟩
 · rw[map_one]
   exact(inv_mul_cancel₀ hx).symm
 intro _
 rw[mWI _ (aca.mp abo.one),degreeOf_one]
 exact Nat.zero_le _
theorem mWS(hx:axis φ 2≠0)
  (h:IsIntegral (a5d φ) (axis φ 3/(axis φ 2)^3)):
  ∃n:ℕ,0<n∧mWF φ true (n-1) (-((axis φ 3/(axis φ 2)^3)^n)):=by
 apply mWF.integral h
 · intro a
   exact mWU hx a.property
 have h₂:active (MvPolynomial.X 2:MvPolynomial Coord E) 2:=aca.mp (abo.var 2)
 have h₂':active ((MvPolynomial.X 2:MvPolynomial Coord E)^3) 2:=
  aca.mp ((aca.mpr h₂).pow 3)
 refine⟨MvPolynomial.X 3,MvPolynomial.X 2^3,h₂',?_,?_,by rw[degreeOf_X_self],by simp,?_⟩
 · rw[map_pow]
   exact pow_ne_zero _ hx
 · rw[map_pow]
   exact(div_mul_cancel₀ _ (pow_ne_zero 3 hx)).symm
 intro _
 rw[degreeOf_X_self_pow]
 exact agS.mpr (abo.var 3)
/-- Raising the last weight by c can add at most c times the last degree. -/
theorem mWV(P:MvPolynomial Coord E)(c:ℕ):
  cost (c+3) P≤cost 3 P+c*P.degreeOf 3:=by
 apply mWL
 intro ν hν
 rw[add_mul,add_comm (c*ν 3),←add_assoc]
 exact Nat.add_le_add (mWJ 3 hν) (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hν))
theorem mWX(h:cost c Q<cost c P):cost c P≤cost c (P+Q):=by
 have hu:cost c (P+Q-Q)≤ max (cost c (P+Q)) (cost c Q):=
  agS.mpr ((agS.mp (le_max_left _ _)).sub (agS.mp (le_max_right _ _)))
 rw[add_sub_cancel_right] at hu
 exact(le_max_iff.mp hu).resolve_right h.not_ge
/-- Saturation of the shift bound passes to every nonzero factor. -/
theorem mWW(hn:P≠0)(hd:H∣P)
  (h:cost 3 P+c*P.degreeOf 3≤cost (c+3) P):
  cost 3 H+c*H.degreeOf 3≤cost (c+3) H:=by
 obtain⟨R,rfl⟩:=hd
 have ha:=left_ne_zero_of_mul hn
 have hb:=right_ne_zero_of_mul hn
 rw[mWK _ ha hb,degreeOf_mul_eq ha hb,mul_add,mWK _ ha hb] at h
 have:=mWV R c
 omega
theorem mWR(hp:aab.principal φ H)(hx:axis φ 2≠0)
  (hi:IsIntegral (a5d φ) (axis φ 3/(axis φ 2)^3))(hc:0<c):
  cost 3 H+c*H.degreeOf 3≤cost (c+3) H:=by
 obtain⟨n,hn,P,Q,hq,hQ,he,hp',_,hw⟩:=mWS hx hi
 let T:=P*MvPolynomial.X 2^(3*n)
 let F:=Q*MvPolynomial.X 3^n+T
 have hQ':Q≠0:=fun e=>hQ (by rw[e,map_zero])
 have ht:T.degreeOf 3<n:=by
  refine(degreeOf_mul_le ..).trans_lt ?_
  rw[degreeOf_X_pow_of_ne _ (by decide)]
  omega
 have hd:F.degreeOf 3=n:=mWM hq hQ' ht
 have hF:F≠0:=by intro e;rw[e,degreeOf_zero] at hd;omega
 have hdiv:H∣F:=(hp F).mp (by
  unfold F T
  rw[map_add,map_mul,map_mul,map_pow,map_pow,he,div_pow,pow_mul]
  change φ Q*axis φ 3^n+(-(axis φ 3^n/((axis φ 2)^3)^n)*φ Q) *
   ((axis φ 2)^3)^n=0
  rw[neg_mul,neg_mul,mul_right_comm (_/_),div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hx))]
  ring)
 have ht₃:cost 3 T≤Q.degreeOf 2+3*n:=by
  have h₂:abo (scale 3) 1 (MvPolynomial.X 2:MvPolynomial Coord E):=abo.var _
  apply mWT (hw rfl)
  exact agS.mpr ((h₂.pow _).mono (by rw[mul_one]))
 have hu:cost 3 F≤Q.degreeOf 2+3*n:=mWG (mWH hq hQ' 3 n).le ht₃
 have hl:Q.degreeOf 2+(c+3)*n≤cost (c+3) F:=by
  rw[←mWH hq hQ' (c+3) n]
  apply mWX
  rw[mWH hq hQ',add_mul]
  have hs:=mWV T c
  have hc':=Nat.mul_lt_mul_of_pos_left ht hc
  omega
 apply mWW hF hdiv
 rw[hd]
 rw[add_mul] at hl
 omega
end aib
open aib
/-- At every monomial the degree in X₂ is at most three times the
distance from the top degree in X₃. -/
theorem mWY(hp:aab.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):
  ∀ν∈H.support,ν 2+3*ν 3≤3*H.degreeOf 3:=by
 obtain⟨D,hD,hf⟩:=ae9 hd hn
 obtain⟨z,hz,ht,hs⟩:=mWN hm
 have hx:Transcendental (base φ 2) (axis φ 2):=acT (independent hp hn) 2
 have hi:=mWQ hD hx.ne_zero ht (hf _ hz) hs
 obtain⟨c,hc,ha⟩:=ddN hp (ddO hD ht (hf _ hz) hs)
 have hh:=(mWR hp hx.ne_zero hi hc).trans ha
 rw[add_mul] at hh
 intro ν hν
 exact(mWJ 3 hν).trans (by omega)
theorem mWZ(hp:aab.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):aab.width H≤6*H.degreeOf 3:=by
 apply agS.mpr
 intro ν hν
 change aab.tail ν≤_
 rw[aab.aen]
 have:=mWY hp hn hd hm ν hν
 omega
theorem c9M(hp:aab.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ):
  Multiplicity φ δ 2∨aab.width H≤6*H.degreeOf 3:=
 or_iff_not_imp_left.mpr (mWZ hp hn hd)
end aaa.Plane
end
end
section
/-! Direct integration of any proven rank ceilings at a list of tariff nodes. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aab.ai9
open Finset Module adI Biv
open scoped Classical
variable{a b c d e l m n r t u w i j:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {Q:Submodule E M}{W:ℕ→ Submodule E M}
 {N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→M→ Prop}
 {xs:List (ℕ×ℕ)}{o:aap.aiH}
/-- The terminal price is z, the current price y, and x is the current rank ceiling. -/
def fee(L:ℕ→ℕ)(z:ℕ):ℕ→ℕ→ List (ℕ×ℕ)→ℕ
 | x,y,[]=>(z-y)*x
 | x,y,p::ps=>(p.2-y)*x+fee L z (L p.1) p.2 ps
def path(N:ℕ→ℕ→Bool)(z:ℕ):ℕ→ List (ℕ×ℕ)→Bool
 | y,[]=>decide (y≤z)
 | y,p::ps=>decide (y≤p.2) && N p.1 p.2 && path N z p.2 ps
def test(o:aap.aiH)(N:ℕ→ℕ→Bool)(L:ℕ→ℕ)(x l t:ℕ):Bool:=
 N t o.z && path N o.z 0 o.levels &&
  decide (fee L o.z x 0 o.levels≤(l+1)*o.cap)
theorem region(hf:∀i,Module.Finite E (W i))(hw:Antitone W)
  (h:finrank E (W i)≤a)(j:ℕ):
  ∑r∈Ico i j,finrank E (W r)≤(j-i)*a:=by
 have hi:=hf i
 refine le_trans (sum_le_sum (fun r hr=>
  (Submodule.finrank_mono (hw (mem_Ico.mp hr).1)).trans h)) ?_
 rw[sum_const,Nat.card_Ico,smul_eq_mul]
theorem integrate(hf:∀i,Module.Finite E (W i))(hw:Antitone W)
  (h:finrank E (W i)≤a)(hpath:path N j i xs=true)
  (hbound:∀k y,N k y=true→finrank E (W y)≤L k):
  i≤j∧ ∑r∈Ico i j,finrank E (W r)≤fee L j a i xs:=by
 induction xs generalizing i a with
 | nil=>
  rw[path,decide_eq_true_eq] at hpath
  exact⟨hpath,region hf hw h j⟩
 | cons p ps ih=>
  simp only[path,Bool.and_eq_true,decide_eq_true_eq] at hpath
  obtain⟨⟨hle,hp⟩,hs⟩:=hpath
  obtain⟨hj,hh⟩:=ih (hbound _ _ hp) hs
  refine⟨hle.trans hj,?_⟩
  rw[←sum_Ico_consecutive _ hle hj,fee]
  exact Nat.add_le_add (region hf hw h p.2) hh
variable{k:Type} [Field k]{H:ahI k}{V:Submodule k (ahJ k)}
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {z:ahJ k→M}
theorem sieve[Module.Finite k V][Module.Finite E Q]
  (hz:faithful H E z)(hv:V≤aGB k l a w d n)
  (hQ:∀h∈V,z h∈Q)(hr:finrank E Q≤b)
  (htest:test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀S:Submodule E M,S≤Q →
    (∀h∈S,h≠0→ ¬P i h)→finrank E S≤L i)
  (hend:∀h∈Q,h≠0→ P t h)
  (hp:(l+1)*o.cap+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃i y,N i y=true∧ ∃h∈aKz E z (axa V H l a w d n y),h∈Q∧h≠0∧P i h:=by
 let W:=fun r=>aKz E z (axa V H l a w d n r)
 have hw:Antitone W:=fun _ _ h=>aLn h
 have hle (r:ℕ):W r≤Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact hQ h hh.1
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,ad3⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(integrate hfin hw hi hpath hc).2.trans ad3
 rw[Nat.Ico_zero_eq_range] at hsum
 have h₀:∀h∈axa V H l a w d n o.z,Polynomial.C H∣h:=by
  intro h hh
  apply aLq hz
  by_contra he
  exact hbad t _ ht _ (aKv hh) (hQ _ hh.1) he (hend _ (hQ _ hh.1) he)
 refine hp.not_ge (aKK hz hv (aav:=fun r=>finrank E (W r)) ?_ h₀ hsum)
 intro r _ m f hf hi
 have hf₀:=hfin r
 have hs:Submodule.span E (Set.range fun j=>z (f j))≤W r:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact aKv (hf i)
 have hr:=Submodule.finrank_mono hs
 rwa[finrank_span_eq_card hi,Fintype.card_fin] at hr
end aaa.aab.ai9
end
section
/-! Rank arithmetic and archive interpolation for the three linear paths. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.ai6
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:aiH}{row:ai8}
def initial(a w b u l:ℕ):=(l+1)*(aiJ a w-aiJ (a-b) (w-u))
def last(d w:ℕ):=if d=4 then 2*w/3 else w
def limit(d a w b u l k:ℕ):=
 if d=4 then agP.left a w b u 2 1 l k
 else if d=6 then fQp.left a w b u l k
 else fQp.fQv a w b u l k
def test(o:aiH)(row:ai8)(d b u a w l e p:ℕ):Bool:=
 decide (0<e∧b*a<2130706433∧l<4000000) &&
 ai9.test o (ai8.aaX row b u a w l e p)
  (limit d a w b u l) (initial a w b u l) l (last d w)
def ajh(d:ℕ)(H:MvPolynomial Coord E):Prop:=
 d=3∨(d=4∧width H≤4)∨(d=6∧4<width H)
theorem ajb[CharP Φ 2130706433]
  (hp:principal φ P₀)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 P₀)≠0)
  (hd:aeO φ P₀ d₀ δ₀)(hv:P₀.totalDegree<2130706433)
  (hc:P₀.totalDegree*a<2130706433)(ht:fQq.width P₀=3)(hf:ajh d P₀)
  (hr:h∈afq φ l a w (w+1))(hh:h≠0):agQ E δ₀ h (last d w):=by
 unfold last
 split
 · rename_i he
   have hq:width P₀≤4:=by unfold ajh at hf;omega
   have hi:=fQp.fQu
    (show pderiv 3 P₀≠0 from fun h=>hn (by rw[h,map_zero])) ht hq
   exact agP.ae8 hp hφ hn hd hv hc (single φ δ₀) (by rw[hi];omega) hh
    (fQp.fQr hr)
 exact fQp.fQw hp hφ hn hd hv hc ht hh (fQp.fQs hr)
theorem rank[Infinite E][CharP Φ 2130706433]
  (hp:principal φ P₀)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 P₀)≠0)
  (hd:aeO φ P₀ d₀ δ₀)(hv:P₀.totalDegree<2130706433)
  (hc:P₀.totalDegree*a<2130706433)(ht:fQq.width P₀=3)(hf:ajh d P₀)
  (hh:P₀≠0)(hb:P₀.totalDegree≤a)(hu:idx P₀≤w)
  (ha:w≤a)(hr:w-idx P₀≤a-P₀.totalDegree)
  (hl:l<2130706433)(hi:0< i)
  (hs:V≤afq φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬agQ E δ₀ P i):
  finrank E V≤limit d a w P₀.totalDegree (idx P₀) l i:=by
 rcases hf with rfl|⟨rfl,hq⟩|⟨rfl,hq⟩
 · exact fQp.fQx hi hl hp hφ hn hd hv hc ht hh hb hu ha hr hs hbad
 · exact fQp.fQt hi hl hp hφ hn hd hv hc ht hq hh hb hu ha hr hs hbad
 exact fQp.arf hi hl hp hφ hn hd hv hc ht hq hh hb hu ha hr hs hbad
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:ahI k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:ahJ k →ₗ[k] ahJ k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)(ht:fQq.width (toE H)=3)
  (hfit:ajh d (toE H))(hcheck:test o row d H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,ai8.aaX row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=ajm hh hD hM.aaS hM.small hM.aaR hp hf hc hM.ajs hM.whole hM.extra
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.ajs.size
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.ajs.width
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hM.small
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 refine ai9.sieve (Q:=afq φ l a w (w+1)) (P:=fun i h=>agQ E δ₀ h i)
  (ajw hφ hh) ajl (fun P hP=>ahQ φ (ajv (ajl hP)))
  ?_ hcheck ?_ (fun _=>ajb hφ hr hn hd hv hsm ht hfit) h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ hM.aaS h₄,ajn,ajo]
   exact le_rfl
 intro i y hnode S hs hbad
 have hi:0< i:=by
  exact ai8.aju hnode
 have hx:=rank hφ hr hn hd hv hsm ht hfit hne h₂ h₃ hM.aaS h₄ (hl.trans (by decide)) hi hs hbad
 rwa[ajn,ajo] at hx
end aaa.aap.ai6
end
section
/-! Rank limits for the standard and (1,2) cuts. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.ai5
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d q r k:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:aiH}{row:ai8}
def ajf(lo:ℕ)(f:ℕ→ℕ):ℕ→ℕ
 | 0=>f lo
 | n+1=>max (ajf lo f n) (f (lo+n+1))
theorem ajg{f:ℕ→ℕ}(hn:i≤j)(hh:j≤q):f j≤ajf i f (q-i):=by
 have h (n:ℕ) (hij:j≤ i+n):f j≤ajf i f n:=by
  induction n with
  | zero=>rw[show j=i by omega,ajf]
  | succ n ih=>
   rw[ajf]
   rcases le_or_gt j (i+n) with h'|h'
   · exact le_max_of_le_left (ih h')
   exact le_max_of_le_right (le_of_eq (congrArg f (by omega)))
 exact h _ (by omega)
def stop(w u q r k:ℕ):=min (w-u) ((6*r*(k+1)-1)/q)
def cut(a w b u q r k:ℕ):=
 let n:=stop w u q r k
 if q<n then aje a w n-aje (a-b) (w-u) (n-q) else 0
def due(a w b u q r l k:ℕ):=
 (l-k)*(aiJ a w-aiJ (a-b) (w-u)-cut a w b u q r k)
def many(d u w k:ℕ):=if 6<d∧u*w<d*(k+1) then 2 else 1
def limit(d q c a w b u l k:ℕ):=
 let x:=many d u w k
 min (ajf 6 (fun j=>due a w b u j x l k) (q-6))
   (ajf 4 (fun j=>agP.left a w b u j x l k) (c-4))
def last(d q u w:ℕ):=
 if 6<d then max (q*w/12) (min (q*w/6) (u*w/d)) else q*w/6
def test(o:aiH)(row:ai8)(d c b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 ai9.test o (ai8.aaX row b u a w l e p)
  (limit d row.q c a w b u l) (ai6.initial a w b u l) l (last d row.q u w)
theorem ajc(d q u w:ℕ):
  q*w<6*many d u w (last d q u w)*(last d q u w+1):=by
 by_cases hd:6<d
 · rw[last,if_pos hd,many]
   split
   · omega
   · rename_i h
     have hi:max (q*w/12) (min (q*w/6) (u*w/d))+1≤u*w/d:=
      (Nat.le_div_iff_mul_le (by omega:0<d)).mpr (by rw[mul_comm];omega)
     omega
 rw[last,if_neg hd,many,if_neg (fun h=>hd h.1)]
 omega
theorem positive(d u w k:ℕ):0<many d u w k:=by unfold many;split<;>decide
theorem aja(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree):
  cut a w H.totalDegree (idx H) (width H) r k ≤
   finrank E (ahc φ a w (stop w (idx H) (width H) r k+1)):=by
 unfold cut
 dsimp only
 split
 · rename_i hq
   have hle:stop w (idx H) (width H) r k≤w-idx H:=min_le_left ..
   have h:=ah4 hp hh hb hu (stop w (idx H) (width H) r k+1)
   rw[show stop w (idx H) (width H) r k+1-width H =
      stop w (idx H) (width H) r k-width H+1 by omega,
     aic ha (by omega) (by omega),aic hw (by omega) (by omega)] at h
   omega
 exact Nat.zero_le _
theorem ajd[Infinite E][CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤afq φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤due a w H.totalDegree (idx H) (width H) r l k:=by
 have hle:stop w (idx H) (width H) r k≤w:=(min_le_left ..).trans (Nat.sub_le ..)
 have hs:width H*stop w (idx H) (width H) r k<6*r*(k+1):=by
  have h:=Nat.mul_le_mul_left (width H)
   (show stop w (idx H) (width H) r k≤(6*r*(k+1)-1)/width H from min_le_right ..)
  have h':=h.trans (Nat.mul_div_le _ _)
  have:0<6*r*(k+1):=by positivity
  omega
 refine(ai7.agv hk hl hp hφ hn hle hs hv hwit).trans ?_
 rw[due,agP.aiM hp hh hb hu ha hw]
 exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (aja hp hh hb hu ha hw) _)
theorem dual[Infinite E][CharP Φ p](hk:0<k)(hl:l<p)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤afq φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ (many d (idx H) w k) k P)
  (hq:6≤width H)(hQ:width H≤q)(hc:4≤agP.width H)(hC:agP.width H≤c):
  finrank E V≤limit d q c a w H.totalDegree (idx H) l k:=by
 unfold limit
 have hr:=positive d (idx H) w k
 refine le_min ?_ ?_
 · exact(ajd hk hl hr hp hφ hn hh hb hu ha hw hv hwit).trans (ajg (f:=fun j=>due a w H.totalDegree (idx H) j (many d (idx H) w k) l k) hq hQ)
 exact(ai7.angle hk hl hr hp hφ hn hh hb hu ha hw hv hwit).trans (ajg (f:=fun j=>agP.left a w H.totalDegree (idx H) j (many d (idx H) w k) l k) hc hC)
theorem ajb(hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hQ:width H≤q)(hr:h∈afq φ l a w (w+1))(hh:h≠0):
  ¬Witness φ (many d u w (last d q u w)) (last d q u w) h:=by
 rintro ⟨f,hf,hd,i,hx,v,hi⟩
 have hc:Plane.Cut φ 2 aab.scale (aab.width H):=
  ag4 (by decide) (by decide) (by decide) (agS.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.ahg hφ (ag6 hφ hh hf (ag3 hr) i) (ahd hx hi)
 change many _ _ _ _*agW h f*(2*3)≤_ at hw
 apply(ajc d q u w).not_ge
 exact(Nat.mul_le_mul_left _ hd).trans
  ((le_of_eq (by ring)).trans (hw.trans (Nat.mul_le_mul_right w hQ)))
end aaa.aap.ai5
end
section
/-! Connecting the ordinary and angle rank limits to archive interpolation. -/
set_option backward.isDefEq.respectTransparency false
namespace aaa.aap.ai5
open Finset Module Biv adI aae Plane abm aaf Gauge MvPolynomial abk.Geometry abk.agR
open aab Raw ai7
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:aiH}{row:ai8}
/-- Only large k in a plan with d>6 need any additional witness. -/
def ajk(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ₀:Derivation ℤ Φ Φ)(b u d:ℕ):=
 ∀{a w l i:ℕ} {h:Polynomial Φ},0< i→12*b*a<2130706433→l<4000000 →
  u*w<d*(i+1)→h∈afq φ l a w (w+1)→h≠0→ ¬agQ E δ₀ h i →
  Witness φ 2 i h
structure ajh(φ:MvPolynomial Coord E →ₐ[E] Φ) (P₀:MvPolynomial Coord E)
  (δ₀:Derivation ℤ Φ Φ)(q c d:ℕ):Prop where
 low:6≤width P₀
 high:width P₀≤q
 lower:4≤agP.width P₀
 upper:agP.width P₀≤c
 extra:6<d→ajk φ δ₀ P₀.totalDegree (idx P₀) d
variable{q:ℕ}
theorem ajh.ajt(hd:P₀.degreeOf 3=2)(hq:width P₀≤q)
  (hc:agP.width P₀≤c)
  (he:6<d→ajk φ δ₀ P₀.totalDegree (idx P₀) d):
  ajh φ P₀ δ₀ q c d:=by
 obtain⟨hw,hb⟩:=agP.aiP hd
 exact⟨by omega,hq,hw,hc,he⟩
theorem ajh.short(hd:P₀.degreeOf 3=2)(hq:width P₀≤q)(hc:agP.width P₀≤c):
  ajh φ P₀ δ₀ q c 6:=ajh.ajt hd hq hc (fun h=>by omega)
theorem ajh.regular(hd:P₀.degreeOf 3=2)(hq:width P₀≤q)
  (hn:∀ν∈P₀.support,ν 3=2→ν 2=0)
  (he:6<d→ajk φ δ₀ P₀.totalDegree (idx P₀) d):
  ajh φ P₀ δ₀ q (max 4 ((q+1)/2)) d:=
 ajh.ajt hd hq ((agP.aiQ hd hn).2.trans (by omega)) he
theorem ajq[Infinite E][CharP Φ 2130706433]
  (hφ:principal φ P₀)(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 P₀)≠0)(hd:aeO φ P₀ d₀ δ₀)
  (hv:P₀.totalDegree<2130706433)(hfit:ajh φ P₀ δ₀ q c d)
  (hi:0< i)(hc:12*P₀.totalDegree*a<2130706433)(hl:l<4000000)
  (h₀:h∈afq φ l a w (w+1))(hne:h≠0)(hbad:¬agQ E δ₀ h i):
  Witness φ (many d (idx P₀) w i) i h:=by
 unfold many
 split
 · rename_i he
   exact hfit.extra he.1 hi hc hl he.2 h₀ hne hbad
 rw[mul_assoc] at hc
 exact ai7.witness hφ hr hn hd hv (by omega) (single φ δ₀) hne h₀ hbad
theorem ajx[Infinite E][CharP Φ 2130706433]
  (hφ:principal φ P₀)(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 P₀)≠0)(hd:aeO φ P₀ d₀ δ₀)
  (hv:P₀.totalDegree<2130706433)(hm:Plane.Multiplicity φ δ₀ 2):
  ajk φ δ₀ P₀.totalDegree (idx P₀) d:=by
 intro a w l i h _ hc _ _ h₀ hne hbad
 rw[mul_assoc] at hc
 exact ai7.witness hφ hr hn hd hv (by omega) hm hne h₀ hbad
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:ahI k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:ahJ k →ₗ[k] ahJ k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:aeO φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hfit:ajh φ (toE H) δ₀ row.q c d)(hcheck:test o row d c H.totalDegree (Raw.index H) a w l e p=true)
  (hM:aji H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,ai8.aaX row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈afq φ l a w (w+1)∧h≠0∧agQ E δ₀ h i:=by
 have h₁:=ajm hh hD hM.aaS hM.small hM.aaR hp hf hc hM.ajs hM.whole hM.extra
 have hne:(toE H)≠0:=ajp hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(ajn _).le.trans hM.ajs.size
 have h₃:idx (toE H)≤w:=(ajo _).le.trans hM.ajs.width
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[ajn,ajo];exact hM.small
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[ajn]
 have htest:ai8.aaX row H.totalDegree (Raw.index H) a w l e p
   (last d row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[ai9.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<last d row.q (Raw.index H) w:=by
  exact ai8.aju htest
 refine ai9.sieve (Q:=afq φ l a w (w+1)) (P:=fun i h=>agQ E δ₀ h i)
  (ajw hφ hh) ajl (fun P hP=>ahQ φ (ajv (ajl hP)))
  ?_ hcheck ?_ ?_ h₁
 · rw[afq,ahO,agP.aiM hφ hne h₂ h₃ hM.aaS h₄,ajn,ajo]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    exact ai8.aju hnode
   have hx:=dual hi (hl.trans (by decide:4000000<2130706433)) hφ hr hn hne h₂ h₃
    hM.aaS h₄ hs (fun v hv' hz=>ajq hφ hr hn hd hv hfit hi hsm hl (hs hv') hz (hbad v hv' hz))
    hfit.low hfit.high hfit.lower hfit.upper
   rwa[ajn,ajo] at hx
 intro h h₀ hz
 by_contra hbad
 have hh:=ajq hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[ajo] at hh
 exact ajb hφ hr hn hfit.high h₀ hz hh
end aaa.aap.ai5
end
end
