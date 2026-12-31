import ProximityPrize.SubmissionLower.SurfaceSection
import ProximityPrize.SubmissionLower.SurfaceSmall
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- SweepWindow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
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
theorem sweep_joint_degree(hd:dim I=2)(hr:Prime R)
  (hm:R∈I)(hf:H∉Ideal.span {R})(hg:H∈I):
  affineDegree I≤(R.totalDegree:ℚ)*H.totalDegree:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have hi':dim (Ideal.span {R})=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have h₁:dim (Ideal.span {R}⊔Ideal.span {H})≤2:=
  (cut_drop hi hf).trans_eq (by rw[hi'])
 have h₂:Ideal.span {R}⊔Ideal.span {H}≤I:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
   ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have h₃:=(coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
  (coeff_principal hi hi' hf (show(ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
 rw[←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
 norm_num[Nat.factorial] at h₃ ⊢
 linarith only[h₃]
theorem section_tight{R:MvPolynomial (Fin 3) E}{n c:ℕ}(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/100):
  99*c*(n:ℚ)^2/200≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(100:ℚ)*c≤n:=by exact_mod_cast (show 100*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
   rw[choose3]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-100*c:=by linarith
 have hn:=Nat.cast_nonneg (α:=ℚ) n
 linarith only[he,mul_nonneg (mul_nonneg h₀ hn) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
def SpanFits(v r:ℕ)(a b:ℚ):Prop:=
  (181≤v∧77250≤r∧b≤13180*a) ∨
  (175≤v∧77330≤r∧b≤12780*a) ∨
  (165≤v∧77540≤r∧b≤11720*a) ∨
  (97≤v∧79570≤r∧b≤6870*a) ∨
  (55≤v∧77750≤r∧b≤3940*a) ∨
  (25≤v∧90320≤r∧b≤2100*a)
theorem sweep_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1982000)(hm:a≤247*m)
  (hb:40000≤b)(hx:SpanFits v r a b):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 have hmin:77250≤r:=by rcases hx with h|h|h|h|h|h<;>omega
 by_cases hhi:800*a≤b
 · rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
   · by_cases hmid:9700*a≤b
     · refine⟨6908000,min m 69080,76340,720,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
       · push_cast;linarith
       right
       refine⟨by omega,?_⟩
       rcases le_total m 69080 with h|h
       · rw[min_eq_left h];push_cast;linarith
       rw[min_eq_right h];push_cast;linarith
     refine⟨5100000,min m 51000,58500,6400,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 51000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · by_cases hmid:9700*a≤b
     · refine⟨6690000,min m 66900,76470,700,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
       · push_cast;linarith
       right
       refine⟨by omega,?_⟩
       rcases le_total m 66900 with h|h
       · rw[min_eq_left h];push_cast;linarith
       rw[min_eq_right h];push_cast;linarith
     refine⟨5100000,min m 51000,58500,6400,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 51000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · by_cases hmid:2300*a≤b
     · refine⟨6140000,min m 61400,74500,2700,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
       · push_cast;linarith
       right
       refine⟨by omega,?_⟩
       rcases le_total m 61400 with h|h
       · rw[min_eq_left h];push_cast;linarith
       rw[min_eq_right h];push_cast;linarith
     refine⟨1440000,min m 14400,17500,1801,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 14400 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · refine⟨3600000,min m 36000,74230,4501,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 36000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · refine⟨2065000,min m 20650,75100,2585,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 20650 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · refine⟨1100000,min m 11000,88000,1380,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 11000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
 let t:=min 160000 ⌊9000*b/a⌋₊
 have ht:t≤160000:=min_le_left _ _
 have hta:(t:ℚ)*a≤9000*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:181≤(t:ℚ):=by
  have hh:(181:ℚ)≤9000*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:181≤160000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 160000 ⌊9000*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=160000:=by rw[show t=160000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (9000*b/a))
  rw[show ⌊9000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,r-37000,37000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
 · rcases hx with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
   · exact le_trans (by omega:2*(4*t)≤39990*181) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤40060*175) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤40360*165) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤42400*97) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤40750*55) (Nat.mul_le_mul (by omega) h₁)
   exact le_trans (by omega:2*(4*t)≤52800*25) (Nat.mul_le_mul (by omega) h₁)
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]
theorem tangent_wide[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤247)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1982000)
  (hz:40000≤affineDegree P)(hx:SpanFits v r (affineDegree I) (affineDegree P))
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤247*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  sweep_window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end
section
-- SweepSmall
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
theorem tangent_lower [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:25≤ s) (hv:25≤v) (hf:77250≤r) (hl:l≤r)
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
   have hd:=h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
end
