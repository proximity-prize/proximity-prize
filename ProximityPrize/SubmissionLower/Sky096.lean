import ProximityPrize.SubmissionLower.SkyPackedRows
import ProximityPrize.SubmissionLower.North050
import ProximityPrize.SubmissionLower.RevisedNorth046
import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.LegacyPart214
import ProximityPrize.SubmissionLower.Sky022
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasClock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo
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
def start:ℚ:=val 250000
def middle:ℚ:=val 820000
def stopAt:ℚ:=val 5310000
structure Schedule(p:Parameters) (c:Phase) (E:ℚ):Prop where
 minimum:val 12238600≤val p.mass
 first:val 5698460≤val p.gap
 high:E≤Dual.E₁
 price:c.L≤72936
 frame:Dual.Frame c E
 cap:∀{x:ℚ} {rows:Layers (val p.mass)},Pressure rows start (val p.gap) Dual.gap x→x≤(8477/200)
theorem Survey.bottom (ss : Survey N G C E p tab) : val p.mass ≤ age N C ⊥ := by
  have hh : tab.Width (strip 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.layer i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.vanish ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show liftSystem Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [liftSystem]]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem low_dim(hp:P.IsPrime)(hn:P≠ ⊥):dim P≤4:=by
 have ht:=dim_strict (inferInstance:(⊥ : Ideal R).IsPrime) (bot_lt_iff_ne_bot.mpr hn) hp.ne_top
 rw[dim_zero_ideal,Fintype.card_fin] at ht
 omega
theorem under_top(hp:P.IsPrime)(hd:dim P≤4):
  ∃j,j≤N.T∧(∀J:Ideal R,J.IsPrime→J<P→j≤N.top J) ∧
  ∃J:Ideal R,J.IsPrime∧J<P∧j=N.top J:=by
 have hb: ⊥ < P:=bot_lt_iff_ne_bot.mpr (by
  intro he;rw[he,dim_zero_ideal,Fintype.card_fin] at hd;omega)
 have hs:∃j, ∃J:Ideal R,J.IsPrime∧J<P∧j=N.top J:=
  ⟨_,⊥,inferInstance,hb,rfl⟩
 obtain⟨J,hj,hj',he⟩:=Nat.find_spec hs
 exact⟨Nat.find hs,he.trans_le (N.top_le _),fun M hm hl=>Nat.find_min' hs ⟨M,hm,hl,rfl⟩,
  J,hj,hj',he⟩
theorem Survey.deep(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hu:P.IsPrime)(hj:P<J):τ≤age N C P:=by
 by_cases hb:P= ⊥
 · rw[hb]
   exact hm.trans ((Dual.val_le.mpr (by decide:5310000≤12238600)).trans (sd.minimum.trans ss.bottom))
 have h₀:=low_dim hu hb
 have h₁:=dim_strict hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤ start+(τ-start)) (hl.2.2.1 P hu hj he)
 apply le_trans _ (hl.2.1 P hu hj he)
 exact hm.trans (le_trans (show stopAt≤ start+val 5698460 by
  norm_num[stopAt,start,Dual.val,Dual.unit,Certificate.rat]) (add_le_add_right sd.first _))
theorem Survey.reading(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle<τ):Reading J (cartDegree E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.deep sd hp hl hm hM hlt
 have hb:τ-start≤((j-N.top J:ℕ):ℚ)/unitC C:=
  division_gap ss.scale.fac ha (show age N C J≤ start from hl.1)
 have hu:0<τ-start:=sub_pos.mpr (lt_trans (show start< middle by norm_num[start,middle,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤cartDegree E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:stopAt<1:=by norm_num[stopAt,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤ start:=Dual.val_nn _
  linarith only[hm,hh,hz,ss.scale.large]
 apply hp.reading ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,Atlas71.Physical.factor]
  ring
 rw[heq,cartDegree,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.large
 change (E+2)*unitC C*(τ-start)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end Iris71.Geo
end
/- IrisCurveGrid -/
section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{D E:Type} [Field D][Field E][Algebra D E]
variable{d w:ℕ}{F:D[X][Y]}
def columns(α β:E)(d w:ℕ)(i: ↥(shape d w)):E:=α^i.val.2*β^i.val.1
theorem eval_columns(α β:E)(c: ↥(shape d w)→D):
  evalGrid D α β d w c= ∑j,c j•columns α β d w j:=by
 change aevalAeval α β (∑j,monomial j.val.1 (monomial j.val.2 (c j)))=_
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
 simp[columns,Algebra.smul_def,mul_assoc]
theorem span_columns(D:Type)[Field D][Algebra D E](α β:E)(d w:ℕ):
  span D (Set.range (columns α β d w))=(evalGrid D α β d w).range:=by
 classical
 apply le_antisymm
 · apply span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact⟨Pi.single i 1,by rw[eval_columns];simp[Pi.single_apply]⟩
 · rintro _ ⟨c,rfl⟩
   rw[eval_columns]
   exact Submodule.sum_mem _ (fun i _=>smul_mem _ _ (subset_span (Set.mem_range_self _)))
theorem Grid.has_coeff(h:Iris71.Rect.Grid F d w)(hF:F≠0):
  ∃i,sample d w 0 0 F i≠0:=by
 by_contra! ht
 exact hF (h.read_zero (funext ht))
theorem Grid.relation(h:Iris71.Rect.Grid F d w)(α β:E):
  ∑j,sample d w 0 0 F j•columns α β d w j=aevalAeval α β F:=by
 rw[←eval_columns]
 exact congrArg (aevalAeval α β) h.rebuild
end Iris71.Rect
end
namespace Iris71.Height
/- IrisCurveRows -/
section
open Module Submodule Polynomial
variable{D E L ι:Type} [Field D][Field E][Field L][Fintype ι]
variable[Algebra D E][Algebra D L][Module.Finite D E][Algebra.IsSeparable D E]
variable{v:ι→E}
theorem span_rows(L:Type)[Field L][Algebra D L][Module.Finite D L]
  [IsNormalClosure D E L](hv:LinearIndependent D v):
  span L (Set.range (fun f:E →ₐ[D] L=>fun i=>f (v i)))= ⊤ := by
 classical
 have ht:span L (Set.range (AlgHom.toLinearMap:(E →ₐ[D] L)→E →ₗ[D] L))= ⊤ := by
  apply(linearIndependent_algHom_toLinearMap D E L).span_eq_top_of_card_eq_finrank'
  rw[Module.finrank_linearMap_self,AlgHom.card_of_splits D E L (fun x=>IsNormalClosure.splits x)]
 let p:(E →ₗ[D] L) →ₗ[L] (ι→ L):=
  { toFun:=fun f i=>f (v i)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
 have hs:Function.Surjective p:=by
  intro w
  let b:=Basis.span hv
  obtain⟨g,hg⟩:=(b.constr D w).exists_extend
  refine⟨g,?_⟩
  funext i
  have hh:=DFunLike.congr_fun hg (b i)
  rw[Basis.constr_basis,LinearMap.comp_apply] at hh
  change g (v i)=w i
  simpa only[Submodule.subtype_apply,b,Basis.coe_span_apply] using hh
 have hmap:=congrArg (Submodule.map p) ht
 rw[Submodule.map_span,←Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr hs] at hmap
 exact hmap
theorem conjugate_rows(L:Type)[Field L][Algebra D L][Module.Finite D L]
  [IsNormalClosure D E L][DecidableEq ι](hv:LinearIndependent D v):
  ∃f:ι→E →ₐ[D] L,(Matrix.of fun i j=>f i (v j)).det≠0:=by
 classical
 let U:=Set.range (fun f:E →ₐ[D] L=>fun i=>f (v i))
 have hU:finrank L (span L U)=Fintype.card ι:=by
  rw[show span L U= ⊤ from span_rows L hv,finrank_top,Module.finrank_pi]
 obtain⟨u,hu,_,hi⟩:=exists_fun_fin_finrank_span_eq L U
 choose f hf using hu
 let e:=Fintype.equivFinOfCardEq hU.symm
 refine⟨f ∘ e,?_⟩
 apply IsUnit.ne_zero
 rw[←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_row_iff_isUnit]
 have he:(Matrix.of fun i j=>(f ∘ e) i (v j)).row=u ∘ e:=
  funext fun i=>hf (e i)
 rw[he]
 exact hi.comp e e.injective
theorem with_normal(D E:Type)[Field D][Field E][Algebra D E][Module.Finite D E]
  {Q:Prop}(h:∀(L:Type)[Field L][Algebra D L][Module.Finite D L]
    [IsNormalClosure D E L],Q):Q:=by
 let L:=AlgebraicClosure D
 let:Nonempty (E →ₐ[D] L):=⟨IsAlgClosed.lift⟩
 exact h (IntermediateField.normalClosure D E L)
end
/- IrisCurveMinors -/
section
open Module Submodule Matrix
variable{k D E L ι:Type} [Field k][Field D][Field E][Field L]
variable[Fintype ι][DecidableEq ι][Algebra k E][Algebra k L]
variable[Algebra D E][Algebra D L]
variable{v:ι→E}{c:ι→D}{i:ι}
theorem delete_independent(hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1):
  LinearIndependent D (fun j:{j // j≠i}=>v j.val):=by
 rw[Fintype.sum_eq_add_sum_subtype_ne _ i,add_eq_zero_iff_eq_neg] at hz
 let W:=span D (Set.range (fun j:{j // j≠i}=>v j.val))
 have hm:∀j,v j∈W:=by
  intro j
  by_cases hj:j=i
  · subst j
    rw[←inv_smul_smul₀ hi (v i),hz]
    exact W.smul_mem _ (W.neg_mem (W.sum_mem fun l _=>W.smul_mem _
     (subset_span (Set.mem_range_self l))))
  exact subset_span ⟨⟨j,hj⟩,rfl⟩
 have he:W=span D (Set.range v):=by
  refine le_antisymm (span_mono ?_) (span_le.mpr fun _ ⟨j,h⟩=>h ▸ hm j)
  rintro _ ⟨j,rfl⟩
  exact⟨j.val,rfl⟩
 apply linearIndependent_iff_card_eq_finrank_span.mpr
 change Fintype.card {j // j≠i}=finrank D W
 rw[he,hr]
 exact(Fintype.card_subtype_compl (fun j=>j=i)).trans
  (congrArg _ (Fintype.card_subtype_eq i))
theorem cramer_mem{W:ι→ Submodule k L}{M:Matrix ι ι L}{u y:ι→ L}
  (hm:∀i j,M i j∈W i)(hy:∀i,y i∈W i)(hu:M *ᵥ u=y)(j:ι):
  M.det*u j∈ ∏i,W i:=by
 have hh:M.cramer y=M.det•u:=by
  rw[←hu,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
 change (M.det•u) j∈_
 rw[←hh,cramer_apply]
 apply det_mem
 intro i l
 by_cases hl:l=j
 · rw[hl,updateCol_self];exact hy i
 · rw[updateCol_ne hl];exact hm i l
variable[Algebra k D][IsScalarTower k D E][IsScalarTower k D L]
variable[Module.Finite D E][Module.Finite D L][Algebra.IsSeparable D E][IsNormalClosure D E L]
variable{A:Submodule k E}{d:ℕ}
theorem Growth.minors(L:Type)[Field L][Algebra k L][Algebra D L][IsScalarTower k D L]
  [Module.Finite D L][IsNormalClosure D E L]
  (g:Growth A d)(hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1)(hv:∀j,v j∈A):
  ∃(B:Submodule k L) (t:L),t≠0 ∧
   Growth B ((Fintype.card ι-1)*(d*(finrank D L/finrank D E))) ∧
   ∀j,t*algebraMap D L (c j)∈B:=by
 obtain⟨f,hf⟩:=conjugate_rows L (delete_independent hi hz hr)
 let M:=Matrix.of (fun u (j:{j // j≠i})=>f u (v j.val))
 let W:=fun u=>A.map ((f u).restrictScalars k).toLinearMap
 let y:=fun u=> -f u (v i)
 let e:=algebraMap D L (c i)
 have he:e≠0:=(map_ne_zero _).mpr hi
 have hw (u:{j // j≠i}) (j:ι):f u (v j)∈W u:=⟨_,hv j,rfl⟩
 have hm (u j:{j // j≠i}):M u j∈W u:=hw u _
 have hu:Fintype.card {j // j≠i}=Fintype.card ι-1:=
  (Fintype.card_subtype_compl (fun j=>j=i)).trans
   (congrArg _ (Fintype.card_subtype_eq i))
 refine⟨∏u,W u,M.det*e⁻¹,mul_ne_zero hf (inv_ne_zero he),?_,?_⟩
 · rw[←hu];exact g.conjugate_product f
 intro j
 by_cases hj:j=i
 · rw[hj,mul_assoc,show algebraMap D L (c i)=e from rfl,inv_mul_cancel₀ he,mul_one]
   exact det_mem hm
 let z:=fun j:{j // j≠i}=>e⁻¹*algebraMap D L (c j.val)
 have hz':M *ᵥ z=y:=by
  rw[Fintype.sum_eq_add_sum_subtype_ne _ i,add_comm,add_eq_zero_iff_eq_neg] at hz
  funext u
  have hh:=DFunLike.congr_arg (f u) hz
  rw[map_sum,map_neg,map_smul,Algebra.smul_def] at hh
  simp only[Algebra.smul_def,map_mul,AlgHom.commutes] at hh
  rw[mulVec,dotProduct]
  calc
   _=e⁻¹*∑l:{j // j≠i},algebraMap D L (c l.val)*f u (v l.val):=by
    rw[Finset.mul_sum];exact Finset.sum_congr rfl fun l _=>
     show f u (v l.val)*(e⁻¹*algebraMap D L (c l.val))=_ by ring
   _=y u:=by unfold e;rw[hh,mul_neg,inv_mul_cancel_left₀ he]
 rw[mul_assoc]
 exact cramer_mem hm (fun u=>(W u).neg_mem (hw _ _)) hz' ⟨j,hj⟩
end
section
open Module Submodule Polynomial Iris71.Descent
/- IrisCurveEstimate -/
section
variable{k D L ι:Type} [Field k][Field D][Field L][Fintype ι]
variable[Algebra k D][Algebra k L][Algebra D L][IsScalarTower k D L]
variable[Module.Finite D L]{x:D}{a:L}{A:Submodule k L}{d e:ℕ}{P:ι→k[X]}
theorem slope_bound(C n m:ℕ)(h:∀u:ℕ,(u+1)*n≤u*m+C):n≤ m:=by
 by_contra! hn
 have hh:=h (C+1)
 rw[Nat.succ_mul (C+1)] at hh
 have hm:=Nat.mul_le_mul_left (C+1) hn
 rw[Nat.mul_succ] at hm
 omega
theorem Growth.lower(g:Growth A e)(hx:Transcendental k x)
  (h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hb:∀j,(P j).natDegree≤d)(ha:a≠0)
  (hm:∀j,a*aeval (algebraMap D L x) (P j)∈A):
  d*finrank D L≤e:=by
 by_cases hp:d=0
 · simp[hp]
 let s:=algebraMap D L x
 let b:=Module.finBasis D L
 let V:=span k (Set.range b)
 have hv:V.FG:=fg_span (Set.finite_range b)
 have hh:Free k s V (finrank D L):=free_basis hx b.linearIndependent
  (fun i=>subset_span (Set.mem_range_self _))
 have hw:=(seg_fg k s d).mul hv
 obtain⟨C,hC⟩:=g.bound _ hw
 apply slope_bound C
 intro m
 let q:=(m+1)*d
 obtain⟨v,hv',hv₀⟩:=hh q
 have hl:span k (Set.range v)≤V*seg k s q:=span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hv₀ i
 have hm':span k {a^m}*(V*seg k s q)≤A^m*(seg k s d*V):=by
  rw[mul_comm V,←mul_assoc,←mul_assoc]
  exact mul_le.mpr fun _ hy _ hz=>
   mul_mem_mul (tuple_span h i hd (Nat.pos_of_ne_zero hp) hb hm m hy) hz
 let:=Module.Finite.iff_fg.mpr (hv.mul (seg_fg k s q))
 let:=Module.Finite.iff_fg.mpr ((g.finite.pow m).mul hw)
 have hu:=(finrank_mono hm').trans (hC m)
 rw[translate_rank (pow_ne_zero m ha)] at hu
 have hs:=(finrank_mono hl).trans hu
 rw[finrank_span_eq_card hv',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
 rw[←Nat.mul_assoc,Nat.mul_comm _ (finrank D L)]
 exact hs
end
/- IrisCurveDelta -/
section
variable{k D E ι:Type} [Field k][Field D][Field E][Fintype ι]
variable[Algebra k D][Algebra k E][Algebra D E][IsScalarTower k D E]
variable[Module.Finite D E][Algebra.IsSeparable D E]
variable{x:D}{d:ℕ}{A:Submodule k E}{c:ι→D}{v:ι→E}{i:ι}
theorem clear_ratio{δ m n d r:ℕ}(hp:0< m)(h:δ*m≤r*(d*(m/n))):
  δ*n≤r*d:=by
 apply Nat.le_of_mul_le_mul_right _ hp
 calc
  _=δ*m*n:=by ring
  _≤r*(d*(m/n))*n:=Nat.mul_le_mul_right _ h
  _=r*d*(m/n*n):=by ring
  _≤r*d*m:=Nat.mul_le_mul_left _ (Nat.div_mul_le_self m n)
theorem Growth.delta(g:Growth A d)(hx:Transcendental k x)(hf:Fractions k D x)
  (hi:c i≠0)(hz: ∑j,c j•v j=0)
  (hr:finrank D (span D (Set.range v))=Fintype.card ι-1)(hv:∀j,v j∈A):
  ∃(a:D) (Q:ι→k[X]) (δ:ℕ),a≠0 ∧
   (∀j,aeval x (Q j)=a*c j)∧(∀j,(Q j).natDegree≤δ) ∧
   δ*finrank D E≤(Fintype.card ι-1)*d:=by
 classical
 obtain⟨a,Q,ha,hp,hQ⟩:=primitive_tuple hx hf hi
 obtain⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ (fun j=>(Q j).natDegree)
  ⟨i,Finset.mem_univ _⟩
 have hb (l:ι):(Q l).natDegree≤(Q j).natDegree:=hj l (Finset.mem_univ _)
 refine⟨a,Q,_,ha,hQ,hb,?_⟩
 apply with_normal D E
 intro L _ _ _ _
 let:Algebra k L:=((algebraMap D L).comp (algebraMap k D)).toAlgebra
 let:IsScalarTower k D L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 obtain⟨B,t,ht,g',hB⟩:=g.minors L hi hz hr hv
 apply clear_ratio (m:=finrank D L) finrank_pos
 apply g'.lower hx hp j rfl hb (a:=t*(algebraMap D L a)⁻¹)
  (mul_ne_zero ht (inv_ne_zero ((map_ne_zero (algebraMap D L)).mpr ha)))
 intro l
 let e:=IsScalarTower.toAlgHom k D L
 change t*(e a)⁻¹*aeval (e x) (Q l)∈B
 rw[aeval_algHom_apply,hQ,map_mul,mul_assoc,inv_mul_cancel_left₀ ((map_ne_zero e).mpr ha)]
 exact hB l
end
end
/- IrisCurveSupport -/
section
open Module Submodule Polynomial Iris71.Descent Iris71.Rect
open scoped Polynomial.Bivariate
variable{k D E:Type} [Field k][Field D][Field E][Algebra D E][Module.Finite D E]
theorem finite_separable{p:ℕ} [CharP D p](hp:finrank D E<p):Algebra.IsSeparable D E:=by
 constructor
 intro y
 have hi:=IsIntegral.of_finite D y
 apply(separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
 intro hz
 let f:=minpoly D y
 have hn:0<f.natDegree:=minpoly.natDegree_pos hi
 have h₀:=congrArg (fun g:D[X]=>g.coeff (f.natDegree-1)) hz
 change (derivative f).coeff _=(0:D[X]).coeff _ at h₀
 rw[coeff_derivative,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,←leadingCoeff,
  (show f.Monic from minpoly.monic hi),one_mul,coeff_zero] at h₀
 exact((minpoly.natDegree_le y).trans_lt hp).not_ge
  (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff D p _).mp h₀))
variable[Algebra k D][Algebra k E][IsScalarTower k D E]
variable{x:D}{d w m:ℕ}{A:Submodule k E}{α β:E}{F:D[X][Y]}
theorem Growth.equation[Algebra.IsSeparable D E]
  (g:Growth A m)(hx:Transcendental k x)(hf:Fractions k D x)
  (hF:F≠0)(hg:Iris71.Rect.Grid F d w)(hz:aevalAeval α β F=0)
  (hr:finrank D (evalGrid D α β d w).range=d*w+d+w)
  (hv:∀j,columns α β d w j∈A):
  ∃(a:D) (Q: ↥(shape d w)→k[X]) (δ:ℕ),a≠0 ∧
   (∀j,aeval x (Q j)=a*sample d w 0 0 F j)∧(∀j,(Q j).natDegree≤δ) ∧
   δ*finrank D E≤(d*w+d+w)*m:=by
 obtain⟨i,hi⟩:=hg.has_coeff hF
 have h₁:Fintype.card ↥(shape d w)-1=d*w+d+w:=by
  rw[Fintype.card_coe,shape_card,show(w+1)*(d+1)=d*w+d+w+1 by ring,Nat.add_sub_cancel]
 rw[←span_columns,←h₁] at hr
 rw[←h₁]
 exact g.delta hx hf hi ((hg.relation α β).trans hz) hr hv
end
end Iris71.Height
/- IrisPair -/
section
namespace Iris71.Pair
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable{α β:E}{x y:F}{e:F →ₐ[k] E}
theorem via(k:Type)[Field k][Algebra k E][Module.Finite k E](α β:E){Q:Prop}
  (h:∀(F:Type)[Field F][Algebra k F][Module.Finite k F](e:F →ₐ[k] E)(x y:F),
   e x=α→e y=β→ Algebra.adjoin k ({x,y}:Set F)= ⊤ → Q):Q:=by
 let F:=IntermediateField.adjoin k ({α,β}:Set E)
 let x:F:=⟨α,IntermediateField.subset_adjoin k _ (by simp)⟩
 let y:F:=⟨β,IntermediateField.subset_adjoin k _ (by simp)⟩
 let e:=F.val
 apply h F e x y rfl rfl
 apply top_unique
 intro z _
 have hz:e z∈Algebra.adjoin k ({α,β}:Set E):=by
  rw[←IntermediateField.adjoin_toSubalgebra]
  exact z.property
 have hmap:(Algebra.adjoin k ({x,y}:Set F)).map e=Algebra.adjoin k ({α,β}:Set E):=by
  rw[AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
  rfl
 rw[←hmap] at hz
 obtain⟨z',hz',he⟩:=hz
 exact(e.injective he) ▸ hz'
theorem eval_pair(e:F →ₐ[k] E)(x y:F)(p:k[X][Y]):
  e (aevalAeval x y p)=aevalAeval (e x) (e y) p:=by
 have hh:e.comp (aevalAeval x y)=aevalAeval (e x) (e y):=by
  ext<;>simp
 exact DFunLike.congr_fun hh p
theorem rect_spans(e:F →ₐ[k] E){a j:ℕ}(h:Rect.support k x y a j= ⊤):
  ∀z∈Algebra.adjoin k ({e x,e y}:Set E),z∈Rect.support k (e x) (e y) a j:=by
 have hle:Rect.support k x y a j≤(Rect.support k (e x) (e y) a j).comap e.toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨i,r,hi,hr,rfl⟩
  exact subset_span ⟨i,r,hi,hr,by simp⟩
 have ht:Algebra.adjoin k ({e x,e y}:Set E)≤e.range:=
  Algebra.adjoin_le (by simp[Set.insert_subset_iff,Set.singleton_subset_iff])
 intro z hz
 obtain⟨w,rfl⟩:=ht hz
 exact hle (show w∈Rect.support k x y a j by rw[h];trivial)
theorem plane_spans(e:F →ₐ[k] E){a j:ℕ}(h:Plane.support k x y a j= ⊤):
  ∀z∈Algebra.adjoin k ({e x,e y}:Set E),z∈Plane.support k (e x) (e y) a j:=by
 have hle:Plane.support k x y a j≤(Plane.support k (e x) (e y) a j).comap e.toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨i,r,hi,hr,rfl⟩
  exact subset_span ⟨i,r,hi,hr,by simp⟩
 have ht:Algebra.adjoin k ({e x,e y}:Set E)≤e.range:=
  Algebra.adjoin_le (by simp[Set.insert_subset_iff,Set.singleton_subset_iff])
 intro z hz
 obtain⟨w,rfl⟩:=ht hz
 exact hle (show w∈Plane.support k x y a j by rw[h];trivial)
theorem seed_degree{P:k[X][Y]}(hp:P≠0)(h:aevalAeval x y P=0)
  (hz:P.natDegree=0):
  (minpoly k x).natDegree≤Rect.horizontal P:=by
 have he:=eq_C_of_natDegree_eq_zero hz
 have hn:P.coeff 0≠0:=by
  intro ha
  exact hp (he.trans (by rw[ha,map_zero]))
 have ht:aeval x (P.coeff 0)=0:=by
  rw[he] at h
  simpa using h
 exact(natDegree_le_of_dvd (minpoly.dvd _ _ ht) hn).trans (Rect.horizontal_coeff _ _)
theorem value_degree{P:k[X][Y]}(hp:P≠0)(h:aevalAeval x y P=0)
  (hz:Rect.horizontal P=0):
  (minpoly k y).natDegree≤P.natDegree:=by
 have h':aevalAeval y x (Bivariate.swap P)=0:=by
  rw[Bivariate.aevalAeval_swap,h]
 simpa[Rect.horizontal,Bivariate.swap_swap_apply] using seed_degree (by simpa using hp) h' hz
end Iris71.Pair
end
end
end
/- IrisGeoTest -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
structure Marked(J:Ideal R) (G:Decoders) (w:K) (Γ:Finset K):Prop where
 prime:J.IsPrime
 size:dim J=1
 seed:Nonconstant J 3
 value:Nonconstant J 0
 reverse:Nonconstant J 4
 small:lineN J<p7000
 samples:On G w J Γ
 input:∃t h,Packet G w t h∧980≤h∧h≤5433∧Γ⊆t
theorem Marked.nonnegative(h:Marked J G w Γ):
  0≤lineH J∧0≤lineR J:=by
 constructor
 · exact div_nonneg (mixed_nonneg (l:=[«Y»])
    (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
 · exact mixed_nonneg (l:=[T]) (by simpa[ProperList] using (show Good T from box_good ..)) h.size.le
section Pair
variable{D F:Type} [Field D][Field F][Algebra D E][Algebra D F]{x y:F}{b:ℕ}
theorem rectangle_span(e:F →ₐ[D] E)(h:Rect.support D x y b 1000= ⊤):
  ∀p,aeval (R:=D) ![e y,e x,0] p∈space D ![e y,e x,0] (Rectangle 1000 b):=by
 have hl:Rect.support D (e x) (e y) b 1000≤ space D ![e y,e x,0] (Rectangle 1000 b):=by
  apply span_le.mpr
  rintro z ⟨i,j,hi,hj,rfl⟩
  apply subset_span
  exact⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp[Rectangle,hj,hi],
   by simp[Physical.value,mul_comm]⟩
 intro p
 apply hl
 apply Pair.rect_spans e h
 have hn:aeval ![e y,e x,0] p∈Algebra.adjoin D (Set.range ![e y,e x,0]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨p,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · exact zero_mem _
theorem nw4D(e:F →ₐ[D] E)(h:Rect.support D x y b 1158= ⊤):
  ∀p,aeval (R:=D) ![e y,e x,0] p∈space D ![e y,e x,0] (Rectangle 1158 b):=by
 have hl:Rect.support D (e x) (e y) b 1158≤ space D ![e y,e x,0] (Rectangle 1158 b):=by
  apply span_le.mpr
  rintro z ⟨i,j,hi,hj,rfl⟩
  apply subset_span
  exact⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp[Rectangle,hj,hi],
   by simp[Physical.value,mul_comm]⟩
 intro p
 apply hl
 apply Pair.rect_spans e h
 have hn:aeval ![e y,e x,0] p∈Algebra.adjoin D (Set.range ![e y,e x,0]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨p,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · exact zero_mem _
end Pair
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Marked.scalar_price(h:Marked J G w Γ)(hf:Fibre J f)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1001):
  (Γ.card:ℚ)≤8900*lineH J:=by
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 exact hf.scalar_price h.size.le h.value h.samples p hl hh hΓ h.small hs
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
theorem Marked.small_price(h:Marked J G w Γ)(hf:Fibre J f)
  (hy:e y=f (MvPolynomial.X 0))(hs:finrank (Generic 1) F≤1000):
  (Γ.card:ℚ)≤8900*lineH J:=by
 apply h.scalar_price hf
 rw[←hy,minpoly.algHom_eq _ e.injective]
 exact(minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked.rect_price(h:Marked J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hs:Rect.support (Generic 1) x y (Rect.breadth 9 (finrank (Generic 1) F) 1000) 1000= ⊤):
  let b:=Rect.breadth 9 (finrank (Generic 1) F) 1000
  (Γ.card:ℚ)≤8900/1000*(b*lineR J+1000*lineH J):=by
 intro b
 obtain⟨h₀,h₁⟩:=h.nonnegative
 have hb:0≤(b:ℚ)*lineR J:=mul_nonneg (Nat.cast_nonneg _) h₁
 by_cases he:b=0
 · have hn:=Census.test.cap (J:=1000) (by decide) (finrank (Generic 1) F)
   change _≤((b:ℚ)+2)*_ at hn
   rw[he] at hn
   have hh:(finrank (Generic 1) F:ℚ)≤1000:=by norm_num at hn;linarith only[hn]
   linarith only[h.small_price hf hy (by exact_mod_cast hh),hb]
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have hh':=rectangle_span e hs
 rw[hx,hy] at hh'
 have hh'':=hf.rectangle_price h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
  (Nat.pos_of_ne_zero he) hh'
 linarith only[hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
/- IrisGeoDelta -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
theorem generic_char(n:ℕ):CharP (Generic n) p7000:=by
 let g:=(algebraMap Ω (Generic n)).comp (algebraMap BaseField Ω)
 constructor
 intro m
 rw[←CharP.cast_eq_zero_iff BaseField p7000 m,←map_eq_zero_iff g g.injective,map_natCast]
theorem rectangular_mem(f:R →ₐ[Ω] E)(w:K)(a j:ℕ)(i: ↥(shape a j)):
  columns (conjugate f w) (f (MvPolynomial.X 0)) a j i ∈
   (T^a*U^j).map f.toLinearMap:=by
 obtain⟨ha,hj⟩:=mem_shape.mp i.property
 rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
 apply mul_mem_mul
 · have ht:(1:E)∈T.map f.toLinearMap:=⟨_,(box_good ..).1,map_one f⟩
   exact Atlas71.pow_inc ht ha ((T.map f.toLinearMap).pow_mem_pow (conjugate_mem f w) _)
 · have hu:(1:E)∈U.map f.toLinearMap:=⟨_,(varied_good _).1,map_one f⟩
   exact Atlas71.pow_inc hu hj ((U.map f.toLinearMap).pow_mem_pow (value_mem f) _)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.rect_growth(hf:Fibre J f)(hd:dim J≤1)(a j:ℕ):
  ∃m:ℕ,Growth ((T^a*U^j).map f.toLinearMap) m ∧
   (m:ℚ)≤a*lineR J+j*lineH J:=by
 let W:=T^a*U^j
 have ht:Good T:=box_good ..
 have hu:Good U:=varied_good _
 have hw:Good W:=(ht.pow a).mul (hu.pow j)
 have hh:mixed J [W]=((symbol J [W]).toNat:ℚ):=by
  have hh:=symbol_lower (l:=[W]) (I:=J) (by simpa[ProperList] using hw) hd
  unfold mixed
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
 refine⟨_,degree_growth hf.vanish hd hf.cover hw hh,?_⟩
 have hl:ProperList ([]:List System):=by simp[ProperList]
 rw[←hh,mixed_mul hl hd (ht.pow _) (hu.pow _),mixed_pow hl hd ht,mixed_pow hl hd hu]
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (value_le hd) (Nat.cast_nonneg _))
theorem Marked.delta(h:Marked J G w Γ)(hf:Fibre J f)
  {P:Polynomial (Polynomial (Generic 1))}{a j:ℕ}(hP:P≠0)
  (hg:Iris71.Rect.Grid P a j)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  (hr:finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
   a*j+a+j):
  ∃(t:Generic 1) (Q: ↥(shape a j)→ Polynomial Ω) (δ:ℕ),t≠0 ∧
   (∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample a j 0 0 P i) ∧
   (∀i,(Q i).natDegree≤δ) ∧
   (δ:ℚ)*finrank (Generic 1) E≤((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J):=by
 let:CharP (Generic 1) p7000:=generic_char 1
 have hn:=h.small
 rw[hf.degree] at hn
 let:Algebra.IsSeparable (Generic 1) E:=finite_separable (p:=p7000) (by exact_mod_cast hn)
 have hfrac:Descent.Fractions Ω (Generic 1) (parameter (label w)):=by
  exact fractions (E:=Generic 1) (label w)
 obtain⟨m,hm,hm'⟩:=hf.rect_growth h.size.le a j
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=hm.equation (trans (label w)) hfrac hP hg hz hr
  (rectangular_mem f w a j)
 refine⟨t,Q,δ,ht,hQ,hb,?_⟩
 exact le_trans (by exact_mod_cast hh)
  (mul_le_mul_of_nonneg_left hm' (show 0≤(a:ℚ)*j+a+j by positivity))
end Iris71.Geo
end
/- IrisCurveGraph -/
noncomputable section
namespace Iris71.Rect
set_option backward.isDefEq.respectTransparency false
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k D E:Type} [Field k][Field D][Field E][Algebra k D][Algebra k E]
variable{d w δ:ℕ}{F:D[X][Y]}{Q: ↥(shape d w)→k[X]}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem specialize_ne(h:Prime F)(hw:0<F.natDegree)(a:D):
  F.map (evalRingHom a)≠0:=by
 intro h₀
 have h₁:C (Polynomial.X-C a)∣F:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply dvd_iff_isRoot.mpr
  have hh:=congrArg (fun P:D[X]=>P.coeff j) h₀
  simpa only[IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using hh
 have hn:=h.irreducible.dvd_iff.mp h₁
 rcases hn with hu|ha
 · exact not_isUnit_X_sub_C a (isUnit_C.mp hu)
 have hh:=natDegree_le_of_dvd ha.dvd (show C (Polynomial.X-C a)≠0 by exact fun h=>X_sub_C_ne_zero a (C_eq_zero.mp h))
 rw[natDegree_C] at hh
 exact hw.not_ge hh
def specialize(p:ℕ)(Q: ↥(shape d w)→k[X]):k[X][Y]:=
 ∑i,monomial i.val.1 (Q i*(Polynomial.X^p)^i.val.2)
theorem specialize_grid(p:ℕ)(hb:∀i,(Q i).natDegree≤δ):
  Grid (specialize p Q) (p*d+δ) w:=by
 apply Grid.of_coeff
 intro i j hij
 unfold specialize
 rw[finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 rintro ⟨⟨b,a⟩,h⟩ _
 obtain⟨ha,hb'⟩:=mem_shape.mp h
 by_cases hj:j=b
 · subst b
   rw[coeff_monomial_same]
   apply coeff_eq_zero_of_natDegree_lt
   apply natDegree_mul_le.trans_lt
   rw[←pow_mul,natDegree_X_pow]
   have h₀:=hb ⟨⟨j,a⟩,h⟩
   have h₁:=Nat.mul_le_mul_left p ha
   change (Q ⟨⟨j,a⟩,h⟩).natDegree+p*a< i
   omega
 rw[coeff_monomial_of_ne _ hj,coeff_zero]
theorem specialize_ne_zero(p:ℕ){a x:D}(hg:Iris71.Rect.Grid F d w)(hF:Prime F)
  (hw:0<F.natDegree)(ha:a≠0)(hQ:∀j,aeval x (Q j)=a*sample d w 0 0 F j):
  specialize p Q≠0:=by
 have he:(specialize p Q).map (aeval x).toRingHom =
   C a*F.map (evalRingHom (x^p)):=by
  conv_rhs=>rw[←hg.rebuild]
  unfold specialize
  change _=C a*(∑j: ↥(shape d w),
   monomial j.val.1 (monomial j.val.2 (sample d w 0 0 F j))).map _
  rw[Polynomial.map_sum,Polynomial.map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw[map_monomial,map_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
   map_mul,hQ,map_pow,map_pow,aeval_X,coe_evalRingHom,eval_monomial,C_mul_monomial,mul_assoc]
 intro hz
 rw[hz,Polynomial.map_zero] at he
 exact mul_ne_zero (by simpa using ha) (specialize_ne hF hw _) he.symm
theorem specialize_eval(p:ℕ)(Q: ↥(shape d w)→k[X])(s y:E):
  aevalAeval s y (specialize p Q) =
   ∑i,aeval s (Q i)*((s^p)^i.val.2*y^i.val.1):=by
 unfold specialize
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial]
 simp[mul_assoc]
end Iris71.Rect
end
/- IrisGeoGraph -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Atlas71.Multi Koala73.Geometry Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Soft.Twist (σ)
open Rect MvPolynomial
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable{d u:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
def genericLaw(w:K)(Q: ↥(shape d u)→ Polynomial Ω):R:=
 ∑i,Polynomial.aeval (MvPolynomial.X 3+C (label w)) (Q i) *
  ((MvPolynomial.X 4+C (label (σ w)))^i.val.2*MvPolynomial.X 0^i.val.1)
theorem mappedLaw(f:R →ₐ[Ω] E)(w:K)(Q: ↥(shape d u)→ Polynomial Ω):
  f (genericLaw w Q) =
   ∑i,Polynomial.aeval (f (MvPolynomial.X 3)+algebraMap Ω E (label w)) (Q i) *
    columns (conjugate f w) (f (MvPolynomial.X 0)) d u i:=by
 rw[genericLaw,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[map_mul,map_mul,map_pow,map_pow,map_add,←Polynomial.aeval_algHom_apply,map_add]
 simp only[columns,conjugate,show ∀c,f (C c)=algebraMap Ω E c from fun _=>f.commutes _]
theorem sampleLaw(w z:K)(Q: ↥(shape d u)→ Polynomial Ω)(G:Decoders):
  aeval (point G w z) (genericLaw w Q) =
   Polynomial.aevalAeval (label z) (point G w z 0) (specialize p7000 Q):=by
 rw[mappedLaw,specialize_eval]
 have hh:label (σ z)=label z^p7000:=map_pow label z p7000
 simp only[aeval_X,columns,conjugate,third,fourth,Algebra.algebraMap_self_apply,
  sub_add_cancel,hh]
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.member(hf:Fibre J f)(P:Polynomial (Polynomial (Generic 1)))
  (hg:Iris71.Rect.Grid P d u)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  {t:Generic 1}{Q: ↥(shape d u)→ Polynomial Ω}
  (hQ:∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample d u 0 0 P i):
  genericLaw w Q∈J:=by
 let e:=IsScalarTower.toAlgHom Ω (Generic 1) E
 have hx:f (MvPolynomial.X 3)+algebraMap Ω E (label w)=e (parameter (label w)):=by
  rw[hf.seed]
  exact(src_eq (label w)).symm
 rw[hf.vanish,mappedLaw,hx]
 have hh:=hg.relation (conjugate f w) (f (MvPolynomial.X 0))
 rw[hz] at hh
 conv_rhs=>rw[←smul_zero t,←hh,Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[Polynomial.aeval_algHom_apply,hQ,←mul_smul,Algebra.smul_def]
 rfl
end Iris71.Geo
end
noncomputable section
namespace Iris71.Rect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- IrisCurveTransfer -/
section
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable{k L E:Type} [Field k][Field L][Field E][Algebra k E]
variable{d w:ℕ}{F:E[X][Y]}
theorem Grid.transfer(e:k ≃+* L)(h:Iris71.Rect.Grid F d w)(hF:F≠0):
  ∃c: ↥(shape d w)→ L,(∃i,c i≠0) ∧
   ∀s y:k,aevalAeval (algebraMap k E s) (algebraMap k E y) F=0 →
    ∑j,c j*((e s)^j.val.2*(e y)^j.val.1)=0:=by
 obtain⟨i,hi⟩:=h.has_coeff hF
 obtain⟨f,hf⟩:=Module.Projective.exists_dual_ne_zero k hi
 refine⟨fun j=>e (f (sample d w 0 0 F j)),⟨i,(_root_.map_ne_zero _).mpr hf⟩,?_⟩
 intro s y hz
 have he: ∑j,(s^j.val.2*y^j.val.1)•sample d w 0 0 F j=0:=by
  rw[←hz,←h.relation]
  apply Finset.sum_congr rfl
  intro j _
  rw[Algebra.smul_def,map_mul,map_pow,map_pow,columns,smul_eq_mul,mul_comm]
 have hh:=DFunLike.congr_arg e (DFunLike.congr_arg f he)
 simp only[map_sum,map_smul,smul_eq_mul,map_mul,map_pow,map_zero] at hh
 rw[←hh]
 exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
theorem linear_eval{c: ↥(shape d 1)→ L}(s y:L):
  y*((build d 1 c).coeff 1).eval s+((build d 1 c).coeff 0).eval s =
   ∑j,c j*(s^j.val.2*y^j.val.1):=by
 change y*((∑j: ↥(shape d 1),monomial j.val.1 (monomial j.val.2 (c j))).coeff 1).eval s +
  ((∑j: ↥(shape d 1),monomial j.val.1 (monomial j.val.2 (c j))).coeff 0).eval s=_
 rw[finsetSum_coeff,finsetSum_coeff,eval_finsetSum,eval_finsetSum,
  Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 rintro ⟨⟨j,i⟩,hi⟩ _
 have h:=(mem_shape.mp hi).2
 rcases show j=0∨j=1 by omega with rfl | rfl <;>
  simp[coeff_monomial,eval_monomial]
 ring
theorem linear_ne{c: ↥(shape d 1)→ L}(hc:∃i,c i≠0):
  (build d 1 c).coeff 1≠0∨(build d 1 c).coeff 0≠0:=by
 obtain⟨⟨⟨j,i⟩,hi⟩,hn⟩:=hc
 rw[←build_coeff c hi] at hn
 have h:=(mem_shape.mp hi).2
 rcases show j=1∨j=0 by omega with rfl | rfl
 · exact .inl (fun hz=>hn (by rw[hz,coeff_zero]))
 · exact .inr (fun hz=>hn (by rw[hz,coeff_zero]))
end
/- IrisCurvePack -/
section
open MvPolynomial
variable{L:Type} [Field L]{d w:ℕ}
def indices(i: ↥(shape d w)):Fin 4 →₀ ℕ:=Finsupp.single 3 i.val.2+Finsupp.single 0 i.val.1
theorem inject_indices(d w:ℕ):Function.Injective (indices (d:=d) (w:=w)):=by
 rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ he
 have hu:=DFunLike.congr_fun he 0
 have hv:=DFunLike.congr_fun he 3
 simp[indices] at hu hv
 subst u'
 subst v'
 rfl
def pack(c: ↥(shape d w)→ L):MvPolynomial (Fin 4) L:=
 ∑i,monomial (indices i) (c i)
variable{c: ↥(shape d w)→ L}
theorem pack_ne(hc:∃i,c i≠0):pack c≠0:=by
 obtain⟨i,hi⟩:=hc
 intro hz
 have hh:=congrArg (fun P:MvPolynomial (Fin 4) L=>P.coeff (indices i)) hz
 simp only[pack,coeff_sum,coeff_monomial,(inject_indices d w).eq_iff,Finset.sum_ite_eq',
  Finset.mem_univ,ite_true] at hh
 exact hi hh
theorem pack_support{m:Fin 4 →₀ ℕ}(h:m∈(pack c).support):
  ∃i: ↥(shape d w),indices i=m:=by
 by_contra! hn
 apply mem_support_iff.mp h
 simp only[pack,coeff_sum,coeff_monomial,hn,ite_false,Finset.sum_const_zero]
theorem pack_degree(c: ↥(shape d w)→ L):
  (pack c).degreeOf 0≤w∧(pack c).degreeOf 1=0 ∧
  (pack c).degreeOf 2=0∧(pack c).degreeOf 3≤d:=by
 rw[←Nat.le_zero,←Nat.le_zero]
 refine⟨degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_⟩
 all_goals
  intro m hm
  obtain⟨⟨⟨j,i⟩,hi⟩,rfl⟩:=pack_support hm
  obtain⟨h₀,h₁⟩:=mem_shape.mp hi
  simp[indices,h₀,h₁]
theorem pack_eval(c: ↥(shape d w)→ L)(v:Fin 4→ L):
  eval v (pack c)= ∑j,c j*((v 3)^j.val.2*(v 0)^j.val.1):=by
 rw[pack,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[indices,monomial_add_single,←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,
  map_pow,eval_C,eval_X,eval_X,mul_assoc]
end
end Iris71.Rect
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoValue -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable{w:K}{G:Decoders}{Γ t:Finset K}{h d u:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
theorem to_labels{P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:Iris71.Rect.Grid P d u)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  ∃c: ↥(shape d u)→XField,(∃i,c i≠0)∧ ∀z∈Γ,
   ∑j,c j*((seed z)^j.val.2*(physical (G z))^j.val.1)=0:=by
 obtain⟨c,hc,h⟩:=hg.transfer baseFieldEquivRatFunc.toRingEquiv hP
 refine⟨c,hc,?_⟩
 intro z hz
 have hh:=h (point4 value G z 3) (point4 value G z 0) (hv z hz)
 have ht (i:Fin 4):baseFieldEquivRatFunc.toRingEquiv (point4 value G z i) =
   scalarPoint G z i:=by
  rw[←toBase_point];exact baseFieldEquivRatFunc.apply_symm_apply _
 simp only[ht] at hh
 exact hh
theorem law_le{n u d:ℕ}(hu:2≤u)
  (hn:10000*n≤10000*u+10000*d+89000*(u-1)*d):
  (n:ℚ)≤89/10*u*d+u:=by
 have hh:(10000:ℚ)*n≤10000*u+10000*d+89000*((u:ℚ)-1)*d:=by
  have hh:(10000:ℚ)*n≤10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d:=by exact_mod_cast hn
  rwa[Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at hh
 linarith only[hh,show(0:ℚ)≤d from Nat.cast_nonneg _]
theorem Packet.value_price(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)
  (hΓ:Γ⊆t){P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:Iris71.Rect.Grid P d u)
  (hd:1≤d)(hu:1≤u)(ht:u≤448)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  (Γ.card:ℚ)≤89/10*u*d+u:=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 obtain⟨c,hc,h⟩:=to_labels hP hg hv
 rcases eq_or_lt_of_le hu with he|he
 · subst u
   have hd':=(build_grid c).1
   have hn:=hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
    ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
    (fun z hz=>(linear_eval (c:=c) _ _).trans (h z hz))
   have h₁:(Γ.card:ℚ)<7*d:=by exact_mod_cast hn
   rw[Nat.cast_one]
   linarith only[h₁,show(0:ℚ)≤d from Nat.cast_nonneg _]
 · obtain⟨h₀,h₁,h₂,h₃⟩:=pack_degree c
   apply law_le he
   apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
   intro z hz
   rw[pack_eval]
   exact h z hz
end Iris71.Geo
end
/- IrisPairRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
theorem rank_grid(e:F →ₐ[k] E)(x y:F)(a b:ℕ):
  finrank k (Rect.evalGrid k (e x) (e y) a b).range=finrank k (Rect.evalGrid k x y a b).range:=by
 have he:Rect.evalGrid k (e x) (e y) a b=e.toLinearMap.comp (Rect.evalGrid k x y a b):=by
  apply LinearMap.ext
  intro p
  exact(eval_pair e x y _).symm
 rw[he,LinearMap.range_comp]
 exact(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem minpoly_shift[Module.Finite k E](x:E)(c:k):
  (minpoly k (x+algebraMap k E c)).natDegree=(minpoly k x).natDegree:=by
 have h:IntermediateField.adjoin k ({x+algebraMap k E c}:Set E) =
   IntermediateField.adjoin k ({x}:Set E):=by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    let A:=IntermediateField.adjoin k ({x+algebraMap k E c}:Set E)
    have hx:x+algebraMap k E c∈A:=IntermediateField.subset_adjoin k _ (by simp)
    change x∈A
    simpa using A.sub_mem hx (A.algebraMap_mem c)
 rw[←IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
  ←IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end Iris71.Pair
namespace Iris71.Census
variable{n m u n' H:ℚ}
theorem bill_mono(h:m≤n):bill u m n' H≤bill u n n' H:=by
 have hm:0≤μ u:=(μ_pos _).le
 unfold bill error
 linarith only[h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end Iris71.Census
end
end
section
set_option maxHeartbeats 1800000
/- IrisGeoBilling -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
def RelationPrice(k:Type)[Field k][Algebra k E](x y:E)(n' H N:ℚ):Prop:=
 ∀P:(Polynomial (Polynomial k)),Prime P→aevalAeval x y P=0 →
  0<P.natDegree→ P.natDegree≤111→0<horizontal P →
  finrank k (evalGrid k x y (horizontal P) P.natDegree).range =
   horizontal P*P.natDegree+horizontal P+P.natDegree →
  ∃δ:ℚ,0≤δ∧δ*finrank k E ≤
   ((horizontal P:ℚ)*P.natDegree+horizontal P+P.natDegree)*
    ((horizontal P:ℚ)*n'+(P.natDegree:ℚ)*H) ∧
   N≤89/10*P.natDegree*(Census.p*horizontal P+δ)+P.natDegree
theorem conjugate_degree(f:R →ₐ[Ω] E)(w:K):
  (minpoly (Generic 1) (conjugate f w)).natDegree =
   (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:=by
 rw[conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
 exact Pair.minpoly_shift ..
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
variable{u:ℚ}
theorem Marked.receipt(h:Marked J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hg:Algebra.adjoin (Generic 1) ({x,y}:Set F)= ⊤)
  (hd:lineR J<(p7000:ℚ)*lineN J)
  (hr:RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card):
  Census.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card:=by
 refine⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
 · intro P hp he hz _ hle
   apply h.scalar_price hf
   rw[←hy,minpoly.algHom_eq _ e.injective]
   exact(Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
 · intro P hp he hz
   left
   have hl:=(hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
   have ha:(minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree≤horizontal P:=by
    rw[←conjugate_degree f w,←hx,minpoly.algHom_eq _ e.injective]
    exact Pair.seed_degree hp.ne_zero he hz
   have ha':((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:ℚ)≤horizontal P:=
    Nat.cast_le.mpr ha
   change (Γ.card:ℚ)≤lineR J+Census.p*_ at hl
   linarith only[hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
 · intro P hp he hj ha hn hg
   have hj':P.natDegree≤111:=by
    have ht:=hn.vertical
    have hu:(P.natDegree:ℚ)<112:=by linarith only[ht]
    exact Nat.le_of_lt_succ (by exact_mod_cast hu)
   rw[←hx,←hy] at hr
   obtain⟨δ,hδ,h₁,h₂⟩:=hr P hp (by rw[←Pair.eval_pair e,he,map_zero]) hj hj' ha
    (by rw[Pair.rank_grid e];exact hg)
   have hm:finrank (Generic 1) F≤finrank (Generic 1) E:=
    LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
   exact⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked.bound(h:Marked J G w Γ)(hf:Fibre J f)
  (hc:Census.Caps u (lineN J) (lineR J) (lineH J))
  (hr:RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card):
  (Γ.card:ℚ)≤Census.bill u (lineN J) (lineR J) (lineH J):=by
 rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
 · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   intro F _ _ _ e x y hx hy hg
   have hm:(finrank (Generic 1) F:ℚ)≤lineN J:=by
    rw[hf.degree]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
     (f:=e.toLinearMap) e.injective)
   apply le_trans _ (Census.bill_mono hm)
   apply(h.receipt hf hx hy hg hd hr).bound
   exact⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
 · have hn:(finrank (Generic 1) E:ℚ)≤1000:=by
    have hh:=(mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
    rw[hf.degree] at hd
    unfold Census.p at hh
    norm_num[p7000] at hd
    linarith only[hd,hh]
   exact(h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
    (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
end
/- IrisGeoCensus -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Marked.relation(h:Marked J G w Γ)(hf:Fibre J f):
  RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card:=by
 intro P hP hz hj hj' ha hr
 have hg:Iris71.Rect.Grid P (horizontal P) P.natDegree:=⟨le_rfl,le_rfl⟩
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=h.delta hf hP.ne_zero hg hz hr
 refine⟨δ,Nat.cast_nonneg _,hh,?_⟩
 have hn:=specialize_ne_zero p7000 hg hP hj ht hQ
 have hm:=hf.member P hg hz hQ
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have he:1≤p7000*horizontal P+δ:=
  le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
 have hv:=p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
  (fun z hz=>(sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
 rw[Nat.cast_add,Nat.cast_mul,show(p7000:ℚ)=Census.p by norm_num[p7000,Census.p]] at hv
 exact hv
theorem Marked.census(h:Marked J G w Γ){u:ℚ}
  (hc:Census.Caps u (lineN J) (lineR J) (lineH J)):
  (Γ.card:ℚ)≤Census.bill u (lineN J) (lineR J) (lineH J):=by
 apply via_line h.prime h.size h.seed
 intro E _ _ _ _ _ f hf
 exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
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
/- AtlasPanel71 -/
section
theorem step_size(hn:middle≤τ):57/10000≤τ-start:=by
 unfold middle start at *
 norm_num[Dual.val,Dual.unit,Certificate.rat] at hn ⊢
 linarith
theorem Schedule.upper(sd:Schedule p c E)(hm:τ≤ stopAt):τ-start≤childCap (val p.gap):=by
 refine le_min ?_ ((sub_le_sub hm (le_refl start)).trans (by norm_num[start,stopAt,Dual.val,Dual.unit,Certificate.rat]))
 refine(sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
 norm_num[start,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem Survey.individual(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hp:Child J k)(hl:Later N C J k start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ):
  l.payment E Dual.gap (τ-start) J k≤(8477/200):=by
 have hh:=l.pressure (U₀:=univ (α:=Unit)) (M:=fun _=>J) (d₀:=fun _=>k)
  (t:=fun _=>τ-start) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le hf
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp) (fun _ _=>hl)
  (fun _ _=>le_trans (by norm_num) (step_size hn)) (fun _ _=>sd.upper hm)
 apply sd.cap (rows:=tab)
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem Survey.sizes(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ):
  surfaceJ J≤3490000∧surfaceN J<p7000:=by
 have h:=ss.individual sd secondPane ss.right (.inr ⟨rfl,hp⟩) hl hm hn
 change (τ-start)*((surfaceJ J+Dual.A*surfaceN J)/(4*Dual.A*Dual.V*E))≤(8477/200) at h
 rw[←mul_div_assoc,div_le_iff₀ (show 0<4*Dual.A*Dual.V*E by
  have:=Dual.A_pos;have:=Dual.V_pos;have:=ss.scale.large;positivity)] at h
 have hj:0≤ surfaceJ J:=secondPane.surf_nn hp
 have hz:0≤ surfaceN J:=mixed_nonneg seeds_proper hp.size.le
 have h':=(mul_le_mul_of_nonneg_right (step_size hn)
  (add_nonneg hj (mul_nonneg Dual.A_pos.le hz))).trans h
 have he:=sd.high
 norm_num[Dual.A,Dual.V,Dual.E₁,p7000] at h' he ⊢
 constructor<;>linarith only[hj,hz,h',he]
theorem Survey.panel(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Surface J)(hl:Later N C J 1 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle<τ)
  (hg:On g w₀ J Γ')(pk:Packet g w₀ Γ h)(ht:Tuning c h)(hΓ:Γ'⊆Γ):
  Panel J c g w₀ Γ':=by
 obtain⟨hj,hz⟩:=ss.sizes sd hp hl hm hn.le
 exact hp.panel (ss.reading sd hp hl hm hn) hj hz hg pk ht hΓ sd.price sd.high hn
end
/- AtlasLine71 -/
section
def lastAt:ℚ:=9/20000
def timeL(τ:ℚ):=τ-lastAt
theorem timeL_eq(τ:ℚ):timeL τ=τ-start+Dual.gap:=by
 norm_num[timeL,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
 ring
theorem timeL_lo(hn:middle≤τ):155/20000≤timeL τ:=by
 rw[timeL_eq,Dual.gap]
 linarith only[step_size hn]
theorem line_capacity(l:Pane)(he:0<E)
  (hc:l.payment E Dual.gap (τ-start) P 0≤(8477/200)):
  timeL τ*l.count P*Dual.gap≤(8477/200)*(4*l.β*Dual.V*E)*E:=by
 have hh:=l.β_pos
 have hv:=Dual.V_pos
 change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2))≤(8477/200) at hc
 rw[←mul_div_assoc,div_le_iff₀ (by positivity)] at hc
 rw[timeL_eq]
 linarith only[hc]
theorem Survey.line_caps(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Line J)(hl:Later N C J 0 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ):
  lineN J<p7000∧Census.Caps (timeL τ) (lineN J) (lineR J) (lineH J):=by
 have q:Child J 0:= .inl ⟨rfl,hp⟩
 have h₁:=line_capacity firstPane ss.scale.large (ss.individual sd firstPane ss.left q hl hm hn)
 have h₂:=line_capacity secondPane ss.scale.large (ss.individual sd secondPane ss.right q hl hm hn)
 have hleft:timeL τ*lineN J≤15/2000*Census.p:=
  le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.gap_pos
 have hright:timeL τ*lineR J≤551/10000*Census.p:=
  le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.gap_pos
 have he:0<lineN J:=lt_of_lt_of_le (by norm_num) (lineN_pos hp.prime hp.size hp.seed)
 have hr:0≤lineR J:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hp.size.le
 refine⟨?_,timeL_lo hn,he,hr,lineH_nn hp.size.le,hright⟩
 have hh:=(mul_le_mul_of_nonneg_right (timeL_lo hn) he.le).trans hleft
 norm_num[Census.p,p7000] at hh ⊢
 linarith only[hh]
def curveSheet(J:Ideal R)(hd:dim J≤1)(τ N:ℚ):Dual.Curve:=
 ⟨Dual.main (timeL τ) (lineN J) (lineR J) (lineH J) N,lineN J,le_max_left _ _,lineN_nn hd⟩
def curveLoss(J:Ideal R)(τ:ℚ):=
 Census.error (timeL τ) (lineN J) (lineR J) (lineH J)
theorem curve_count(J:Ideal R)(hd:dim J≤1)(τ N:ℚ):
  N≤(curveSheet J hd τ N).N*Census.scale+curveLoss J τ:=by
 rw[←sub_le_iff_le_add]
 exact(div_le_iff₀ Census.scale_pos).mp (le_max_right (0:ℚ) ((N-curveLoss J τ)/Census.scale))
theorem Survey.curve(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hp:Line J)(hl:Later N C J 0 start (val p.gap) Dual.gap (τ-start))
  (hm:τ≤ stopAt)(hn:middle≤τ)
  (hg:On g w₀ J Γ')(pk:Packet g w₀ Γ h)(ht:Tuning c h)(hΓ:Γ'⊆Γ):
  (curveSheet J hp.size.le τ Γ'.card).Main τ:=by
 obtain⟨hj,hz⟩:=ss.line_caps sd hp hl hm hn
 have ht':Marked J g w₀ Γ':=⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
  Γ,h,pk,ht.low,ht.high,hΓ⟩
 apply max_le
 · exact div_nonneg (mul_nonneg (mul_nonneg (Census.μ_pos _).le Census.p_pos.le) hz.degree.le)
    Census.scale_pos.le
 apply div_le_div_of_nonneg_right _ Census.scale_pos.le
 exact sub_le_iff_le_add.mpr (ht'.census hz)
end
end Iris71.Geo
end
end
/- AtlasSpace71 -/
section
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
theorem Focus.bottom (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.Width (Iris71.strip 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.clock.unit.le,?_⟩
    intro i hi hr
    rw [Iris71.strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.layer _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Stage.high hq.stage ht)) h.clock.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full(h:Focus N π e lim Λ n rows)(hm:0<μ):
  (0:ℚ)<spaceMass n lim∧Fintype.card τ=n ∧
  deg ⊥ (paddedBox e F lim)=(spaceMass n lim:ℚ):=by
 have hr:=(mul_pos hm rows.pos).trans_le rows.total
 have he:∃i∈range rows.n,0<rows.R i:=by
  by_contra! hn
  exact hr.not_ge (sum_nonpos hn)
 obtain⟨i,hi,hp⟩:=he
 obtain⟨t,d,ht,he,hq⟩:=h.layer _ (mem_range.mp hi) hp
 have hs:d 0=spaceMass n lim:=hq.volume
 rw[←hs]
 exact⟨Nat.cast_pos.mpr (hq.stage.positive 0 (Nat.zero_le _)),hq.size,hq.stage.dim_deg.2⟩
theorem Focus.total(h:Focus N π e lim Λ n rows)(hm:0<μ)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass n lim) n (L i) (z i) (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<n,k i≤j→z i≤low i (j+1))
  (hy:∀i∈U,low i n≤μ)
  (ha:∀i∈U,z i≤a):
  ∑i∈U,rise a (z i) (low i) (q i) (k i) n≤1:=by
 obtain⟨hW,hcard,hdeg⟩:=h.full hm
 have ht:=h.clock.inside (g:=1) hW (padded_good ..) (show(⊥ : Ideal B).IsPrime from inferInstance)
  (by rw[dim_zero_ideal,hcard]) (le_refl n) hcard hn hh
  (by
   intro i hi
   obtain⟨m,⟨Q⟩,hb⟩:=(hh i hi).probe
   exact⟨m,Q,hb,Q.initial.ge⟩)
  hd (fun i hi=>(hy i hi).trans h.bottom) ha
 rw[tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
 exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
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
/- AtlasCeiling71 -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
def minCut:ℚ:=start+val 5698460
def minTime:ℚ:=val 12238600
theorem minCut_le:minCut≤ minTime:=by
 norm_num[minCut,minTime,start,Dual.val,Dual.unit,Certificate.rat]
theorem stop_lt:stopAt< minCut:=by
 norm_num[minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minTime_pos:0< minTime:=Dual.val_pos (by decide)
theorem middle_lt:middle<stopAt:=by
 norm_num[middle,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem start_lt:start< middle:=by
 norm_num[middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem Early.minCut(ht:Early N C P start (val p.gap) τ)(sd:Schedule p c E):
  Early N C P start (val 5698460) τ:=
 ⟨ht.1,fun J hj hl hd=>(add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Survey.parents(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (ax i))
  (ht:∀i∈U₀,Early N C (M i) start (val p.gap) τ)(hm:τ≤ stopAt):
  (∑i∈U₀,l.actual E (ax i) (M i))*((minTime-τ)*(minCut-τ))≤E*Dual.V:=by
 have hs:τ≤ minCut:=hm.trans stop_lt.le
 have ha:=hs.trans minCut_le
 have he:=hf.total (L:=fun i=>l.image (M i)) (z:=fun _=>τ) (k:=fun _=>2)
  (q:=fun i=>l.actual E (ax i) (M i)/(E*Dual.V)) (a:=minTime)
  (low:=fun _=>parentFloor minTime start (val 5698460))
  (minTime_pos.trans_le sd.minimum)
  (U:=U₀)
  (by
   intro i hi j hj h
   have h₁:=hp i hi
   have h₂:=hp j hj
   have h₃:=l.compare h₁.prime (l.ind h₁.prime h₁.seeds) h₂.prime (l.ind h₂.prime h₂.seeds) h
   exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size])))
  (fun i hi=>l.site_parent ss.weights ss.scale (hp i hi) ((ht i hi).minCut sd) _)
  (fun _ _ j hj hk=>by interval_cases j;exact hs;exact ha)
  (fun _ _=>sd.minimum) (fun _ _=>ha)
 simp only[parent_rise,show min minTime (start+val 5698460)=minCut from min_eq_right minCut_le,
  ←sum_mul,←sum_div,div_mul_eq_mul_div] at he
 exact(div_le_one (mul_pos ss.scale.large Dual.V_pos)).mp he
theorem Survey.ceiling(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hp:Parent P axis)(ht:Early N C P start (val p.gap) τ)(hm:τ≤ stopAt):
  l.actual E axis P≤6150:=by
 have hh:=ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _=>P) (ax:=fun _=>axis)
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp)
  (fun _ _=>⟨ht.1.trans hm,ht.2⟩) (le_refl stopAt)
 have he:=sd.high
 norm_num[minTime,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
 linarith only[hh,he]
end
/- AtlasBoardSource71 -/
section
theorem invoice_equal{Q Q':Motion}(h:Lens.Invoices Q U₀ M count)
  (hL:Q'.L=Q.L)(hA:Q'.A=Q.A):Lens.Invoices Q' U₀ M count:=by
 intro F hf hx hb
 rw[hL,hA]
 exact h _ hf hx hb
theorem Stated.priceG{f:ℚ}(h:Stated N C E s P axis ρ)
  (hf:2*f≤ smallFront)(he:ρ.family≠ .base):f*ρ.G≤ρ.N:=by
 have hv:=mul_le_mul_of_nonneg_right hf h.basic.degree
 have ha:=mul_le_mul_of_nonneg_left h.front (show 0≤ smallFront from Dual.val_nn _)
 linarith only[hv,ha,(h.required he).1]
theorem Stated.priceH{f:ℚ}(h:Stated N C E s P axis ρ)
  (hf:f≤ smallBack)(he:ρ.family≠ .base):f*ρ.H≤ρ.N:=
 (mul_le_mul_of_nonneg_right (hf.trans (by norm_num[smallBack,smallFront,Dual.val,
  Dual.unit,Certificate.rat])) h.basic.height).trans (h.required he).1
theorem Stated.priceJ{f:ℚ}(h:Stated N C E s P axis ρ)
  (hf:f≤ smallBack)(he:ρ.family≠ .base):f*ρ.J≤ρ.N:=
 (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.required he).2
theorem Board.moment{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
  (h:Board N C E (val p.gap) U₀ M ax u)(ss:Survey N G C E p tab)(l₀:Lens τ ι ν)
  {Q:Motion}(hc:l₀.Compatible Q E)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
  (hz:Lens.Invoices Q U₀ M (fun i=>(u i).N))
  (filter:Family→Bool)(f:Entry→ℚ)(hb:filter .base=false)
  (hn:∀i∈U₀,0≤f (u i))
  (ha:∀i∈U₀,M i≠ ⊥ → f (u i)=l₀.bill E (ax i) (M i))
  (hp:∀i∈U₀,(u i).family≠ .base→Q.f*f (u i)≤(u i).N)
  (hg:∀i∈U₀,filter (u i).family→l₀.Screen Q (M i)):
  Q.Source ℕ tab U₀ (fun i=>if filter (u i).family then f (u i) else 0)
   (fun i=>(u i).t) (fun i=>(u i).N):=by
 have hne (i:κ) (hi:i∈U₀) (he:filter (u i).family):M i≠ ⊥ := by
  intro h₀
  rw[((h.has i hi).zero h₀).1,hb] at he
  contradiction
 apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
 · intro i hi;split;exact hn i hi;exact le_rfl
 · exact fun i hi=>(Dual.val_nn _).trans (h.has i hi).basic.time
 · intro i hi
   split
   next he=>exact hp i hi (by intro he';rw[he',hb] at he;contradiction)
   rw[mul_zero]
   exact(h.has i hi).basic.samples
 · intro i hi hn' j hj hm
   split at hn'<;>[skip;contradiction]
   split at hm<;>[skip;contradiction]
   exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
    (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
 intro i hi hn'
 split at hn'<;>[skip;contradiction]
 have he:filter (u i).family:=by assumption
 have hm:=hne i hi he
 rw[ite_eq_left he]
 exact⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end
/- AtlasBoard71 -/
section
theorem Board.sources(h:Board N C E (val p.gap) U₀ M ax u)
  (ss:Survey N G C E p tab)
  (hs:Lens.Invoices p.G U₀ M (fun i=>(u i).N))
  (hL:∀i∈U₀,Dual.Local c D₁ (u i))
  (htot:(∑i∈U₀,(u i).Q)≤x)
  (hr:Pressure tab (val 250000) (val p.gap) (val 205000) x):
  Dual.Sources ℕ p c D₁ U₀ u tab x:=by
 have r:=ss.recipe
 have hH:=invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 have hh:=invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
 refine⟨fun i hi=>(h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
 · exact h.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg) (fun i hi=>(h.has i hi).kind.sG r)
 · exact h.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh) (fun i hi=>(h.has i hi).kind.sH r)
 · exact h.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
    (fun i hi=>(h.has i hi).basic.reverse) (fun i hi=>(h.has i hi).reverse)
    (fun i hi=>(h.has i hi).priceJ r.fh) (fun i hi=>(h.has i hi).kind.sJ r)
 · exact h.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg') (fun i hi=>(h.has i hi).kind.g r)
 · exact h.moment ss firstPane.lens r.h ss.left hh Family.useH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh') (fun i hi=>(h.has i hi).kind.h r)
 · exact h.coarse ss firstPane ss.left (fun i hi=>(h.has i hi).basic.height)
    (fun i hi=>(h.has i hi).height) (fun i hi he=>((h.has i hi).zero he).2.2.1)
 exact h.coarse ss secondPane ss.right (fun i hi=>(h.has i hi).basic.reverse)
  (fun i hi=>(h.has i hi).reverse) (fun i hi he=>((h.has i hi).zero he).2.2.2)
end
/- AtlasDesk71 -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Certificate (Bin Table PayTable Prefix)
variable{b₀:Bin}
def Designed(p:Parameters):= ∃b₀:Bin,
 Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p∧b₀.table.H (b₀.table.size-1)≤525*100000000∧b₀.table.B (b₀.table.size-1)≤1496*100000000∧ ∀L:Layers (val p.mass),PayTable L 1024 100000000 b₀.X
theorem end_sum{T:Certificate.Table}{f:ℕ→ℕ}(hT:T.Valid)
  (hw:Prefix U₀ w t 100000000 T.size T.right f)
  (ht:∀i∈U₀,t i≤ stopAt)(hf:∀i<T.size,f i≤n*100000000):
  (∑i∈U₀,w i)≤(n:ℚ):=by
 have hn:=Nat.sub_lt hT.pos (show 0<1 by decide)
 have hh:=hw _ hn
 change (∑j∈U₀ with t j≤val (T.right (T.size-1)),w j)≤val (f (T.size-1)) at hh
 rw[filter_true_of_mem (fun i hi=>(ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
 exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.val_whole n))
theorem Designed.coarse(h:Designed p)(hm:Mass U₀ w t start stopAt)
  (hh:CoarseSource tab start (val p.gap) (p.G.E*p.G.V) U₀ w t):
  (∑i∈U₀,w i)≤1496:=by
 obtain⟨b,hv,_,hb,hx⟩:=h
 have q:=hv.coarse (hx tab) hh hm
 have hn:=Nat.sub_lt hv.grid.pos (show 0<1 by decide)
 have hs:=q.pref _ hn
 change (∑j∈U₀ with t j≤val (b.table.right (b.table.size-1)),w j) ≤
  val (b.table.B (b.table.size-1)) at hs
 rw[filter_true_of_mem (fun i hi=>(hm.hi i hi).trans (Dual.val_le.mpr hv.grid.last))] at hs
 exact_mod_cast hs.trans ((Dual.val_le.mpr hb).trans_eq (Dual.val_whole 1496))
theorem Designed.strongG(h:Designed p)(hh:p.G.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,w i)≤413:=by
 obtain⟨b,hv,_,_,hx⟩:=h
 have q:=hv.strongG (hx tab) hh
 exact_mod_cast end_sum (n:=413) hv.grid q ht (fun i hi=>(hv.grid.row i hi).2.2.2.2.1)
theorem Designed.strongH(h:Designed p)(hh:p.H.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,w i)≤525:=by
 obtain⟨b,hv,hc,_,hx⟩:=h
 have q:=hv.strongH (hx tab) hh
 have hn:=Nat.sub_lt hv.grid.pos (show 0<1 by decide)
 have hm:=q _ hn
 change (∑j∈U₀ with t j≤val (b.table.right (b.table.size-1)),w j) ≤
  val (b.table.H (b.table.size-1)) at hm
 rw[filter_true_of_mem (fun i hi=>(ht i hi).trans (Dual.val_le.mpr hv.grid.last))] at hm
 exact_mod_cast hm.trans ((Dual.val_le.mpr hc).trans_eq (Dual.val_whole 525))
theorem Designed.weakG(h:Designed p)(hh:p.g.Source ℕ tab U₀ w t count)
  (ht:∀i∈U₀,t i≤ stopAt)(hl:∀i∈U₀,start≤t i):
  (∑i∈U₀,w i)≤831:=by
 obtain⟨b,hv,_,_,hx⟩:=h
 have q:=hv.weakG (hx tab) hh ⟨hh.nonneg,hl,ht⟩
 exact_mod_cast end_sum (n:=831) hv.grid q.pref ht (fun i hi=>(hv.grid.row i hi).2.2.2.2.2.2.1)
theorem Survey.aggregate(ss:Survey N G C E p tab)(hd:Designed p)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (ax i))
  (ht:∀i∈U₀,Early N C (M i) start (val p.gap) (t i))
  (hz:∀i∈U₀,start≤t i)(hm:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,l.actual E (ax i) (M i))≤1496:=by
 apply hd.coarse (tab:=tab) ⟨fun i hi=>l.actual_nn ss.scale.large (hp i hi),hz,hm⟩
 rw[ss.recipe.G.heavy,ss.recipe.G.volume]
 exact l.coarse ss.weights ss.scale (Dual.val_nn _) ss.recipe.gap hf hn hp ht hz
theorem Survey.peak(ss:Survey N G C E p tab)(hd:Designed p)
  (l:Pane)(hf:Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
  (hp:Parent P axis)(ht:Early N C P start (val p.gap) τ)(hz:start≤τ)
  (hm:τ≤ stopAt):l.actual E axis P≤1500:=by
 apply le_trans (b:=(1496:ℚ)) _ (by norm_num)
 simpa using ss.aggregate hd l hf (U₀:=univ (α:=Unit)) (M:=fun _=>P) (ax:=fun _=>axis)
  (t:=fun _=>τ) (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hp)
  (fun _ _=>ht) (fun _ _=>hz) (fun _ _=>hm)
end
end Iris71.Geo
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Physical
open Koala7000.IsolatedJet22J (Poly4)
theorem reviseCore{C:Ideal Poly4}(h:Quartz71.Census.Core C):Quartz72.Census.Core C:=
 ⟨h.isPrime,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p⟩
end Iris71.Physical
end
/- IrisPhysicalHeight -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz72.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
local instance:Infinite BaseField:=
 Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
  (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
theorem nu8y{I:Ideal Poly4}{H:ℕ}(h:deg4Cap I (1,0,0,0)≤H):
  PoleBound I 0 H:=by
 intro D hC
 rw[Window.jet_weight hC (by unfold Chamber4;decide) (by decide)] at h
 unfold Window.weight Window.pole at h
 rw[←RevisedBezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
 exact_mod_cast h
theorem Ready.pole72(h:Ready Ω y S)(c:Chart J g y)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)(ht:y 0∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):PoleBound (curve y) 0 H:=by
 apply nu8y
 apply LE.le.trans _ hle
 apply h.cap c (by unfold Chamber4;decide) hv
 apply realize_support
 rw[flat_single]
 rintro d (rfl|hd)
 · simp only[MvPolynomial.monomial_zero',map_one]
   exact⟨1,hv.1,map_one g⟩
 · rw[Set.mem_singleton_iff] at hd
   rw[hd,←MvPolynomial.X,MvPolynomial.aeval_X]
   exact ht
end Iris71.Physical
end
/- IrisPhysicalPlaces -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
open Module Submodule Koala7000.IsolatedJet22J Quartz72.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable{C:Ideal Poly4}{a d:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
abbrev na1L(hC:Witness C a):=FiberX L (CurveK4 C hC)
def na03(hC:Witness C a):na1L hC ≃+* (Poly3Z ⧸ C.map toPoly3Z):=
 (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem neY5(hC:Witness C a)(r:BaseField):
  na03 hC (algebraMap (RatFunc L) (na1L hC) (baseFieldEquivRatFunc r)) =
   algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r):=by
 rw[←evalFX_C]
 change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r))=_
 rw[CurveK4.fromPoly4_C]
 rfl
theorem neY6(hC:Witness C a)(i:Fin 3):
  na03 hC (evalFX hC (MvPolynomial.X i.castSucc)) =
   Ideal.Quotient.mk _ (MvPolynomial.X i):=by
 change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc))=_
 rw[toPoly3Z_X_lt]
variable{E:Type*} [Field E][Algebra RatZ E][Algebra BaseField E]
variable[IsScalarTower BaseField RatZ E]{y:Fin 3→E}
variable(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d)
def nc56:na1L hc ≃ₐ[RatFunc L] na1L hd where
 __:=((na03 hc).trans (swapPayload y).toRingEquiv).trans (na03 hd).symm
 commutes' r:=by
  obtain⟨u,rfl⟩:=baseFieldEquivRatFunc.surjective r
  apply(na03 hd).injective
  change na03 hd ((na03 hd).symm (swapPayload y (na03 hc (algebraMap (RatFunc L) (na1L hc) (baseFieldEquivRatFunc u)))))=_
  rw[RingEquiv.apply_symm_apply,neY5,neY5,AlgEquiv.commutes]
theorem nl1X:
  nc56 hc hd (evalFX hc (MvPolynomial.X 1))=evalFX hd (MvPolynomial.X 0):=by
 apply(na03 hd).injective
 change na03 hd ((na03 hd).symm (swapPayload y
  (na03 hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
   na03 hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
 rw[RingEquiv.apply_symm_apply,neY6,neY6,swap_payload_mk,
  MvPolynomial.rename_X]
 rfl
end Iris71.Physical
end
/- IrisPhysicalPole -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule Koala7000.IsolatedJet22J Quartz72.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 RevisedBezoutian4Cap7014
variable{C:Ideal Poly4}{a d:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
def na7S(hc:Witness C a)(i:Fin 4):=
 poleDivOfSet hc ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
theorem neo6(hc:Witness C a)(i:Fin 4)(v:Place (RatFunc L) (na1L hc)):
  na7S hc i v =
   ((max 0 (-Place.ord (RatFunc L) (na1L hc) v (evalFX hc (MvPolynomial.X i)))).toNat:ℤ):=by
 classical
 let S:=({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
 have hs:S.toFinite.toFinset={0,Finsupp.single i 1}:=by ext;simp[S]
 have ho:Place.ord (RatFunc L) (na1L hc) v 1=0:=by simp[Place.ord]
 unfold na7S
 rw[poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
 simp[MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable{E:Type*} [Field E][Algebra RatZ E][Algebra BaseField E]
variable[IsScalarTower BaseField RatZ E]{y:Fin 3→E}
theorem nBA1(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d):
  Divisor.deg (RatFunc L) (na1L hd) (na7S hd 0) =
  Divisor.deg (RatFunc L) (na1L hc) (na7S hc 1):=by
 obtain⟨e,_,ho,he⟩:=exists_place_equiv_of_ringEquiv (nc56 hc hd)
 have hv (P:Place (RatFunc L) (na1L hc)):na7S hd 0 (e P)=na7S hc 1 P:=by
  rw[neo6,neo6,←nl1X hc hd,ho]
 have hs:(na7S hd 0).support=(na7S hc 1).support.map e.toEmbedding:=by
  ext Q
  simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine⟨e.symm Q,?_,e.apply_symm_apply Q⟩
    rwa[←hv,e.apply_symm_apply]
  · rintro ⟨P,hP,rfl⟩
    rwa[hv]
 unfold Divisor.deg
 rw[Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
 exact Finset.sum_congr rfl fun P _=>by simp only[Equiv.toEmbedding_apply,hv,he]
variable{Ω σ:Type*} [Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra Ω E][IsScalarTower BaseField Ω E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.nu8x(h:Ready Ω y S)(c:Chart J g y)
  (ht:Transcendental BaseField (y 1))
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)(hx:y 1∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):PoleBound (curve y) 1 H:=by
 have h':=h.flip ht
 obtain⟨d,hd⟩:=(reviseCore h'.core).witness
 have hp:=h'.pole72 c.flip hv hx hle d hd
 intro a hc
 exact(nBA1 hc hd).symm.trans_le hp
end
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 nag8 nbf8 nb6d)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable{Ω E σ:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E][Normal BaseField Ω]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{W:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
variable[Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
variable[Algebra RatZ (FieldOf Ω)][IsScalarTower RatZ (FieldOf Ω) E][Module.Finite (FieldOf Ω) E]
variable{r:I→K}{G F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Data.jet72{keep:Keep}{s:Cap4}(c:Data J g y (point4 keep G) Γ)
  (h:Quartz72.Input r G t B V F a w)(hΓ:Γ⊆t){k:ℕ}(hFloor:B.natDegree-a≤k)(hTop:k≤5566)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)
  (h0:Transcendental BaseField (y 0))
  (hk:Admissible keep s)(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178286 (131071+k) s<129*p7000)
  (hy:∀i,y i=0∨Finsupp.single i 1∈Quartz71.Census.Slice s)
  (hW:Good W)(hw:∀m∈Quartz71.Census.Slice s,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178286 (131071+k) s:ℚ)*mixed J [W]:=by
 rcases c.alternative hv hn h0 (nb6d ..) (nbf8 ..) hy hW hw hspan
  with hl|hr
 · have hmin:(89000:ℚ)≤Kcost1 178286 (131071+k) s:=by
    exact_mod_cast (le_max_left _ _:89000≤Kcost1 178286 (131071+k) s)
   have hh:=mixed_nonneg (l:=[W]) (I:=J) (by simpa[ProperList] using hW) c.small
   linarith only[hl,hh,mul_le_mul_of_nonneg_right hmin hh]
 · have he:=h.spanning hΓ (k:=k) hFloor hTop ⟨keep.first,keep.second⟩ hk hch hp heps (reviseCore hr.core) hr.spans c.evaluation
   push_cast at he
   refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
   apply realize_support
   rw[←slice_flat]
   rintro _ ⟨m,hm,rfl⟩
   rw[window_eval]
   exact hw _ hm
theorem Data.nw4B{U T:Submodule Ω (MvPolynomial σ Ω)}{b:ℕ}
  (c:Data J g y (rectPoint G) Γ)(h:Quartz72.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)(hb:1≤b)
  (h0:Transcendental BaseField (y 0))(h1:Transcendental BaseField (y 1))(h2:y 2=0)
  (hU:Good U)(hu:y 0∈U.map g.toLinearMap)(hT:Good T)(ht:y 1∈T.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y (Rectangle 1158 b)):
  (10000:ℚ)*Γ.card≤89000*(1158*mixed J [U]+b*mixed J [T]):=by
 obtain⟨M,hm,he,hw⟩:=rectangle_system 1158 b c.small hU hu hT ht
 have hy (i:Fin 3):y i=0∨Finsupp.single i 1∈Rectangle 1158 b:=by
  fin_cases i
  · exact .inr (by simp[Rectangle])
  · exact .inr (by simp[Rectangle,hb])
  · exact .inl h2
 rcases c.alternative hv hn h0 (by simp[Rectangle]) (rectangle_finite 1158 b) hy hm hw hspan
  with hl|hr
 · rw[he] at hl
   norm_num at hl
   linarith only[hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
 · obtain⟨H,hH⟩:=mixed_nat hU c.small
   obtain⟨n,hn⟩:=mixed_nat hT c.small
   rw[hH,hn]
   exact_mod_cast h.rectangle hΓ (reviseCore hr.core) hr.spans (hr.pole72 c.toChart hU hu hH.le)
    (hr.nu8x c.toChart h1 hT ht hn.le) c.evaluation
end
end Iris71.Physical
end
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def naf3(g:Decoders)(w:K)(t:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (B V:Polynomial K) (F:Decoders) (a:ℕ),
  Chord r g t B V F a w∧(∀z∈t,178286≤(marks r (g z)).card)∧(a+924≤B.natDegree∧1108≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h
variable{g:Decoders}{w:K}{t:Finset K}{h:ℕ}
theorem naf3.input(p:naf3 g w t h)(hl:1108≤h)(hu:h≤5566):
  ∃r B V F a,Quartz72.Input r g t B V F a w∧B.natDegree-a≤h:=by
 obtain⟨r,B,V,F,a,hc,hh,he⟩:=p
 exact⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end
section
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 nag8)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre.nbM5(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:naf3 G w t h)(hl:1108≤h)(hh:h≤5566)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178286 (131071+h) s<129*p7000)
  {W:System}(hW:Good W)
  (hw:∀m∈Quartz71.Census.Slice s,Physical.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178286 (131071+h) s:ℚ)*mixed J [W]:=by
 obtain⟨r,B,V,F,a,hI,he⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply with_seed E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental BaseField (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
 exact(hf.jet_data hd hz hs (pick s)).jet72 hI hΓ he hh hs (by exact_mod_cast hn) h0
  (pick_ok s) hch hp heps (pick_coords f hch hp) hW hw hspan
theorem Fibre.nw4C(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (ht:Nonconstant J 4)(hz:On G w J Γ)(p:naf3 G w t h)
  (hl:1108≤h)(hh:h≤5566)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){b:ℕ}(hb:1≤b)
  (hspan:∀q,aeval (R:=Generic 1) (pair f w) q ∈
   space (Generic 1) (pair f w) (Rectangle 1158 b)):
  (10000:ℚ)*Γ.card≤89000*(1158*mixed J [U]+b*lineR J):=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply with_seed E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental BaseField (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
 have h1:Transcendental BaseField (conjugate f w):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (conjugate_trans hf.vanish ht w)
 exact(hf.rect_data hd hz hs).nw4B hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
  (varied_good _) (value_mem f) (box_good ..) (conjugate_mem f w) hspan
theorem Fibre.nkR9(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:naf3 G w t h)(hl:1108≤h)(hh:h≤5566)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178286 (131071+h) s<129*p7000){q:ℕ}
  (hD:s.1≤q)(hW:88024*s.2.2.2≤28896*q)
  (hspan:∀p,aeval (R:=Generic 1) (jet f (pick s)) p ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178286 (131071+h) s:ℚ)*(q*lineH J):=
 (hf.nbM5 hd hu hz p hl hh hΓ hn hch hp heps (frame_good ..) (frame_value f s) hspan).trans
  (mul_le_mul_of_nonneg_left (frame_degree hd hD hW) (Nat.cast_nonneg _))
end
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Chamber4 nag8)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Polynomial
variable{E D:Type} [Field E][Field D][Algebra D E][Module.Finite D E]
variable{J:Ideal R} [Algebra Ω E][Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
variable[Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre.nz8g(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:naf3 G w t h)(hl:1108≤h)(hh:h≤5566)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1159):
  (Γ.card:ℚ)≤(51531/5)*lineH J:=by
 obtain⟨he,hK⟩:=Quartz72.Curve.cost_rectangle
  ((Quartz72.Curve.lam_mono (T:=178286) (L0:=(1158,0,0,0))
   (show 131071+h≤136637 by omega)).trans (by decide))
 have hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1158,0,0,0))) q ∈
   space (Generic 1) (jet f (pick (1158,0,0,0))) (Quartz71.Census.Slice (1158,0,0,0)):=by
  have hy:jet f (pick (1158,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
  rw[hy]
  exact scalar_caps (d:=1158) hs
 have h₀:0≤lineH J:=div_nonneg
  (mixed_nonneg (l:=[«Y»]) (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd)
  (by norm_num)
 have h₁:=hf.nkR9 hd hu hz p hl hh hΓ hn (by unfold Chamber4;decide) (by decide)
  he (q:=1158) le_rfl (by decide) hspan
 have hk:(Kcost1 178286 (131071+h) (1158,0,0,0):ℚ)≤89000:=by exact_mod_cast hK
 norm_num at h₁
 linarith only[h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable{w:K}{G:Decoders}{Γ t:Finset K}{h d u:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem naf3.value_price(p:naf3 G w t h)(hl:1108≤h)(hh:h≤5566)
  (hΓ:Γ⊆t){P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:Iris71.Rect.Grid P d u)
  (hd:1≤d)(hu:1≤u)(ht:u≤448)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  (Γ.card:ℚ)≤89/10*u*d+u:=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 obtain⟨c,hc,h⟩:=to_labels hP hg hv
 rcases eq_or_lt_of_le hu with he|he
 · subst u
   have hd':=(build_grid c).1
   have hn:=hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
    ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
    (fun z hz=>(linear_eval (c:=c) _ _).trans (h z hz))
   have h₁:(Γ.card:ℚ)<7*d:=by exact_mod_cast hn
   rw[Nat.cast_one]
   linarith only[h₁,show(0:ℚ)≤d from Nat.cast_nonneg _]
 · obtain⟨h₀,h₁,h₂,h₃⟩:=pack_degree c
   apply law_le he
   apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
   intro z hz
   rw[pack_eval]
   exact h z hz
end
end Iris71.Geo
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor
theorem Survey.cross(ss:Survey N G C E p tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:LayerData threeSlots (rest orderBoth limits)
   (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact transverse_rank (ss.box t) hr q u
theorem Survey.synchronized(ss:Survey N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData threeSlots (rest orderBoth limits)
    (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:LayerData fourSlots (rest orderS limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.layer i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end Iris71.Geo
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
section
local instance revInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem reverse_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 limits)
  (q:LayerData fourSlots (rest orderT limits)
   (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
  (p:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e):
  ((wt (seedF slots 1) f:ℚ)+1)/277200≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=LayerData.first_width (n:=2) alignT hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht p
 have ht₃:=unit4 (E:=fourSlots) (rest orderT limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderS limits) hb
 have hd:d 0=spaceMass 4 (rest orderT limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderS limits):=p.volume
 have hi:orderS (.inl 0)=1:=rfl
 have hl:rest orderS limits 0=277199:=rfl
 have hi':orderT (.inl 0)=0:=rfl
 have hl':rest orderT limits 0=3611999:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (seedF slots 0) f:ℚ)≤3611999:=by
  exact_mod_cast (show wt (seedF slots 0) f≤3611999 from ((box_mem slots).mp (hv hf)).2.2 0)
 have h₁:(wt (seedF slots 1) f:ℚ)≤277199:=by
  exact_mod_cast (show wt (seedF slots 1) f≤277199 from ((box_mem slots).mp (hv hf)).2.2 1)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem reverse_rank
  (hv:U≤boxSpace slots Ω 88021 28892 limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((limits u:ℚ)+1)))
  (q:LayerData fourSlots (rest orderT limits)
   (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
  (p:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 1) (generic slotsT Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (multiple c V)≤(wt (seedF slots 1) f+1) *
   finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)):=by
  rw[rank_multiple_eq hc,lift_multiple,
   rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
  have hh:=alignT.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignT.box_le hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':rest orderT limits 0=3611999:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,limits] at hh ⊢
 linarith only[hh]
end
section
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor
theorem Survey.reverseSynchronized(ss:Survey N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:LayerData fourSlots (rest orderT limits)
    (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
    (u:LayerData fourSlots (rest orderS limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.right.layer i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.layer i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,reverse_rank (ss.box t) hm q u⟩
end
end Iris71.Geo
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance shadowInf:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f F:R}{r:ℚ}{d:ℕ→ℕ}
/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def faceLoss(f:R):ℚ:=
 3/4*(staticFee slots f/spaceVolume)+(wt (seedF slots 1) f:ℚ)*88024/(4*277200)
variable{N:Net Ω (Fin 5)}{C D:ℕ}{z k:ℚ}
local notation "unitC" => Atlas71.Physical.factor
/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def Shadow(N:Net Ω (Fin 5))(C:ℕ)(z k:ℚ):Prop:=
 ∀{t:ℕ} {r:ℚ} {d:ℕ→ℕ},t≤N.T →
 ∀p:LayerData fourSlots (rest orderS limits)
  (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
  p.four.r₁≤1-k*((t:ℚ)/unitC C-z)
end Iris71.Geo
end
end
section
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
theorem Board.fixed_moment{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
  (h:Board N C E (val p.gap) U₀ M ax u)(ss:Survey N G C E p tab)(l₀:Lens τ ι ν)
  {Q:Motion}(hc:l₀.Compatible Q E)
  (hz:Lens.Invoices Q U₀ M (fun i=>(u i).N))
  (filter:Family→Bool)(f:Entry→ℚ)(hb:filter .base=false)
  (hn:∀i∈U₀,0≤f (u i))
  (ha:∀i∈U₀,M i≠ ⊥ → f (u i)=l₀.bill E (ax i) (M i))
  (hp:∀i∈U₀,(u i).family≠ .base→Q.f*f (u i)≤(u i).N)
  (hg:∀i∈U₀,filter (u i).family→l₀.Screen Q (M i)):
  l₀.FixedSource N C Q tab U₀ (fun i=>if filter (u i).family then f (u i) else 0)
   (fun i=>(u i).t) (fun i=>(u i).N):=by
 have hne (i:κ) (hi:i∈U₀) (he:filter (u i).family):M i≠ ⊥ := by
  intro h₀
  rw[((h.has i hi).zero h₀).1,hb] at he
  contradiction
 apply l₀.source_fixed (M:=M) (ax:=ax) ss.weights ss.scale hc ss.box _ _ _ _ _ hz
 · intro i hi;split;exact hn i hi;exact le_rfl
 · exact fun i hi=>(Dual.val_nn _).trans (h.has i hi).basic.time
 · intro i hi
   split
   next he=>exact hp i hi (by intro he';rw[he',hb] at he;contradiction)
   rw[mul_zero]
   exact(h.has i hi).basic.samples
 · intro i hi hn' j hj hm
   split at hn'<;>[skip;contradiction]
   split at hm<;>[skip;contradiction]
   exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
    (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
 intro i hi hn'
 split at hn'<;>[skip;contradiction]
 have he:filter (u i).family:=by assumption
 have hm:=hne i hi he
 rw[ite_eq_left he]
 exact⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end
section
variable{Q:Motion}{t₀ b₀:ℚ}
theorem Survey.linkG(ss:Survey N G C E p tab)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hp:firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
  (h:baseLens.FixedSource N C Q tab U₀ w t count):
  Q.Linked ℕ 3 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.synchronized hi hR
 exact⟨u.four,q.three,hp i hi hR j f hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.base q.three hc,
  h.layer I hI hpos i hi hR j d hj he q⟩
theorem Survey.linkH(ss:Survey N G C E p tab)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hp:firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
  (h:firstPane.lens.FixedSource N C Q tab U₀ w t count):
  Q.Linked ℕ 4 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,u⟩:=ss.left.layer i hi hR
 exact⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.left,
  h.layer I hI hpos i hi hR j d hj he u⟩
theorem Survey.linkJ(ss:Survey N G C E p tab)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hp:firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
  (h:secondPane.lens.FixedSource N C Q tab U₀ w t count):
  Q.Linked ℕ 5 tab U₀ w t count t₀ (val p.gap) b₀ x:=by
 refine⟨h.nonneg,h.time,h.price,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reverseSynchronized hi hR
 exact⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
  by have hu:=hSh hj u;rwa[he] at hu,.right q.four hc,
  h.layer I hI hpos i hi hR j d hj he q⟩
theorem Board.linked_sources(h:Board N C E (val p.gap) U₀ M ax u)
  (ss:Survey N G C E p tab)
  (hs:Lens.Invoices p.G U₀ M (fun i=>(u i).N))
  (hL:∀i∈U₀,Dual.Local c D₁ (u i))
  (htot:(∑i∈U₀,(u i).Q)≤x)
  (hSh:Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
  (hr:firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x):
  Dual.LinkedSources ℕ p c D₁ U₀ u tab x:=by
 have r:=ss.recipe
 have hH:=invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 have hh:=invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
 refine⟨h.sources ss hs hL htot (hr.pressure ss.left),?_,?_,?_,?_,?_⟩
 · apply ss.linkG hSh hr
   exact h.fixed_moment ss baseLens r.G hs Family.strongG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg) (fun i hi=>(h.has i hi).kind.sG r)
 · apply ss.linkH hSh hr
   exact h.fixed_moment ss firstPane.lens (r.H firstPane) hH Family.strongH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh) (fun i hi=>(h.has i hi).kind.sH r)
 · apply ss.linkJ hSh hr
   exact h.fixed_moment ss secondPane.lens (r.H secondPane) hH Family.strongJ Entry.J rfl
    (fun i hi=>(h.has i hi).basic.reverse) (fun i hi=>(h.has i hi).reverse)
    (fun i hi=>(h.has i hi).priceJ r.fh) (fun i hi=>(h.has i hi).kind.sJ r)
 · apply ss.linkG hSh hr
   exact h.fixed_moment ss baseLens r.g hg Family.useG Entry.G rfl
    (fun i hi=>(h.has i hi).basic.degree) (fun i hi=>(h.has i hi).degree)
    (fun i hi=>(h.has i hi).priceG r.fg') (fun i hi=>(h.has i hi).kind.g r)
 · apply ss.linkH hSh hr
   exact h.fixed_moment ss firstPane.lens r.h hh Family.useH Entry.H rfl
    (fun i hi=>(h.has i hi).basic.height) (fun i hi=>(h.has i hi).height)
    (fun i hi=>(h.has i hi).priceH r.fh') (fun i hi=>(h.has i hi).kind.h r)
end
end Iris71.Geo
end
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Koala73.Inlet7101
set_option autoImplicit false
open MvPolynomial Finset Matrix Geometry Window
open scoped Classical
variable{K σ ι:Type*} [Field K]{e d k n m:ℕ}{T:Finset ι}{v c:ι→K}
variable{a:σ→K}{p:ι→MvPolynomial σ K}
variable{B:MvPolynomial σ K}{G:ℕ→MvPolynomial σ K}{w:σ→ℕ}
set_option maxHeartbeats 1500000
section
def twist(k:ℕ)(v:ι→K)(p:ι→MvPolynomial σ K):=fun x=>C (v x^k)*p x
theorem shifted(i j:Fin e):
  raw e T v (twist k v p) i j =
  raw (e+k) T v p ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩:=by
 simp only[raw,of_apply,twist,pow_add,map_mul,mul_assoc]
def lo(e k i:ℕ):=row (e-k) (i-k)
def hi(e k j:ℕ):=col (e-k) j
def mat(d e k:ℕ)(T:Finset ι)(v c:ι→K)(B:MvPolynomial σ K)
  (G:ℕ→MvPolynomial σ K):=
 Matrix.of fun i j:Fin e=>entry d T v c B G i.val (j.val+k) (lo e k i.val+hi e k j.val)
theorem span(hk:k≤e):
  (∑i:Fin e,lo e k i.val) + ∑j:Fin e,hi e k j.val=spanCost (e-k):=by
 unfold spanCost
 rw[Fin.sum_univ_eq_sum_range (lo e k),Fin.sum_univ_eq_sum_range (hi e k),
  Fin.sum_univ_eq_sum_range (row (e-k)),Fin.sum_univ_eq_sum_range (col (e-k))]
 congr 1
 · conv_lhs=>arg 1;rw[show e=k+(e-k) by omega]
   rw[sum_range_add,sum_eq_zero (fun i hi=>by have:=mem_range.mp hi;unfold lo Window.row;omega),zero_add]
   exact sum_congr rfl fun i _=>by simp[lo]
 conv_lhs=>arg 1;rw[show e=e-k+k by omega]
 rw[sum_range_add,sum_eq_zero (s:=range k) (fun j _=>by unfold hi Window.col;omega),add_zero]
 rfl
theorem scale(hv:Function.Injective v)(hn:∀x∈T,v x≠0)
  (hk:k≤e)(ht:e+k+d≤T.card):
  (B^d)^e*(mat d e k T v c B G).det =
   B^(spanCost (e-k))*(raw e T v (twist k v (tests d v c B G))).det:=by
 let L:=raw e T v (twist k v (tests d v c B G))
 let M:=Matrix.of fun i j:Fin e=>B^(lo e k i.val)*L i j
 have hy:(B^d)•mat d e k T v c B G =
   Matrix.of fun i j:Fin e=>B^(hi e k j.val)*M i j:=by
  ext i j
  simp only[mat,M,L,Matrix.smul_apply,smul_eq_mul,of_apply,shifted]
  rw[entry_scale (e:=e+k) hv hn ht ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ _
   (by dsimp[lo,hi,Window.row,Window.col];omega),pow_add]
  ring
 apply_fun Matrix.det at hy
 rw[←span hk,pow_add]
 simp only[M,L,prod_pow_eq_pow_sum,Matrix.det_smul,Fintype.card_fin,
  Matrix.det_mul_row,Matrix.det_mul_column, ←mul_assoc] at hy
 rw[mul_comm (B ^ ∑i:Fin e,lo e k i.val)]
 exact hy
theorem local_order(hv:Function.Injective v)(hn:∀x∈T,v x≠0)
  (hk:k≤e)(ht:e+k+d≤T.card)(hb:eval a B≠0)
  (he:(T.filter (fun x=>eval a (tests d v c B G x)≠0)).card+m≤e):
  (mat d e k T v c B G).det∈thick a m:=by
 have hh:eval a ((B^d)^e)≠0:=by
  rw[map_pow,map_pow]
  exact pow_ne_zero _ (pow_ne_zero _ hb)
 apply Window.cancel hh
 rw[scale hv hn hk ht]
 apply Ideal.mul_mem_left
 apply raw_order
 refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) he
 intro x hx
 obtain⟨h,hx⟩:=mem_filter.mp hx
 exact mem_filter.mpr ⟨h,fun hz=>hx (by rw[twist,map_mul,hz,mul_zero])⟩
end
/- InletPrice71 -/
section
theorem price(hk:k≤e)(hB:WeightCap w n B)
  (hG:∀l≤d,WeightCap w (m+l*n) (G l)):
  WeightCap w (e*m+spanCost (e-k)*n) (mat d e k T v c B G).det:=by
 rw[det_apply']
 refine WeightCap.sum fun π _↦ ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=K))]
 refine WeightCap.scal ?_ _
 let r:Fin e→ℕ:=fun j↦lo e k (π j).val
 let u:Fin e→ℕ:=fun j↦hi e k j.val
 have he: ∑j:Fin e,(m+(r j+u j)*n)=e*m+spanCost (e-k)*n:=by
  rw[←span hk];unfold r u
  rw[sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←sum_mul,
   sum_add_distrib,Equiv.sum_comp π (fun j:Fin e↦lo e k j.val)]
 rw[←he]
 exact WeightCap.prod fun i _↦entry_cost hB hG _ _ _
end
end Koala73.Inlet7101
end
end
section
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Koala73.Geometry.Lough
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Window Inlet7101
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem missing_test{T:Finset ι}{x:σ→k}{e:ℕ}
  (hv:Function.Injective v)(hn:∀i∈T,v i≠0)
  (ht:e+450+d≤T.card)(hb:eval x B≠0)
  (H:Finset ι)(he:∀i∈T,eval x (tests d v r B G i)=0↔i∈H):
  (mat d e (min e 450) T v r B G).det∈thick x (e-(T \ H).card) ∧
  ((T \ H).card=e→eval x (mat d e (min e 450) T v r B G).det≠0):=by
 have he':T.filter (fun i=>eval x (tests d v r B G i)≠0)=T \ H:=by
  ext i
  rw[mem_filter,Finset.mem_sdiff]
  exact and_congr_right fun hi=>not_congr (he i hi)
 constructor
 · by_cases heq:(T \ H).card≤e
   · apply local_order hv hn (min_le_left ..) (by omega) hb
     rw[he']
     omega
   · rw[Nat.sub_eq_zero_of_le (by omega)]
     exact in_thick.mpr fun _ h=>by omega
 · intro heq
   have hs:=congrArg (eval x)
    (Inlet7101.scale (e:=e) (k:=min e 450) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
   rw[map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
   intro h
   rw[h,mul_zero] at hs
   refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
   rw[←heq,←he']
   congr 1
   exact filter_congr fun i hi=>by simp[twist,pow_ne_zero _ (hn i hi)]
theorem test_weight(v r:ι→k)(hv:Function.Injective v)
  (hn:∀i∈S,v i≠0)(hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests d v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤d,WeightCap w (m+l*n) (G l))
  {T:Finset ι}(ht:T⊆S)
  {e : ℕ} (hsize : e+450+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
  ∃g:R,g∉P∧WeightCap w (e*m+spanCost (e-min e 450)*n) g ∧
   ∀y∈c,g∈thick (j y) (e-(T \ A y).card):=by
 have hi (y : «Z») (hy : y ∈ c) :=
  missing_test hv (fun i h=>hn i (ht h)) hsize (hb y hy)
   (A y) (v:=v) (r:=r) (G:=G) (fun i h=>he y hy i (ht h))
 exact⟨_,fun hh=>(hi z hz).2 hmiss (hon _ hh z hz),Inlet7101.price (min_le_left ..) hc hg,fun y hy=>(hi y hy).1⟩
end Koala73.Geometry.Lough
end
end
/- QuoinMix71 -/
section
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit(p:ℚ):=
 if p≤μ then ρ*(p-μ) else if p≤Λ then ρ*(p-μ)/(1-p) else p-μ
def debit(p:ℚ):=η₀*max (p-Λ) 0
def loss(p:ℚ):=max (μ-p) 0
theorem average{p:ℚ}(hl:0≤p)(hp:p≤1):
  ρ*(p-μ)≤(1-p)*credit p+p*debit p:=by
 unfold credit debit
 split_ifs with h h'
 · rw[max_eq_right (by linarith:p-Λ≤0)]
   nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
 · rw[max_eq_right (by linarith:p-Λ≤0),mul_div_cancel₀ _ (by linarith:1-p≠0)]
   linarith
 · rw[max_eq_left (by linarith:0≤p-Λ)]
   nlinarith [mul_nonneg (by linarith:0≤p-Λ) (by linarith:0≤η₀*p-(p-μ))]
theorem credit_low{p:ℚ}(h:p≤μ):credit p= -ρ*loss p:=by
 rw[credit,ite_eq_left h,loss,max_eq_left (by linarith:0≤μ-p)]
 ring
theorem credit_bound(p:ℚ):credit p≤p-μ+Λ*loss p:=by
 by_cases h:p≤μ
 · rw[credit_low h,loss,max_eq_left (by linarith:0≤μ-p)]
   linarith
 rw[loss,max_eq_right (by linarith:μ-p≤0),mul_zero,add_zero,credit,ite_eq_right h]
 split_ifs with h'
 · rw[div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤p-μ) (by linarith:0≤Λ-p)]
 · exact le_rfl
theorem credit_l{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:p≤t):
  (1-t)*credit p≤ρ*(t-μ):=by
 unfold credit
 split_ifs with h h'
 · have hn:=mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤1-t)
    (by linarith:ρ*(p-μ)≤0)
   linarith
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   linarith
 · linarith
theorem credit_r{p t:ℚ}(hm:μ≤t)(ht:t≤Λ)(hp:t≤p):
  (1-t)*credit p≤α₀*(p-μ)-(Λ-μ)*(t-μ):=by
 unfold credit
 split_ifs with h h'
 · have:p=μ:=by linarith
   have:t=μ:=by linarith
   subst p t
   norm_num
 · rw[←mul_div_assoc,div_le_iff₀ (by linarith:0<1-p)]
   nlinarith [mul_nonneg (by linarith:0≤Λ-p) (by linarith:0≤p-t)]
 · nlinarith [mul_nonneg (by linarith:0≤t-μ) (by linarith:0≤p-Λ)]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{x r y l u a c v t:ℚ}
theorem test_bound(hx:0≤x)(hx':x≤80/1000)
  (hl:0≤l)(hl':l≤156/1000)
  (h:μ-x-l-(μ-y-((γ₀+x)*μ+r)-(Λ*l+u))≤κ₀*(μ-x-l-450/N₀)^2+ε₀):
  r+u<404/1000*x-y+2*κ₀*l*x:=by
 linarith only[h,hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low(hx:0≤x)(ha:0≤a)(ha':a≤156/1000)
  (hv:(136954/262144)*v≤(γ₀+x)*(a-v))(hc:c≤r+v-ρ*a):
  c≤r+203/1000*x:=by
 have hp:0<α₀+x:=by linarith
 apply(mul_le_mul_iff_right₀ hp).mp
 linarith only[hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
  mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small(hx:0≤x)(hy:0≤y)
  (hr:r<404/1000*x-y)(ht:(γ₀+x)*(t-μ)≤r):t≤Λ:=by
 by_contra! hn
 linarith only[hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
  (by linarith:0≤γ₀+x)]
theorem extra_high(hx:0≤x)(hx':x≤80/1000)(hy:0≤y)
  (hr:r<404/1000*x-y)(hm:μ≤t)(ht:(γ₀+x)*(t-μ)≤r)
  (hc:(1-t)*c≤α₀*r+((136954/262144)*ρ-(Λ-μ)*(γ₀+x))*(t-μ)):
  c≤r+203/1000*x:=by
 have h:t≤Λ:=threshold_small hx hy hr ht
 have hs:0<γ₀+x:=by linarith
 have h0:0≤r:=le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
 have h1:0≤(136954/262144)*ρ-(Λ-μ)*(γ₀+x):=by linarith
 have h2:(γ₀+x)*(1-t)*c≤ρ*(α₀+x)*r:=by
  linarith only[mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
 have h3:ρ*(α₀+x)≤3/2*((γ₀+x)*(1-t)):=by linarith only[hx,hy,hr,ht]
 have h4:c≤3/2*r:=by
  apply(mul_le_mul_iff_right₀ (mul_pos hs (by linarith:0<1-t))).mp
  linarith only[h2,mul_le_mul_of_nonneg_right h3 h0]
 linarith
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def frac(s:Finset ι):ℚ:=s.card/N₀
def part(s:Finset ι)(f:ι→ℚ):ℚ:=(∑i∈s,f i)/N₀
theorem frac_nonneg(s:Finset ι):0≤frac s:=by unfold frac;positivity
theorem frac_sdiff(h:s⊆b):frac (b \ s)=frac b-frac s:=by
 unfold frac
 rw[card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff(h:s⊆b)(f:ι→ℚ):part (b \ s) f=part b f-part s f:=by
 unfold part
 rw[sum_sdiff_eq_sub h,sub_div]
theorem part_const(s:Finset ι)(q:ℚ):part s (fun _=>q)=frac s*q:=by
 unfold part frac
 rw[sum_const,nsmul_eq_mul]
 ring
theorem part_add(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i+g i)=part s f+part s g:=by
 unfold part
 rw[sum_add_distrib,add_div]
theorem part_sub(s:Finset ι)(f g:ι→ℚ):
  part s (fun i=>f i-g i)=part s f-part s g:=by
 unfold part
 rw[sum_sub_distrib,sub_div]
theorem part_mul(s:Finset ι)(q:ℚ)(f:ι→ℚ):
  part s (fun i=>q*f i)=q*part s f:=by
 unfold part
 rw[←mul_sum,mul_div_assoc]
theorem part_mono(h:∀i∈s,f i≤g i):part s f≤part s g:=
 div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset(h:s⊆b)(hf:∀i∈b,0≤f i):part s f≤part b f:=
 div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _=>hf i hi) (by norm_num)
theorem part_pos(h:∀i∈s,0≤f i):0≤part s f:=
 div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr(h:∀i∈s,f i=g i):part s f=part s g:=by
 unfold part
 rw[sum_congr rfl h]
theorem pick_bottom(p:ι→ℚ){k:ℕ}(hk:0<k)(h:k≤b.card):
  ∃s⊆b,s.card=k∧ ∃t:ℚ,(∀i∈s,p i≤t)∧(∀i∈b \ s,t≤p i):=by
 obtain⟨s,hs,hmin⟩:=exists_min_image (b.powersetCard k) (fun r=> ∑i∈r,p i)
  (powersetCard_nonempty.mpr h)
 obtain⟨hs,hk'⟩:=mem_powersetCard.mp hs
 obtain⟨j,hj,hmax⟩:=exists_max_image s p (card_pos.mp (by omega))
 refine⟨s,hs,hk',p j,hmax,fun i hi=> ?_⟩
 obtain⟨hib,his⟩:=mem_sdiff.mp hi
 have hi':i∉s.erase j:=fun ht=>his (mem_of_mem_erase ht)
 have ht:insert i (s.erase j)∈b.powersetCard k:=by
  apply mem_powersetCard.mpr
  refine⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
  rw[card_insert_of_notMem hi',card_erase_of_mem hj]
  omega
 specialize hmin _ ht
 rw[sum_insert hi'] at hmin
 linarith [sum_erase_add s p hj]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem pick_top(h:frac b≤229/1000)(hf:∀i∈b,0≤f i):
  ∃s⊆b,frac s≤156/1000∧η₀*part b f≤part s f:=by
 by_cases hb:b.card=0
 · rw[card_eq_zero.mp hb] at *
   exact⟨∅,Subset.rfl,by norm_num[frac],by simp[part]⟩
 let k:=(681*b.card+999)/1000
 have hk:0<k:=by unfold k;omega
 obtain⟨s,hs,hc,t,hs',ho'⟩:=pick_bottom (fun i=> -f i) hk (b:=b) (by unfold k;omega)
 have hs1:681*b.card≤1000*s.card:=by unfold k at hc;omega
 have hs2:1000*s.card≤681*b.card+999:=by unfold k at hc;omega
 have hs3:681*(b.card:ℚ)≤1000*s.card:=by exact_mod_cast hs1
 have hs4:1000*(s.card:ℚ)≤681*b.card+999:=by exact_mod_cast hs2
 have hq:η₀*frac b≤frac s:=by unfold frac;linarith
 refine⟨s,hs,by unfold frac at *;linarith,?_⟩
 let r:=max (-t) 0
 have h1:part s (fun _=>r)≤part s f:=part_mono fun i hi=>
  max_le (by linarith [hs' i hi]) (hf i (hs hi))
 have h2:part (b \ s) f≤part (b \ s) (fun _=>r):=part_mono fun i hi=>
  le_max_of_le_left (by linarith [ho' i hi])
 rw[part_const] at h1
 rw[part_const,part_sdiff hs,frac_sdiff hs] at h2
 linarith only[h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _:0≤r)]
def hot(p:ι→ℚ)(b:Finset ι):=b.filter fun i=>Λ<p i
theorem remove_hot(h:frac (hot p b)≤229/1000):
  ∃s⊆b,frac s≤156/1000∧Λ*frac s+part b (fun i=>debit (p i))≤part s p:=by
 let f (i:ι):=p i-Λ
 have hh:∀i∈hot p b,0≤f i:=
  fun i hi=>sub_nonneg.mpr (mem_filter.mp hi).2.le
 obtain⟨s,hs,hs',hf⟩:=pick_top h hh
 refine⟨s,hs.trans (filter_subset _ _),hs',?_⟩
 have he:part (hot p b) f=part b (fun i=>max (p i-Λ) 0):=by
  unfold part hot f
  rw[sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs with h'
  · exact(max_eq_left (by linarith:0≤p i-Λ)).symm
  · exact(max_eq_right (by linarith:p i-Λ≤0)).symm
 rw[he] at hf
 unfold f at hf
 rw[part_sub,part_const] at hf
 unfold debit
 rw[part_mul]
 linarith
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
variable{x r y t:ℚ}
 (hs:s⊆b)(hc:frac s=(136954/262144))(ho:frac (b \ s)=γ₀+x)
 (hr:part (b \ s) (fun i=>p i-μ)=r)
 (hl:∀i∈s,p i≤t)(hh:∀i∈b \ s,t≤p i)
 (hx:0≤x)(hx':x≤80/1000)(hy:0≤y)(hr':r<404/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit(ht:t≤μ)(ha:part b (fun i=>loss (p i))≤156/1000):
  part b (fun i=>credit (p i))≤r+203/1000*x:=by
 let L i:=loss (p i)
 let C i:=credit (p i)
 have h1:part s (fun _=>μ-t)≤part s L:=
  part_mono fun i hi=>le_max_of_le_left (by linarith [hl i hi])
 have h2:part (b \ s) L≤part (b \ s) (fun _=>μ-t):=
  part_mono fun i hi=>max_le (by linarith [hh i hi]) (by linarith)
 rw[part_const,hc] at h1
 rw[part_const,ho] at h2
 have he:part s C=part s (fun i=> -ρ*L i):=
  part_congr fun i hi=>credit_low ((hl i hi).trans ht)
 rw[part_mul] at he
 have hg:part (b \ s) C≤part (b \ s) (fun i=>p i-μ+Λ*L i):=
  part_mono fun i _=>credit_bound _
 rw[part_add,hr,part_mul,part_sdiff hs C] at hg
 apply extra_low (a:=part b L) (v:=part (b \ s) L) hx
  (part_pos fun _ _=>le_max_right _ _) ha
 · linarith only[part_sdiff hs L,h2,mul_le_mul_of_nonneg_left h1
    (by linarith:0≤γ₀+x),congrArg (fun q=>(γ₀+x)*q) (part_sdiff hs L)]
 · change part b C≤_
   linarith only[he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit(ht:μ≤t):
  part b (fun i=>credit (p i))≤r+203/1000*x:=by
 have hm:part (b \ s) (fun _=>t-μ)≤part (b \ s) (fun i=>p i-μ):=
  part_mono fun i hi=>sub_le_sub (hh i hi) le_rfl
 rw[part_const,ho,hr] at hm
 have h:=threshold_small hx hy hr' hm
 have h1:part s (fun i=>(1-t)*credit (p i))≤part s (fun _=>ρ*(t-μ)):=
  part_mono fun i hi=>credit_l ht h (hl i hi)
 have h2:part (b \ s) (fun i=>(1-t)*credit (p i)) ≤
   part (b \ s) (fun i=>α₀*(p i-μ)-(Λ-μ)*(t-μ)):=
  part_mono fun i hi=>credit_r ht h (hh i hi)
 rw[part_mul,part_const,hc] at h1
 rw[part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
 apply extra_high hx hx' hy hr' ht hm
 linarith only[h1,h2]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
def Pass(w b:Finset ι)(p:ι→ℚ):Prop:=
 ∀s⊆b,s.card=136954→ ∀m⊆w \ b,
  frac m-(part s p+part m p)≤κ₀*(frac m-450/N₀)^2+ε₀
def score(w b:Finset ι)(p:ι→ℚ):=
 part b (fun i=>credit (p i))+part (w \ b) (fun i=>debit (p i))
theorem label_bound(hw:w.card=262144)(hb:b⊆w)
  (hmin:178363≤b.card)(hmax:b.card≤199324)
  (ha:part w (fun i=>loss (p i))≤156/1000)
  (hh:frac (hot p w)≤229/1000)
  (hy:part w p≤μ)(htest:Pass w b p):
  score w b p<Λ*(μ-frac (w \ b))-(μ-part w p):=by
 obtain⟨s,hs,hs',t,hl,hh'⟩:=pick_bottom p (b:=b)
  (by norm_num:0<136954) (by omega)
 let x:=μ-frac (w \ b)
 let y:=μ-part w p
 let r:=part (b \ s) (fun i=>p i-μ)
 have hw':frac w=1:=by norm_num[frac,hw]
 have hc:frac s=(136954/262144):=by norm_num[frac,hs']
 have hx:0≤x:=by
  unfold x
  rw[frac_sdiff hb,hw']
  unfold frac
  linarith [show(178363:ℚ)≤b.card by exact_mod_cast hmin]
 have hx':x≤80/1000:=by
  unfold x
  rw[frac_sdiff hb,hw']
  unfold frac
  linarith [show(b.card:ℚ)≤199324 by exact_mod_cast hmax]
 have ho:frac (b \ s)=γ₀+x:=by
  unfold x
  rw[frac_sdiff hb,hw',frac_sdiff hs,hc]
  ring
 have hr:part (b \ s) p=(γ₀+x)*μ+r:=by
  unfold r
  rw[part_sub,part_const,ho]
  ring
 have he (d:Finset ι) (hd:d⊆w \ b) (hd':frac d≤156/1000)
   (u:ℚ)(hu:Λ*frac d+u≤part d p):
   r+u<404/1000*x-y+2*κ₀*frac d*x:=by
  have hm:=htest s hs hs' _ (sdiff_subset (t:=d))
  rw[frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
  rw[part_sdiff hs] at hr
  apply test_bound hx hx' (frac_nonneg _) hd'
  rw[show μ-x=frac (w \ b) by unfold x;ring,show μ-y=part w p by unfold y;ring]
  linarith only[hm,hr,hu]
 have hr':r<404/1000*x-y:=by
  have hr0:=he ∅ (empty_subset _) (by norm_num[frac]) 0 (by simp[part,frac])
  simpa[frac] using hr0
 have hc':part b (fun i=>credit (p i))≤r+203/1000*x:=by
  rcases le_total t μ with ht|ht
  · exact low_hit hs hc ho (r:=r) rfl hl hh' hx ht
     ((part_subset hb (fun _ _=>le_max_right _ _)).trans ha)
  · exact high_hit hs hc ho (r:=r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
 have hhot:frac (hot p (w \ b))≤229/1000:=by
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
 obtain⟨d,hd,hd',hu⟩:=remove_hot hhot
 have hr2:=he d hd hd' _ hu
 change part b _+part (w \ b) _<Λ*x-y
 linarith only[hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable{ι:Type*} [DecidableEq ι]{s b w:Finset ι}{p f g:ι→ℚ}
theorem second(hw:w.card=262144)
  (h2:47888/100000≤part w (fun i=>2*p i-(p i)^2))
  (a:ℚ):
  part w (fun i=>(p i-a)^2)≤(2-2*a)*part w p+a^2-47888/100000:=by
 have h:=part_congr (s:=w) (f:=fun i=>(p i-a)^2)
  (g:=fun i=>(2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _=>by ring)
 rw[h,part_sub,part_add,part_mul,part_const,show frac w=1 by norm_num[frac,hw]]
 linarith
theorem moments(hw:w.card=262144)(hy:part w p≤μ)
  (h2:47888/100000≤part w (fun i=>2*p i-(p i)^2)):
  part w (fun i=>loss (p i))≤156/1000∧frac (hot p w)≤229/1000:=by
 constructor
 · have h:part w (fun i=>(8/10)*loss (p i))≤part w (fun i=>(p i-(μ+1/5))^2):=by
    apply part_mono
    intro i _
    unfold loss
    rcases le_total 0 (μ-p i) with hi|hi
    · rw[max_eq_left hi]
      linarith only[sq_nonneg (p i-μ+1/5)]
    · rw[max_eq_right hi,mul_zero]
      exact sq_nonneg _
   rw[part_mul] at h
   linarith only[hy,h,second hw h2 (μ+1/5)]
 · have h:part (hot p w) (fun _=>(Λ-21/100)^2)≤part w (fun i=>(p i-21/100)^2):=by
    apply le_trans _ (part_subset (filter_subset (fun i=>Λ<p i) w) (fun _ _=>sq_nonneg _))
    apply part_mono
    intro i hi
    exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
   rw[part_const] at h
   linarith only[hy,h,second hw h2 (21/100)]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
 wt : «Z» → ℚ
 nonneg:∀z∈c,0≤wt z
 atom:∀z∈c,wt z≤1/2000
 mass: ∑z∈c,wt z=1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const(a:ℚ):d.expect (fun _=>a)=a:=by
 rw[expect,←sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
 simp only[expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
 simp only[expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
 rw[expect,expect,mul_sum]
 apply sum_congr rfl
 intro i _
 ring
theorem mono(h:∀z∈c,f z≤g z):d.expect f≤d.expect g:=
 sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict(h:∀z∈c,f z<g z):d.expect f<d.expect g:=by
 have he:∃z∈c,0<d.wt z:=by
  by_contra! hn
  have:(∑z∈c,d.wt z)≤0:=sum_nonpos hn
  linarith [d.mass]
 obtain⟨z,hz,hp⟩:=he
 exact sum_lt_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
  ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
  d.expect (fun z=>part s (F z))=part s (fun i=>d.expect (fun z=>F z i)):=by
 unfold part expect
 simp only[div_eq_mul_inv,←mul_assoc,mul_sum]
 rw[←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss(i:ι):=d.expect (fun z=>if i∈b z then 0 else 1)
theorem domain(i:ι):0≤d.miss b i∧d.miss b i≤1:=by
 unfold miss
 constructor
 · conv_lhs=>rw[←d.const 0]
   apply d.mono
   intro z _
   split<;>simp
 · conv_rhs=>rw[←d.const 1]
   apply d.mono
   intro z _
   split<;>simp
theorem missing(s:Finset ι)(f:ι→ℚ):
  d.expect (fun z=>part (s \ b z) f)=part s (fun i=>d.miss b i*f i):=by
 let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
 have he (z : «Z») : part (s \ b z) f = part s (F z) := by
  have he':s \ b z=s.filter (fun i=>i∉b z):=by ext;simp
  unfold part F
  rw[he',sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h:i∈b z<;>simp[h]
 simp_rw [he]
 rw[d.exchange]
 apply part_congr
 intro i _
 unfold F miss
 rw[d.mul,mul_comm]
theorem count(s:Finset ι):
  d.expect (fun z=>frac (s \ b z))=part s (d.miss b):=by
 simpa only[part_const,mul_one] using d.missing b s (fun _=>1)
theorem hitting(s:Finset ι)(h:∀z∈c,b z⊆s)(f:ι→ℚ):
  d.expect (fun z=>part (b z) f)=part s (fun i=>(1-d.miss b i)*f i):=by
 have he:d.expect (fun z=>part (b z) f) =
   d.expect (fun z=>part s f-part (s \ b z) f):=by
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw[part_sdiff (h i hi)]
  ring
 rw[he,d.sub,d.const,d.missing,←part_sub]
 apply part_congr
 intro i _
 ring
end Law
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
 size:w.card=262144
 contained:∀z∈c,b z⊆w
 many:∀z∈c,178363≤(b z).card
 few:∀z∈c,(b z).card≤199324
 pair:∀z∈c, ∀y∈c,y≠z→(b z ∩ b y).card≤136504
namespace Codes
variable(h:Codes c w b)(d:Law c)
include h
theorem mean:part w (d.miss b)≤μ:=by
 rw[←d.count,←d.const μ]
 apply d.mono
 intro z hz
 unfold frac
 rw[card_sdiff_of_subset (h.contained z hz),h.size]
 have hc:(262144-(b z).card:ℕ)≤83781:=by have:=h.many z hz;omega
 linarith [show(((262144-(b z).card:ℕ):ℚ))≤83781 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
  47888/100000≤frac (w \ b z)+part (b z) (d.miss b):=by
 classical
 have h0:d.expect (fun y=>(125640/262144)-(if y=z then (125640/262144) else 0)) ≤
   d.expect (fun y=>frac (w \ b z)+frac (b z \ b y)):=by
  apply d.mono
  intro y hy
  split_ifs with e
  · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
  · have hm:=card_sdiff_add_card_inter (b z) (b y)
    have hi:=h.pair z hz y hy e
    have ht:=h.contained z hz
    have he:125640≤(w \ b z).card+(b z \ b y).card:=by
     rw[card_sdiff_of_subset ht,h.size]
     omega
    have he':(125640:ℚ)≤((w \ b z).card:ℚ)+(b z \ b y).card:=by exact_mod_cast he
    unfold frac
    linarith
 have he:d.expect (fun y=>if y=z then (125640/262144) else 0)=d.wt z*((125640/262144)):=by
  simp[Law.expect,mul_ite,hz]
 rw[d.sub,d.const,he,d.add,d.const,d.count] at h0
 linarith [d.atom z hz]
theorem union_bound:47888/100000≤part w (fun i=>2*d.miss b i-(d.miss b i)^2):=by
 have he:d.expect (fun _=>47888/100000) ≤
   d.expect (fun z=>frac (w \ b z)+part (b z) (d.miss b)):=
  d.mono fun _ hz=>h.row d hz
 rw[d.const,d.add,d.count,d.hitting b w h.contained,←part_add] at he
 apply he.trans
 apply part_mono
 intro i _
 exact le_of_eq (by ring)
end Codes
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible(h:Codes c w b)(d:Law c)(test:∀z∈c,Pass w (b z) (d.miss b)):False:=by
 obtain⟨ha,hh⟩:=moments h.size (h.mean d) (h.union_bound d)
 have he:d.expect (fun z=>score w (b z) (d.miss b)) <
   d.expect (fun z=>Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))):=
  d.strict fun z hz=>label_bound h.size (h.contained z hz) (h.many z hz)
   (h.few z hz) ha hh (h.mean d) (test z hz)
 unfold score at he
 rw[d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
  d.count,←part_add] at he
 have hl:part w (fun i=>ρ*(d.miss b i-μ)) ≤
   part w (fun i=>(1-d.miss b i)*credit (d.miss b i)+d.miss b i*debit (d.miss b i)):=
  part_mono fun i _=>average (d.domain b i).1 (d.domain b i).2
 rw[part_mul,part_sub,part_const,show frac w=1 by norm_num[frac,h.size]] at hl
 linarith only[he,hl]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force(h:Codes c w b)(d:Law c)
  (he:∀z∈c, ∀T⊆w, ∀e:ℕ,e+136954≤T.card→(T \ b z).card=e →
   d.expect (fun y=>((e-(T \ b y).card:ℕ):ℚ))/N₀≤κ₀*((e:ℚ)/N₀-450/N₀)^2+ε₀):
  False:=by
 apply impossible h d
 intro z hz s hs hc m hm
 have hd:Disjoint s m:=disjoint_left.mpr fun _ hi hj=>(mem_sdiff.mp (hm hj)).2 (hs hi)
 have ht:s ∪ m⊆w:=union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
 have hm':(s ∪ m) \ b z=m:=by
  ext i
  rw[mem_sdiff,mem_union]
  constructor
  · rintro ⟨hi|hi,hh⟩
    · exact(hh (hs hi)).elim
    · exact hi
  · intro hi
    exact⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
 refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw[card_union_of_disjoint hd,hc];omega)
  (by rw[hm']))
 have hu:=d.mono (f:=fun y=>(m.card:ℚ)-((s ∪ m) \ b y).card)
  (g:=fun y=>((m.card-((s ∪ m) \ b y).card:ℕ):ℚ)) (by
   intro y _
   by_cases hi:((s ∪ m) \ b y).card≤ m.card
   · rw[Nat.cast_sub hi]
   · exact(sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
 rw[d.sub,d.const] at hu
 apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
 have he':=d.count b (s ∪ m)
 unfold frac at he'
 simp only[div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
 have hpart:part (s ∪ m) (d.miss b)=part s (d.miss b)+part m (d.miss b):=by
  unfold part
  rw[sum_union hd,add_div]
 rw[sub_div,←hpart,←he']
 unfold frac
 exact le_of_eq (by ring)
end Koala73.Quoin71
end
end
/- QuoinForce71 -/
section
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Quoin71
namespace Weights
variable(W:Weights c j w P L)
def nc9C(hp:0<W.total)(ha:∀z∈c,2000*W.m z≤W.total):Law c where
 wt z:=W.m z/W.total
 nonneg z hz:=div_nonneg (W.pos z hz) hp.le
 atom z hz:=(div_le_iff₀ hp).mpr (by linarith [ha z hz])
 mass:=by
  simp only[div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ hp.ne'
theorem nl2x(hp:0<W.total)(ha:∀z∈c,2000*W.m z≤W.total)
  {g:R}{n:ℕ}(hg:g∉P)(hc:WeightCap w n g)
  (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
  (W.nc9C hp ha).expect (fun z=>(t z:ℚ))*W.total≤n+1:=by
 rw[Law.expect,sum_mul]
 refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
 apply sum_congr rfl
 intro z _
 change W.m z/W.total*(t z:ℚ)*W.total=_
 field_simp
theorem nl2S{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83781)(ht:262433*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+Window.spanCost (q-min q 450)*n)+1):
  u/262144≤49945/100000*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+Window.spanCost (q-min q 450)*n)≤4*(83781*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
 have hh':4*((q:ℚ)*m+Window.spanCost (q-min q 450)*(n:ℚ)) ≤
   4*(83781*(10*(a:ℚ)))+ ((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)*(2*a):=by exact_mod_cast hh
 have lower:((q-min q 450:ℕ):ℚ)*↑(q-min q 450:ℕ)≤((q:ℚ)-450)^2:=by
  rcases le_total q 450 with h|h
  · rw[min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
    exact sq_nonneg _
  · rw[min_eq_right h,Nat.cast_sub h,pow_two]
    norm_num
 have lm:=mul_le_mul_of_nonneg_right lower (by positivity:(0:ℚ)≤2*a)
 push_cast at he
 apply(mul_le_mul_iff_right₀ (show 0<(a:ℚ) by positivity)).mp
 linarith only[ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
  mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sq_nonneg ((q:ℚ)-450))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open Quoin71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem Weights.nh0o(W:Weights c j w P 262144)(h:Codes c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:262433*(a:ℚ)≤W.total)(ha':∀z∈c,2000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (tests 136504 v r B G i)=0↔i∈A z)
  (hc:WeightCap w n B)(hg:∀l≤136504,WeightCap w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.nc9C hp ha'
 apply Quoin71.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83781:=by
  have hsmall:T \ A z⊆S \ A z:=by
   intro x hx
   exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hbound:=card_le_card hsmall
  rw[he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
  have hmany:=h.many z hz
  omega
 let t (y : «Z») := e - (T \ A y).card
 have hd:0≤D.expect (fun y=>(t y:ℚ)):=
  sum_nonneg fun i hi=>mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
 exact nl2S ha hm hn hq htot hd (W.nl2x hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end
end
/- QuoinScreen71 -/
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
theorem pair_bound71(hg:Packet r g t a)(hd:a≤136504)
  {y:K}(hz:z∈t)(hy:y∈t)(hne:y≠z):
  (marks r (g z) ∩ marks r (g y)).card≤136504:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71(hg:Packet r g t a)(hd:a≤136504):
  ∃y:K, ∀z∈t,z≠y→(marks r (g z)).card≤199324:=by
 by_cases h:∃y∈t,199324<(marks r (g y)).card
 · obtain⟨y,hy,hμ⟩:=h
   refine⟨y,fun z hz hne=> ?_⟩
   have hp:=pair_bound71 hg hd hy hz hne
   have hs:=card_le_univ (marks r (g y) ∪ marks r (g z))
   rw[IRSProfile.card_index] at hs
   have ht:=card_union_add_card_inter (marks r (g y)) (marks r (g z))
   omega
 push Not at h
 exact⟨0,fun z hz _=>h z hz⟩
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
abbrev Slots71:=Option (Fin (136504+1))
def width71(m n:ℕ):Slots71→ℕ
 | none=>n
 | some l=>m+l.val*n
def slot71(l:ℕ):Slots71:=some ⟨min l 136504,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71(m n:ℕ)(l:ℕ):width71 m n (slot71 l)≤ m+l*n:=by
 simp only[slot71,width71]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
end Koala73.Slices.Orbit.QuoinScreen71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGrades71 -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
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
variable{family:Family}
def reclass(ρ:Entry)(f:Family):Entry:={ρ with family:=f}
structure Grades(P:Ideal R) (ρ:Entry):Prop where
 H:ρ.H≤1500
 J:ρ.J≤1500
 full:Classified .full P→ρ.G≤413∧ρ.H≤525∧ρ.J≤525
 front:Classified .front P→ρ.H≤525
 back:Classified .back P→ρ.J≤525
 weak:Classified .weak P→ρ.G≤831
def Invoice(Q:Motion)(P:Ideal R)(x:ℚ):Prop:=
 0≤Q.A∧ ∀F:R,Prime F→Fixed F→ SmallFactor F→staticFee slots F<Q.L→F∈P →
  x≤Q.A*staticFee slots F^3
theorem Invoice.singleton{Q:Motion}(h:Invoice Q P x)(hx:0≤x):
  Lens.Invoices Q (univ (α:=Unit)) (fun _=>P) (fun _=>x):=by
 intro F hf hh hb ht I hi he
 by_cases h₁:()∈I
 · apply le_trans (sum_le_sum_of_subset_of_nonneg hi (f:=fun _=>x) (by intros;exact hx))
   simpa using h.2 F hf hh hb ht (he () h₁)
 have hi':I= ∅ := eq_empty_iff_forall_notMem.mpr (by rintro ⟨⟩;exact h₁)
 rw[hi',sum_empty]
 exact mul_nonneg h.1 (pow_nonneg (area_pos ..) _)
theorem Stated.one(h:Stated N C E s P axis ρ):
  Board N C E s (univ (α:=Unit)) (fun _=>P) (fun _=>axis) (fun _=>ρ):=
 ⟨fun _ _=>h,fun _ _ _ _ _=>Subsingleton.elim ..⟩
theorem Stated.ceilings(h:Stated N C E (val p.gap) P axis ρ)
  (ss:Survey N G C E p tab)(hd:Designed p)(hc:Invoice p.G P ρ.N):
  (ρ.family.strongG→ρ.G≤413)∧(ρ.family.strongH→ρ.H≤525) ∧
   (ρ.family.strongJ→ρ.J≤525)∧(ρ.family.useG→ρ.G≤831):=by
 have r:=ss.recipe
 have hs:=hc.singleton h.basic.samples
 have hH:=invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
 have hg:=invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
 refine⟨?_,?_,?_,?_⟩
 · intro hf
   have hh:=h.one.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
    (fun _ _=>h.basic.degree) (fun _ _=>h.degree)
    (fun _ _=>h.priceG r.fg) (fun _ _=>h.kind.sG r)
   simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.strongG hh (fun _ _=>h.basic.endTime)
 · intro hf
   have hh:=h.one.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
    (fun _ _=>h.basic.height) (fun _ _=>h.height)
    (fun _ _=>h.priceH r.fh) (fun _ _=>h.kind.sH r)
   simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.strongH hh (fun _ _=>h.basic.endTime)
 · intro hf
   have hh:=h.one.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
    (fun _ _=>h.basic.reverse) (fun _ _=>h.reverse)
    (fun _ _=>h.priceJ r.fh) (fun _ _=>h.kind.sJ r)
   simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.strongH hh (fun _ _=>h.basic.endTime)
 intro hf
 have hh:=h.one.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
  (fun _ _=>h.basic.degree) (fun _ _=>h.degree)
  (fun _ _=>h.priceG r.fg') (fun _ _=>h.kind.g r)
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
  hd.weakG hh (fun _ _=>h.basic.endTime) (fun _ _=>h.basic.time)
theorem Stated.changed(h:Stated N C E s P axis ρ)(hp:P≠ ⊥)
  (he:smallFront*ρ.H≤ρ.N∧smallBack*ρ.J≤ρ.N)
  (hk:Classified family P):Stated N C E s P axis (reclass ρ family):=
 ⟨⟨h.basic.time,h.basic.endTime,h.basic.samples,h.basic.charge,h.basic.degree,h.basic.height,
  h.basic.reverse⟩,fun hn=>(hp hn).elim,h.parent,h.early,h.degree,h.height,h.reverse,h.front,fun _=>he,hk⟩
theorem Stated.grades(h:Stated N C E (val p.gap) P axis ρ)
  (ss:Survey N G C E p tab)(hd:Designed p)(hc:Invoice p.G P ρ.N)
  (hp:P≠ ⊥)(he:smallFront*ρ.H≤ρ.N∧smallBack*ρ.J≤ρ.N):Grades P ρ:=by
 have hh:=fun f hf=>(h.changed (family:=f) hp he hf).ceilings ss hd hc
 refine⟨?_,?_,fun h'=>⟨(hh .full h').1 rfl,(hh .full h').2.1 rfl,(hh .full h').2.2.1 rfl⟩,
  fun h'=>(hh .front h').2.1 rfl,fun h'=>(hh .back h').2.2.1 rfl,
  fun h'=>(hh .weak h').2.2.2 rfl⟩
 · rw[h.height hp]
   exact ss.peak hd firstPane ss.left (h.parent hp) (h.early hp) h.basic.time h.basic.endTime
 rw[h.reverse hp]
 exact ss.peak hd secondPane ss.right (h.parent hp) (h.early hp) h.basic.time h.basic.endTime
end
/- AtlasHost71 -/
section
open Dual (Charged Active Frame Allocation Sheet Curve)
variable{ι:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
structure Host(c:Phase) (E:ℚ) (P:Ideal R) (axis:Bool) (ρ:Entry)
  (g:Decoders)(w₀:K)(Γ Γ':Finset K)(h:ℕ)
  {ι κ:Type}(I:Finset ι)(D:Finset κ)(sh:ι→ Sheet)(cv:κ→ Curve):Prop where
 parent:Parent P axis
 packet:Packet g w₀ Γ h
 tuning:Tuning c h
 frame:Frame c E
 price:c.L≤72936
 high:E≤Dual.E₁
 labels:On g w₀ P Γ'
 sample:Γ'⊆Γ
 number:ρ.N*Census.scale≤Γ'.card
 charged:Charged c ρ
 degree:ρ.G=multiplier axis E*degreeG P
 height:ρ.H=firstPane.actual E axis P
 reverse:ρ.J=secondPane.actual E axis P
 grades:Grades P ρ
 alloc:Allocation c E ρ I D sh cv
 panels:∀i∈I,val 820000<ρ.t→ ∃J Γ₀, ∃q:Surface J,
  Panel J c g w₀ Γ₀∧sh i=surfaceSheet J q.size.le Γ₀.card∧P≤J ∧
  ∀r,Active ρ r→surfaceN J*r≤ρ.G
def Outcome(c:Phase)(D₁:Catalog)(P:Ideal R)(ρ:Entry):Prop:=
 ∃f,Classified f P∧Dual.Local c D₁ (reclass ρ f)
theorem Host.plain(q:Host c E P axis ρ g w₀ Γ Γ' h I D sh cv):
  c.Plain ρ:=q.alloc.plain q.frame
theorem Host.linkedG(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv):
  degreeG P=ρ.G:=by rw[q.degree];exact(one_mul _).symm
theorem Host.linkedI(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv):
  degreeI P=4*Dual.B*(ρ.H-ρ.G/2):=by
 rw[q.height,←q.linkedG]
 change degreeI P=4*Dual.B*(1*(degreeG P/2+degreeI P/(4*Dual.B))-degreeG P/2)
 have:=Dual.B_pos
 field_simp
 ring
theorem Host.linkedJ(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv):
  degreeJ P=4*Dual.A*(ρ.J-ρ.G/2):=by
 rw[q.reverse,←q.linkedG]
 change degreeJ P=4*Dual.A*(1*(degreeG P/2+degreeJ P/(4*Dual.A))-degreeG P/2)
 have:=Dual.A_pos
 field_simp
 ring
theorem Host.budget(q:Host c E P false ρ g w₀ Γ Γ' h I D sh cv)
  (hd:dim (planeIdeal P)=3):LinkedBudget P ρ:=by
 refine⟨q.parent.prime,q.parent.size,q.parent.seeds,hd,q.linkedG,?_,?_,
  q.grades.J.trans (by norm_num),q.charged.front⟩
 · rw[q.linkedI]
   exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.charged.degree (by norm_num)))
    (mul_pos (by norm_num) Dual.B_pos).le
 rw[q.linkedJ]
 exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.charged.degree (by norm_num)))
  (mul_pos (by norm_num) Dual.A_pos).le
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- IrisGeoHost -/
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ J:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{axis:Bool}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
theorem debit_le(hz:Charged c z):
  Flow.curveLoss z.G+(z.I/Link.c θ)^2≤debit z:=by
 have h₀:=Census.p_pos
 have hi:=hz.I_nn
 have hj:=hz.R_nn
 have ha:=Dual.slope.ap
 have h₁:=hz.degree
 have h₂:=hz.height
 have h₃:=hz.reverse
 unfold debit Flow.curveLoss
 exact((le_add_of_nonneg_right (by positivity)).trans
  (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
theorem Host.refresh(q:Host c E Z₀ axis z g s t Γ h I D sh cv)(f:Family):
  Host c E Z₀ axis (reclass z f) g s t Γ h I D sh cv:=by
 have b:=q.charged
 refine⟨q.parent,q.packet,q.tuning,q.frame,q.price,q.high,q.labels,q.sample,q.number,
  ⟨⟨b.time,b.endTime,b.samples,b.charge,b.degree,b.height,b.reverse⟩,
   b.inside,b.front,b.reverseHalf,b.limit⟩,q.degree,q.height,q.reverse,?_,?_,q.panels⟩
 · exact⟨q.grades.H,q.grades.J,q.grades.full,q.grades.front,q.grades.back,q.grades.weak⟩
 exact⟨q.alloc.cart,q.alloc.curve,q.alloc.samples,q.alloc.charge⟩
theorem Host.linked_limit(q:Host c E Z₀ false z g s t Γ h I D sh cv):z.G≤3400:=by
 linarith only[q.charged.front,q.grades.H]
theorem Host.direct_limit(q:Host c E Z₀ false z g s t Γ h I D sh cv):
  degreeI Z₀≤19000∧degreeJ Z₀≤247000:=by
 rw[q.linkedI,q.linkedJ]
 norm_num[Dual.A,Dual.B]
 exact⟨by linarith only[q.grades.H,q.charged.degree],by linarith only[q.grades.J,q.charged.degree]⟩
theorem Host.direct_width(q:Host c E Z₀ false z g s t Γ h I D sh cv)(p:PlaneLaw Z₀ F d):
  planeX F≤2000:=by
 by_cases hx:11≤planeX F
 · have hg:=(q.grades.full (p.full (.inr (.inr hx)))).1
   have hu:=Flow.depth_global p q.parent.size (q.linkedG.le.trans hg)
   exact_mod_cast ((Flow.depth_width q.parent.size p).trans hu).trans
    (show(413:ℚ)/θ≤2000 by norm_num[θ])
 omega
theorem Host.reverse_limit(q:Host c E Z₀ false z g s t Γ h I D sh cv)(p:PlaneLaw Z₀ F d):
  (planeX F:ℚ)*degreeJ Z₀≤570000000:=by
 have hx:(planeX F:ℚ)≤2000:=by exact_mod_cast q.direct_width p
 exact(mul_le_mul hx q.direct_limit.2
  (q.charged.R_nn.trans_eq (show z.R=degreeJ Z₀ from q.linkedJ.symm)) (by norm_num)).trans
   (by norm_num)
theorem Host.active_height(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hv:dim (planeIdeal Z₀)=3)(p:PlaneLaw Z₀ F d)(hb:1≤planeB F):
  0<degreeI Z₀:=by
 have h₁:0<(2*θ-θ^2):=by norm_num[θ]
 have h₂:(0:ℚ)<d:=by exact_mod_cast p.pos
 have h₃:(0:ℚ)<planeB F:=by exact_mod_cast hb
 exact(mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.lowerI q.parent.prime q.parent.size hv)
theorem Host.linked_min(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (p:PlaneLaw Z₀ F d)(hx:1≤planeX F):val 15000000≤z.G:=by
 have hu:=(Flow.depth_width q.parent.size p).trans
  (Flow.depth_global p q.parent.size q.linkedG.le)
 have hx':(1:ℚ)≤planeX F:=by exact_mod_cast hx
 norm_num[θ] at hu
 norm_num[val,unit,Certificate.rat]
 linarith only[hx',hu]
end
/- IrisGeoHostDirect -/
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ J:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F Q N D₀:R}{d:ℕ}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{family:Family}{top ρ:ℕ}
theorem Host.trial(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal Z₀)=3)(p:PlaneLaw Z₀ F d)
  (hx:1≤planeX F)(hb:1≤planeB F)(hn:ParentProbe Z₀ F):
  ∃Γ',Trial c z Z₀ F d Γ':=by
 obtain⟨f,a,b,hf⟩:=jet_law q.parent
 obtain⟨Γ',hs,hr,he⟩:=clear_samples q.parent hf (last_positive hf p hb)
  (q.active_height hv p hb) q.direct_limit.1 q.packet q.tuning q.sample
 have hh:=debit_le q.charged
 have hi:degreeI Z₀=z.I:=q.linkedI
 have hj:degreeJ Z₀=z.R:=q.linkedJ
 rw[hi] at he
 have hJ:degreeJ Z₀≤300000:=q.direct_limit.2.trans (by norm_num)
 have ha:planeA F<p7000:=by
  exact_mod_cast (((q.budget hv).narrow p).1.trans_lt
   (show(1000000:ℚ)<p7000 by norm_num[p7000]))
 refine⟨Γ',q.parent,hv,p,hx,hb,q.linkedG,hi,hj,hj.ge.trans hJ,.inr ?_,?_⟩
 · linarith only[hd,he,hh]
 intro k u l fare
 exact graph_paid p q.parent hv hx ha hb q.linkedG q.linked_limit hJ (q.reverse_limit p) hn
  q.packet q.tuning q.frame (hs.trans q.sample) (fun _ hm=>q.labels _ (hs hm)) hr fare
theorem Host.linked_panel(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hv:dim (planeIdeal Z₀)=3)(i:ι)(hi:i∈I)(ht:val 820000<z.t):
  ∃J Γ', ∃b:LinkedPanel Z₀ J c g s Γ' z,sh i=surfaceSheet J b.panel.size.le Γ'.card:=by
 obtain⟨J,Γ',_,p,he,hl,ha⟩:=q.panels i hi ht
 exact⟨J,Γ',⟨q.budget hv,p,hl,ht,ha⟩,he⟩
theorem LinkedPanel.probe_zero(b:LinkedPanel Z₀ J c g s Γ z)(p:PlaneLaw Z₀ F d)
  (a:Probe Z₀ F Q N D₀):∀v∈Γ,MvPolynomial.aeval (point g s v) Q=0:=
 fun v hv=>a.eval p.free _ _ _ (b.panel.samples v hv _ (b.incident p.mem))
theorem Host.direct_high(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal Z₀)=3)(p:PlaneLaw Z₀ F d)(hb:1≤planeB F)
  (hw:2≤planeY F∨(1≤planeY F∧6≤planeX F)∨11≤planeX F)
  (hn:ParentProbe Z₀ F):Outcome c A₀ Z₀ z:=by
 have hy:=p.xy
 have hx:1≤planeX F:=by omega
 obtain⟨_,b⟩:=q.trial hd hv p hx hb hn
 have hu:=q.refresh .full
 have hm:=q.linked_min p hx
 have hp:0<z.G:=lt_of_lt_of_le (by norm_num[val,unit,Certificate.rat]) hm
 refine⟨.full,p.full hw,.linked hu.charged hm
  (hu.alloc.link_proper hu.frame hu.charged hp rfl (b.proper (by omega)) ?_)⟩
 intro i hi ht
 obtain⟨J,Γ',a,he⟩:=hu.linked_panel hv i hi ht
 rw[he]
 by_cases hy':planeY F=0
 · have hs:(11:ℚ)≤planeX F:=by exact_mod_cast (show 11≤planeX F by omega)
   have hg:=(depth_width q.parent.size p).trans (depth_global p q.parent.size q.linkedG.le)
   norm_num[θ] at hg
   apply a.value p hy'
   change 1≤z.G
   linarith only[hg,hs]
 obtain⟨Q,N,D₀,H,hQ⟩:=hn (Nat.pos_of_ne_zero hy')
 exact a.high p H.polar hQ (a.probe_zero p H) (by omega)
theorem Host.direct_low(q:Host c E Z₀ false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal Z₀)=3)(p:PlaneLaw Z₀ F d)(hb:1≤planeB F)
  (hx:planeX F≤6)(hy:planeY F=1)(hn:ParentProbe Z₀ F)
  (hf:Classified family Z₀)(he:LowCase family top ρ)
  (ht:z.N≤val top)(hr:val ρ*Dual.A*z.I≤Dual.B*z.R):Outcome c A₀ Z₀ z:=by
 have h₁:=hy.ge.trans p.xy
 obtain⟨_,b⟩:=q.trial hd hv p h₁ hb hn
 have hu:=q.refresh family
 have hm:=q.linked_min p h₁
 have hp:0<z.G:=lt_of_lt_of_le (by norm_num[val,unit,Certificate.rat]) hm
 refine⟨family,hf,.linked hu.charged hm
  (hu.alloc.link_low hu.frame hu.charged hp he (b.low hx hy.le) ht hr ?_)⟩
 intro i hi ht'
 obtain⟨J,Γ',a,hh⟩:=hu.linked_panel hv i hi ht'
 rw[hh]
 obtain⟨Q,N,D₀,H,hQ⟩:=hn hy.ge
 exact a.low p H.polar hQ (a.probe_zero p H) hy hx
end
end
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo.Ruling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- IrisRulingGerm -/
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Filter
open scoped Classical
variable{σ L:Type} [Field L]
local notation "A" => MvPolynomial σ L
variable{x:σ→ L}{P:Ideal (MvPolynomial σ L)}{g:MvPolynomial σ L}{t n:ℕ}
theorem center_prime(x:σ→ L):(thick x 1).IsPrime:=by
 have he:thick x 1=RingHom.ker (aeval x:A →ₐ[L] L):=by
  ext f;rw[thick_one,RingHom.mem_ker]
 rw[he]
 exact RingHom.ker_isPrime _
theorem point_chart(x:σ→ L):
  ChartAt (RingHom.id A) (around x).toRingHom (thick x 1) where
 cover f:=⟨f,1,by simp only[Represents,RingHom.id_apply,map_one,mul_one,thick_one];simp⟩
 atPoint f:=by rw[thick_at_zero];rfl
theorem point_chart_ideal(x:σ→ L)(P:Ideal A):
  chartIdeal (RingHom.id A) (around x).toRingHom P=P.map (around x):=by
 rw[chartIdeal,Ideal.comap_id];rfl
theorem point_chart_center(x:σ→ L):
  (thick x 1).map (around x)=thick 0 1:=by
 rw[thick_at_zero]
 exact Ideal.map_comap_of_surjective (around x) (fun f=>⟨_,around_around x f⟩) _
theorem tangent_center_le:
  thick (0:σ→ L) 1≤tangent (thick 0 1):=by
 rw[thick_at_zero,pow_one,idealOfVars]
 apply Ideal.span_le.mpr
 rintro _ ⟨i,rfl⟩
 intro n
 rw[homogeneousComponent_of_mem (show MvPolynomial.X i∈homogeneousSubmodule σ L 1 from isHomogeneous_X _ _)]
 split
 · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i,rfl⟩)
 · exact Ideal.zero_mem _
variable[Finite σ]
def probe(x:σ→ L):JetTest σ L:=
 (point_chart x).test (center_prime x) 0 (by
  rw[point_chart_ideal,point_chart_center]
  exact(dim_anti tangent_center_le).trans ((point_dimension σ L).le.trans (Nat.zero_le _)))
theorem probe_order(h:g∈thick x t):(probe x).order g t:=
 ⟨g,1,by simp only[Represents,RingHom.id_apply,map_one,mul_one,thick_one];simp,by rw[thick_at_zero];exact h⟩
theorem probe_mass(x:σ→ L)(n:ℕ)(P:Ideal A):
  (probe x).mass n P=cost (tangent (P.map (around x))) n:=by
 rw[←point_chart_ideal];rfl
theorem probe_away(hx:x∉zeroLocus L P):(probe x).mass n P=0:=by
 apply JetTest.away
 intro he
 refine hx (fun g hg=> ?_)
 exact thick_one.mp (show g∈thick x 1 from he hg)
variable[Infinite L]
theorem probe_lower(hp:P.IsPrime)(hd:dim P=n)(hx:x∈zeroLocus L P):
  1≤(probe x).mass n P:=by
 have hm:P.map (around x)≤thick 0 1:=by
  rw[←point_chart_center x]
  exact Ideal.map_mono (fun g hg=>thick_one.mpr (hx g hg))
 have hp':(P.map (around x)).IsPrime:=by
  refine Ideal.map_isPrime_of_surjective (fun f=>⟨_,around_around x f⟩) ?_
  intro f hf
  rw[(map_eq_zero_iff _ (around_injective x)).mp (RingHom.mem_ker.mp hf)]
  exact P.zero_mem
 have he:dim (tangent (P.map (around x)))=n:=by
  apply le_antisymm
  · rw[←point_chart_ideal,←hd]
    exact(probe x).dimension P
  · rw[←hd,←shift_dim x P]
    exact tangent_dim_lower hp' hm
 have hq:=affineDegree_pos (local_nz hm)
 rw[probe_mass,←he,cost_at_dim,←ordinary_deg]
 rw[←ordinary_deg] at hq
 unfold deg mixed at *
 exact_mod_cast Int.add_one_le_iff.mpr (show(0:ℤ)<_ by exact_mod_cast hq)
omit [Infinite L] in
theorem probe_origin_le:
  cost (tangent (thick (0:σ→ L) 1)) 0≤1:=by
 let J:=thick (0:σ→ L) 1
 let I:=tangent J
 have hI:dim I=0:=
  Nat.eq_zero_of_le_zero ((dim_anti tangent_center_le).trans (point_dimension σ L).le)
 have hf:=natDegree_affineHilbertPolynomial_eq_zero_iff.mp hI
 have hs:Function.Surjective (Algebra.linearMap L (A ⧸ I)):=by
  intro y
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective y
  refine⟨aeval (0:σ→ L) f,?_⟩
  change Ideal.Quotient.mk I (C _)=Ideal.Quotient.mk I f
  rw[←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
  apply tangent_center_le
  rw[thick_one,map_sub,aeval_C];exact sub_self _
 have hm:=LinearMap.finrank_le_finrank_of_surjective hs
 rw[Module.finrank_self] at hm
 change cost I 0≤_
 rw[cost,affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
 simpa using (show(↑(Module.finrank L (A ⧸ I)):ℚ)≤1 by exact_mod_cast hm)
omit [Infinite L] in
theorem probe_upper(hp:P.IsPrime)(hd:dim P=0):(probe x).mass 0 P≤1:=by
 by_cases hx:x∈zeroLocus L P
 · have hm:P≤thick x 1:=fun g hg=>thick_one.mpr (hx g hg)
   have he:P=thick x 1:=hm.eq_or_lt.resolve_right (fun h=>by
    have hp₀:(thick x 1).IsPrime:=center_prime x
    have hz:=dim_strict hp h hp₀.ne_top
    omega)
   rw[probe_mass,he,point_chart_center]
   exact probe_origin_le
 · rw[probe_away hx];exact zero_le_one
end
/- IrisRulingScreen -/
section
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen71
def embed:Polynomial K →+* Ω:=
 (algebraMap BaseField Ω).comp ((algebraMap (Polynomial K1_14.L) BaseField).comp
  (Polynomial.mapRingHom (algebraMap K K1_14.L)))
theorem embed_injective:Function.Injective embed:=
 (algebraMap BaseField Ω).injective.comp ((IsFractionRing.injective _ _).comp
  (Polynomial.map_injective _ (algebraMap K K1_14.L).injective))
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
abbrev embedK:K →+* Ω:=embed.comp Polynomial.C
def offset (i : I) : Ω := embedK (P1.node i) - embed Polynomial.X
theorem offset_inj:Function.Injective offset:=
 fun _ _ he↦P1.node.injective (embedK.injective (sub_left_inj.mp he))
theorem offset_ne(i:I):offset i≠0:=
 sub_ne_zero.mpr (fun h↦Polynomial.X_ne_C _ (embed_injective h.symm))
def Reads(x:K→σ→Ω)(g:Decoders)(u:Finset K)
  (B:MvPolynomial σ Ω)(G:ℕ→MvPolynomial σ Ω)(d:ℕ):=
 ∀z∈u, ∀l≤d,eval (x z) (G l)=eval (x z) B^l*embed (Polynomial.hasseDeriv l (g z))
theorem Reads.test(q:Reads x g u B G d)(hz:z∈u)(hd:(g z).natDegree≤d)(i:I):
  eval (x z) (tests d offset (embedK ∘ r) B G i) =
   eval (x z) B^d*embedK (Polynomial.eval (P1.node i) (g z)-r i):=by
 have hh:=congrArg embed (read_taylor (g z) (P1.node i) d hd)
 simp only[map_sum,map_mul,map_pow,map_sub] at hh
 rw[tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
 congr 1
 · change _=_*embed _
   rw[hh,Finset.mul_sum]
   refine sum_congr rfl fun l hl↦ ?_
   have hj:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[map_mul,eval_C,map_mul,map_pow,q z hz l hj,←mul_assoc _ _ (embed _)]
   let b:=eval (x z) B
   have ht:b^(d-l)*b^l=b^d:=by rw[←pow_add,Nat.sub_add_cancel hj]
   rw[ht]
   unfold offset embedK
   simp only[RingHom.comp_apply]
   ring
 · rw[mul_comm]
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}
theorem Reads.screen(hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:Reads x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hB:WeightCap v 2 B)(hG:∀l≤136504,WeightCap v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (W:Weights u x v P 262144):W.total<262444:=by
 by_contra! hw
 obtain⟨r,U,V,F,a,H,hfull,hdeg,_⟩:=hg
 have hcap:131071+U.natDegree-a≤136504:=by omega
 obtain⟨y,hy⟩:=except_one71 H.toPacket hcap
 let c:=u.filter fun z=>z≠y
 have hu:c⊆u:=filter_subset _ _
 have h:Koala73.Quoin71.Codes c univ (fun z=>marks r (g z)):=by
  refine⟨by rw[card_univ,IRSProfile.card_index],fun _ _=>subset_univ _,
   fun z hz=>hfull _ (hs (hu hz)),fun z hz=>hy z (hs (hu hz)) (mem_filter.mp hz).2,
   fun z hz z' hz' hne=>pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
 have hL (z:K):WeightCap v 10 (MvPolynomial.X i-C (x z i)):=
  ((WeightCap.var (w:=v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
 let D:=W.trim hu
 have ht:262433*(↑(1:ℕ):ℚ)≤D.total:=by
  have hq:=W.retain hu Dp (hv y) (hL y) (by
   intro z hz hu'
   have hzy:z=y:=by
    by_contra hne
    exact hu' (mem_filter.mpr ⟨hz,hne⟩)
   rw[map_sub,eval_X,eval_C,hzy,sub_self])
  change W.total-((↑(10:ℕ):ℚ)+1)≤D.total at hq
  norm_num at hq ⊢
  linarith only[hw,hq]
 have ha (z:K) (hz:z∈c):2000*D.m z≤D.total:=by
  have he:=D.atom Dp (hv z) (hL z) hz (by rw[map_sub,eval_X,eval_C,sub_self])
  norm_num at he ht
  linarith only[he,ht]
 refine D.nh0o h Dp Dp Dp ht ha
  offset (embedK ∘ r) offset_inj (fun i _=>offset_ne i)
  (fun z hz=>hb _ (hu hz)) (fun q hq z hz=>hon _ hq _ (hu hz)) ?_ hB hG
 intro z hz i _
 rw[hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
  map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
 simp only[mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end
/- IrisRulingTariff -/
section
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen71
variable{g:Decoders}{t u:Finset K}{h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B U:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}{μ:K→ℚ}{b:ℚ}
def Allowance(u:Finset K)(x:K→σ→Ω)(v:σ→ℕ)(P:Ideal (MvPolynomial σ Ω))
  (μ:K→ℚ)(b:ℚ):Prop:=
 ∀{f:MvPolynomial σ Ω} {n:ℕ},f∉P→ WeightCap v n f →
  ∀t:K→ℕ,(∀z∈u,t z≤262144)→(∀z∈u,f∈thick (x z) (t z)) →
   4*(∑z∈u,μ z*t z)≤(n:ℚ)*b
theorem Reads.tariff(hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:Reads x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hB:WeightCap v 2 B)(hG:∀l≤136504,WeightCap v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)(ha:Allowance u x v P μ b):
  ∑z∈u,μ z≤65611*b:=by
 by_contra! hl
 let M:= ∑z∈u,μ z
 have hM:0<M:=(mul_nonneg (by norm_num) hn).trans_lt hl
 let W:Weights u x v P 262144:={
  m:=fun z=>262444/M*μ z
  pos:=fun z hz=>mul_nonneg (by positivity) (hm z hz)
  cut:=by
   intro f n hf hc t ht ho
   simp only[mul_assoc,←Finset.mul_sum]
   rw[div_mul_eq_mul_div,div_le_iff₀ hM]
   have h₀:65611*b≤M:=hl.le
   linarith only[mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
  }
 have hl':=hc.screen hg hd hs hb hB hG hon i hi hv W
 apply(lt_irrefl (262444:ℚ))
 apply lt_of_eq_of_lt _ hl'
 change 262444= ∑z∈u,262444/M*μ z
 rw[←Finset.mul_sum]
 exact(div_mul_cancel₀ _ hM.ne').symm
abbrev Sensors:=Option Slots71
def ticket:Sensors→ℕ
 | none=>4
 | some i=>width71 10 2 i
def inputs(U B:MvPolynomial σ Ω)(G:ℕ→MvPolynomial σ Ω):Sensors→MvPolynomial σ Ω
 | none=>U
 | some none=>B
 | some (some i)=>G i.val
theorem input_slot{l:ℕ}(hl:l≤136504):
  inputs U B G (some (slot71 l))=G l:=by
 simp only[slot71,inputs,min_eq_left hl]
theorem Reads.recover(hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:Reads x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hon:∀z∈u,x z∈zeroLocus Ω P)(hv:∀y:Ω,U-C y∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)
  (ha:Allowance u (fun z i=>eval (x z) (inputs U B G i)) ticket
   (P.comap (aeval (R:=Ω) (inputs U B G))) μ b):
  ∑z∈u,μ z≤65611*b:=by
 refine Reads.tariff (B:=MvPolynomial.X (some none)) (G:=fun l=>MvPolynomial.X (some (slot71 l)))
  hg hd hs ?_ ?_ (WeightCap.var (w:=ticket) (some none))
  (fun l _=>(WeightCap.var (w:=ticket) _).mono (price_slot71 10 2 l)) ?_
  none Dp ?_ hm hn ha
 · intro z hz l hl
   simp only[eval_X,input_slot hl]
   exact hc z hz _ hl
 · intro z hz
   rw[eval_X]
   exact hb z hz
 · intro f hf z hz
   rw[←mapped_eval (F:=inputs U B G) (x:=x z) (fun _=>rfl),←aeval_eq_eval]
   exact hon z hz _ hf
 · intro z he
   rw[Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
   exact hv _ he
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
/- IrisRulingMoment -/
section
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{t n d:ℕ}{g:MvPolynomial σ Ω}{b:ℚ}{u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}
variable{l:List (Submodule Ω (MvPolynomial σ Ω))}
def mass(x:K→σ→Ω)(u:Finset K)(n:ℕ)(P:Ideal A):ℚ:=
 ∑z∈u,(probe (x z)).mass n P
theorem mass_zero(hp:P.IsPrime)(hd:dim P=0)(hi:Set.InjOn x ↑u):
  mass x u 0 P≤ mixed P []:=by
 have hn:1≤ mixed P []:=by
  have hh:=affineDegree_pos hp.ne_top
  rw[←ordinary_deg,deg,hd,List.replicate_zero,mixed] at hh
  unfold mixed
  exact_mod_cast Int.add_one_le_iff.mpr (show(0:ℤ)<_ by exact_mod_cast hh)
 apply le_trans _ hn
 by_cases he:∃z∈u,x z∈zeroLocus Ω P
 · obtain⟨z,hz,h⟩:=he
   rw[mass,Finset.sum_eq_single_of_mem z hz]
   · exact probe_upper hp hd
   intro y hy hyz
   apply probe_away
   intro h'
   have hl:P≤thick (x z) 1:=fun f hf=>thick_one.mpr (h f hf)
   have ha:P=thick (x z) 1:=hl.eq_or_lt.resolve_right fun he=>
    (show ¬ dim (thick (x z) 1)<dim P by omega)
     (dim_strict hp he (center_prime _).ne_top)
   apply hyz
   apply hi hy hz
   ext i
   have hu:MvPolynomial.X i-C (x z i)∈P:=by
    rw[ha,thick_one,map_sub,aeval_X,aeval_C];exact sub_self _
   have hm:=h' _ hu
   rw[map_sub,aeval_X,aeval_C] at hm
   exact sub_eq_zero.mp hm
 · push Not at he
   unfold mass
   rw[Finset.sum_eq_zero (fun z hz=>probe_away (he z hz))]
   exact zero_le_one
theorem mass_charge(hp:P.IsPrime)(hd:dim P=n+1)
  (hl:ProperList l)(hlen:l.length=n)(hD:Good D)
  (hg:g∉P)(hQ:g∈D^d)
  (ha:∀J:Ideal A,J.IsPrime→ P≤J→dim J=n →
   mass x u n J≤b*mixed J l) (hb:0≤b)
  (τ:K→ℕ)(hτ:∀z∈u,g∈thick (x z) (τ z)):
  ∑z∈u,(probe (x z)).mass (n+1) P*τ z≤(d:ℚ)*(b*mixed P (D::l)):=by
 obtain⟨L,H⟩:=proper_cut hp hg hd
 have hh: ∑z∈u,(L.map ((probe (x z)).mass n)).sum ≤
   b*(L.map (fun J=>mixed J l)).sum:=by
  have hj:∀J∈L,J.IsPrime∧P≤J∧dim J=n:=
   fun J h=>⟨(H.has J h).1,(H.has J h).2.1,(H.has J h).2.2.2⟩
  clear H
  induction L with
  | nil=>simp
  | cons J L ih=>
   obtain⟨hp',hle,hj'⟩:=hj J (List.mem_cons_self ..)
   simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
   exact add_le_add (ha J hp' hle hj') (ih (fun _ h=>hj _ (List.mem_cons_of_mem _ h)))
 have hh':=H.globals _ _ hl hlen (hD.pow d) hQ
 rw[mixed_pow hl (by omega) hD] at hh'
 rw[mul_left_comm]
 refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
 refine Finset.sum_le_sum fun z hz=> ?_
 rw[mul_comm]
 exact H.germs _ _ (probe_order (hτ z hz))
end
/- IrisRulingLadder -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:Decoders}
def Fits(D:Submodule Ω A)(U B:A)(G:ℕ→ A):Prop:=
 ∀{f:MvPolynomial Sensors Ω} {k:ℕ},WeightCap ticket k f →
  (aeval (R:=Ω) (inputs U B G) f)^4∈D^k
structure Ladder(P:Ideal A) (D:Submodule Ω A) (B:A) (G:ℕ→ A):Prop where
 good:Good D
 moves:∀J:Ideal A,J.IsPrime→ P≤J→0<dim J →
  ∃U:A,(∀y:Ω,U-C y∉J)∧Fits D U B G
theorem thick_four{f:A}{y:σ→Ω}(h:f∈thick y n):f^4∈thick y (4*n):=by
 rw[thick_eq_pow,mul_comm,pow_mul,←thick_eq_pow]
 exact Ideal.pow_mem_pow h _
theorem Ladder.mass_bound(q:Ladder P D B G)
  (hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:Reads x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n):
  mass x u n J≤65611^n*mixed J (List.replicate n D):=by
 induction n generalizing J u with
 | zero=>
  rw[pow_zero,one_mul,List.replicate_zero]
  exact mass_zero hp hdim hi
 | succ n ih=>
  obtain⟨U,hv,hfit⟩:=q.moves J hp hle (by omega)
  let m z:=(probe (x z)).mass (n+1) J
  let v:=u.filter (fun z=>x z∈zeroLocus Ω J)
  have hu:v⊆u:=filter_subset _ _
  have hon:∀z∈v,x z∈zeroLocus Ω J:=fun _ hz=>(mem_filter.mp hz).2
  have he:mass x u (n+1) J= ∑z∈v,m z:=by
   symm
   refine Finset.sum_subset hu ?_
   intro z hz hn
   exact probe_away (fun h=>hn (mem_filter.mpr ⟨hz,h⟩))
  have hm:∀z∈v,0≤ m z:=fun _ _=>JetTest.nonneg _ hdim.le
  have hl:ProperList (List.replicate n D):=ProperList.replicate q.good n
  have hpos:0≤65611^n*mixed J (D :: List.replicate n D):=
   mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp[hdim]))
  have hc':Reads x g v B G 136504:=fun z hz=>hc z (hu hz)
  rw[he,List.replicate_succ,pow_succ',mul_assoc]
  refine hc'.recover hg hd (hu.trans hs) (fun z hz=>hb z (hu hz)) hon hv hm hpos ?_
  intro f k hf hf' τ _ hτ
  let a:=aeval (R:=Ω) (inputs U B G) f
  have ha:a∉J:=hf
  have ha':a^4∉J:=fun h=>ha (hp.mem_of_pow_mem 4 h)
  have hτ':∀z∈v,a^4∈thick (x z) (4*τ z):=
   fun z hz=>thick_four (mapped_thick (F:=inputs U B G) (fun _=>rfl) (hτ z hz))
  have H:=mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
   (fun J' hp' hj' hd'=>ih (u:=v) (J:=J') (hu.trans hs) hc'
    (fun z hz=>hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
   (by positivity) (fun z=>4*τ z) hτ'
  refine le_trans (le_of_eq ?_) H
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _=>by dsimp[m];push_cast;ring
theorem Ladder.total(q:Ladder P D B G)
  (hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:Reads x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65611^n*mixed J (List.replicate n D):=by
 refine le_trans ?_ (q.mass_bound hg hd hs hc hb hi hp hle hdim)
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n J:=Finset.sum_le_sum (fun z hz=>probe_lower hp hdim (hon z hz))
end
/- IrisRulingTile -/
section
open scoped Classical
variable{σ ι α:Type}
local notation "A" => MvPolynomial σ Ω
variable{P:Ideal (MvPolynomial σ Ω)}{B U f q:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{c:Ω}{d w i j k:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
def tile(E:(Fin 3 ⊕ ι) ≃ σ)(d w:ℕ)(a:ι→ℕ)(n:ℕ):Submodule Ω A:=
 boxSpace E Ω (n*d) (n*w) (fun i=>n*a i)
theorem tile_le(h:i≤j):tile E d w a i≤tile E d w a j:=
 box_incl E (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h) (fun _=>Nat.mul_le_mul_right _ h)
theorem tile_mul(hf:f∈tile E d w a i)(hq:q∈tile E d w a j):
  f*q∈tile E d w a (i+j):=by
 simp only[tile,add_mul]
 exact box_mul E hf hq
theorem tile_pow(hf:f∈tile E d w a i)(j:ℕ):f^j∈tile E d w a (j*i):=by
 induction j with
 | zero=>rw[pow_zero];exact box_one _
 | succ j ih=>rw[pow_succ,Nat.succ_mul];exact tile_mul ih hf
theorem tile_prod{F:α→ A}{b:α→ℕ}(S:Finset α)(hf:∀t,F t∈tile E d w a (b t)):
  ∏t∈S,F t∈tile E d w a (∑t∈S,b t):=by
 induction S using Finset.induction_on with
 | empty=>rw[prod_empty];exact box_one _
 | @insert t S ht ih=>rw[prod_insert ht,sum_insert ht];exact tile_mul (hf t) ih
theorem tile_subst[Fintype α]{F:α→ A}{b v:α→ℕ}
  (h:∀t,v t=2*b t)(hf:∀t,F t∈tile E d w a (b t))
  {p:MvPolynomial α Ω}(hp:WeightCap v (2*k) p):
  aeval (R:=Ω) F p∈tile E d w a k:=by
 rw[as_sum p,map_sum]
 apply Submodule.sum_mem
 intro m hm
 have hv:=hp m hm
 have he:Finsupp.weight v m=2*(∑i,m i*b i):=by
  rw[Finsupp.weight_eq_sum,mul_sum]
  exact sum_congr rfl fun i _=>by rw[h,smul_eq_mul];ring
 rw[he] at hv
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp),←Algebra.smul_def]
 apply Submodule.smul_mem
 exact tile_le (Nat.le_of_mul_le_mul_left hv Dp)
  (tile_prod univ (fun i=>tile_pow (hf i) _))
def spanCost:Sensors→ℕ
 | none=>2
 | some none=>1
 | some (some i)=>5+i.val
theorem ticket_eq(i:Sensors):ticket i=2*spanCost i:=by
 rcases i with _|(_|i)
 · rfl
 · rfl
 · simp only[ticket,Koala73.Slices.Orbit.QuoinScreen71.width71,spanCost];omega
variable[Fintype σ]
theorem fits_box(hw:w≤d)(hU:U∈tile E d w a 2)
  (hB:B∈tile E d w a 1)(hG:∀l≤136504,G l∈tile E d w a (5+l)):
  Fits (tile E d w a 2) U B G:=by
 have hh:∀i,inputs U B G i∈tile E d w a (spanCost i):=by
  rintro (_|(_|i))
  · exact hU
  · exact hB
  · exact hG i.val (Nat.le_of_lt_succ i.isLt)
 intro f k hf
 have hs:=tile_subst ticket_eq hh (hf.pow 2)
 rw[map_pow] at hs
 have ht:=tile_mul hs hs
 rw[←pow_add] at ht
 rw[tile,box_power_eq E (Nat.mul_le_mul_left 2 hw)]
 simp only[tile,add_mul] at ht
 simpa only[←Nat.two_mul,←mul_assoc,mul_comm k 2] using ht
end
/- IrisRulingBox -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{σ ι:Type} [Fintype σ][Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable{P J:Ideal (MvPolynomial σ Ω)}{B U:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{d w n h:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
variable{x:K→σ→Ω}{t u:Finset K}{s:K}{g:Decoders}
def Coverage(P:Ideal A)(E:(Fin 3 ⊕ ι) ≃ σ)(d w:ℕ)(a:ι→ℕ):Prop:=
 ∀i:σ,MvPolynomial.X i∈tile E d w a 2∨ ∃c:Ω,MvPolynomial.X i-C c∈P
theorem Coverage.ladder(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈tile E d w a 1)(hG:∀l≤136504,G l∈tile E d w a (5+l)):
  Ladder P (tile E d w a 2) B G:=by
 refine⟨box_good ..,?_⟩
 intro J hp hj hd
 by_contra! h'
 have h:∀i:σ, ∃c:Ω,MvPolynomial.X i-C c∈J:=by
  intro i
  rcases q i with h|⟨c,hc⟩
  · by_contra! hn
    exact h' _ hn (fits_box hw h hB hG)
  · exact⟨c,hj hc⟩
 choose b hb using h
 have hf:zeroLocus Ω J⊆{b}:=by
  intro y hy
  apply Set.mem_singleton_iff.mpr
  ext i
  have hu:=hy _ (hb i)
  rw[map_sub,aeval_X,aeval_C] at hu
  exact sub_eq_zero.mp hu
 exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
  ((Set.finite_singleton _).subset hf))
theorem Coverage.price(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈tile E d w a 1)(hG:∀l≤136504,G l∈tile E d w a (5+l))
  (hg:Geo.Packet g s t h)(hd:h≤5433)(hs:u⊆t)
  (hc:Reads x g u B G 136504)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65611^n*mixed J (List.replicate n (tile E d w a 2)):=
 (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates(hw:1≤w)(hd:1≤d)
  (ha:∀i,0<a i∨ ∃c:Ω,MvPolynomial.X (seedSlot E i)-C c∈P):
  Coverage P E d w a:=by
 intro i
 obtain⟨i,rfl⟩:=E.surjective i
 rcases i with i|i
 · left
   rw[tile,boxSpace,mem_restrictSupport_iff]
   intro m hm
   rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
   subst m
   simp only[box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
    Sum.inl.injEq,reduceCtorEq,ite_false]
   fin_cases i<;>norm_num<;>omega
 · rcases ha i with h|h
   case inr=>exact Or.inr h
   left
   rw[tile,boxSpace,mem_restrictSupport_iff]
   intro m hm
   rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
   subst m
   simp only[box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
    Sum.inr.injEq,reduceCtorEq,ite_false]
   refine⟨by omega,by omega,?_⟩
   intro j
   split_ifs with h'
   · subst j;omega
   · omega
end
end
section
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
/- IrisRulingMotor -/
section
structure Motor where
 B:Raw
 force:Raw
 loss:Raw
namespace Motor
def turn(M:Motor)(f:Raw):Raw:=M.B*move f-M.force*pderiv 2 f
def num(M:Motor):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):BaseField)⁻¹ *
   (M.turn (M.num i)-(i:Raw)*M.loss*M.num i)
def Regular(M:Motor):=M.turn M.B=M.B*M.loss
def Exact(M:Motor)(x:Fin 5→BaseField):=
 ∀f,eval x (M.turn f)=eval x M.B*dX (eval x f)
variable(M:Motor){i:ℕ}{f:Raw}{y:Polynomial L}{c:L}{n:ℕ}
theorem turn_mul(f g:Raw):M.turn (f*g)=M.turn f*g+f*M.turn g:=by
 simp only[turn,move_mul,Derivation.leibniz,smul_eq_mul]
 ring
theorem turn_sub(f g:Raw):M.turn (f-g)=M.turn f-M.turn g:=by
 simp only[turn,move,drift,Flow.slope,pderivX_sub,map_sub]
 ring
theorem turn_pow(f:Raw)(i:ℕ):
  M.turn (f^i)=(i:Raw)*f^(i-1)*M.turn f:=by
 induction i with
 | zero=>
  have hh:=M.turn_mul 1 1
  simp only[one_mul,mul_one] at hh
  rw[pow_zero,show M.turn 1=0 from by linear_combination -hh]
  norm_num
 | succ i ih=>
  rw[pow_succ,M.turn_mul,ih]
  cases i with
  | zero=>simp
  | succ j=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ]
   rw[pow_succ f j]
   ring
theorem turn_coords
  (he:eval (coords y c n) M.force+eval (coords y c n) M.B*dX (coords y c n 2)=0):
  M.Exact (coords y c n):=by
 intro f
 rw[turn,map_sub,map_mul,map_mul,dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
 change _=_*(_+(eval (coords y c n) (pderiv 0 f)*dX (coords y c n 0) +
  (eval (coords y c n) (pderiv 1 f)*dX (coords y c n 1) +
   eval (coords y c n) (pderiv 2 f)*dX (coords y c n 2) +
   eval (coords y c n) (pderiv 3 f)*dX (coords y c n 3) +
   eval (coords y c n) (pderiv 4 f)*dX (coords y c n 4))))
 rw[phys0,phys1,phys3,phys4]
 simp only[move,Flow.slope,drift,map_add,map_mul,map_ofNat,eval_X]
 linear_combination -eval (coords y c n) (pderiv 2 f)*he
theorem hasse_step(i:ℕ)(y:Polynomial L):
  dX (ι (Polynomial.hasseDeriv i y))=(↑(i+1:ℕ):BaseField)*ι (Polynomial.hasseDeriv (i+1) y):=by
 have hh:=DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R:=L) 1 i) y
 rw[LinearMap.comp_apply,Polynomial.hasseDeriv_one,LinearMap.smul_apply,Nat.choose_one_right,
  add_comm 1 i,nsmul_eq_mul] at hh
 rw[dX_algebraMap,hh,map_mul,map_natCast]
theorem succ_ne(h:i+1≤136504):(↑(i+1:ℕ):BaseField)≠0:=by
 have hn:=nat_ne (n:=i+1) (by omega) (h.trans_lt Dp)
 intro he
 apply hn
 rw[←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct{x:Fin 5→BaseField}(hx:x 0=ι y)(hM:M.Regular)
  (he:M.Exact x)(hb:eval x M.B≠0)(hi:i≤136504):
  eval x (M.num i)=eval x M.B^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x M.loss=dX (eval x M.B):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←show M.turn M.B=_ from hM,he]
 induction i with
 | zero=>rw[num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
   dX_mul,dX_pow,hasse_step]
  apply mul_left_cancel₀ (succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end Motor
end
/- IrisRulingImplicit -/
section
def implicitMotor(H:Raw):Motor:={
 B:=(pderiv 2 H)^2
 force:=pderiv 2 H*move H
 loss:=2*(pderiv 2 H*move (pderiv 2 H)-move H*pderiv 2 (pderiv 2 H)) }
def activeMotor(H:Raw):Motor:={
 B:=Flow.slope H
 force:=move (move H)
 loss:=move (Flow.slope H) }
variable{H:Raw}{g:Decoders}{y:Polynomial L}{c:L}{n:ℕ}{s z:K}{Γ:Finset K}
theorem implicit_regular(H:Raw):(implicitMotor H).Regular:=by
 simp only[Motor.Regular,Motor.turn,implicitMotor,sq,move_mul,Derivation.leibniz,smul_eq_mul]
 ring
theorem active_regular(h:degreeOf 2 H=0):(activeMotor H).Regular:=by
 have he:pderiv 2 (pderiv 1 H)=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm
   (Nat.eq_zero_of_le_zero ((Atlas71.Multi.deriv_degree _ _ H).trans h.le)))
 simp only[Motor.Regular,Motor.turn,activeMotor,Flow.slope,two_mul,map_add,he]
 ring
theorem move_total(H:Raw):
  eval (coords y c n) (move H)+eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) =
  dX (eval (coords y c n) H):=by
 rw[dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
 change _=_+(eval (coords y c n) (pderiv 0 H)*dX (coords y c n 0) +
  (eval (coords y c n) (pderiv 1 H)*dX (coords y c n 1) +
   eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) +
   eval (coords y c n) (pderiv 3 H)*dX (coords y c n 3) +
   eval (coords y c n) (pderiv 4 H)*dX (coords y c n 4)))
 rw[phys0,phys1,phys3,phys4]
 simp only[move,Flow.slope,drift,map_add,map_mul,map_ofNat,eval_X]
 ring
theorem implicit_exact(hz:eval (coords y c n) H=0):
  (implicitMotor H).Exact (coords y c n):=by
 apply Motor.turn_coords
 have he:=move_total (y:=y) (c:=c) (n:=n) H
 rw[hz,dX_zero] at he
 simp only[implicitMotor,map_mul,map_pow]
 linear_combination eval (coords y c n) (pderiv 2 H)*he
theorem active_slope(hw:degreeOf 2 H=0):pderiv 2 (move H)=Flow.slope H:=by
 have hm:degreeOf 2 (pderivX H)=0:=Nat.eq_zero_of_le_zero
  (degreeOf_le_iff.mpr fun _ h=>degreeOf_le_iff.mp hw.le _ (support_pderivX_subset H h))
 have ha (F:Raw) (hf:degreeOf 2 F=0):pderiv 2 F=0:=
  pderiv_eq_zero_of_notMem_vars (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hf)
 have h₁ (i:Fin 5):pderiv 2 (pderiv i H)=0:=
  ha _ (Nat.eq_zero_of_le_zero ((Atlas71.Multi.deriv_degree _ _ H).trans hw.le))
 simp only[move,drift,Flow.slope,two_mul,map_add,ha _ hm,Derivation.leibniz,smul_eq_mul,h₁,
  pderiv_X_self,pderiv_X_of_ne (by decide:(1:Fin 5)≠2)]
 ring
theorem active_exact(hw:degreeOf 2 H=0)(hz:eval (coords y c n) H=0):
  (activeMotor H).Exact (coords y c n):=by
 apply Motor.turn_coords
 have he:=move_total (y:=y) (c:=c) (n:=n) (move H)
 rw[coords_eval H hw,hz,dX_zero,dX_zero,active_slope hw] at he
 exact he
theorem Motor.sample(M:Motor)(hm:M.Regular)
  (he:M.Exact (physicalPoint g s z))
  (hb:eval (point g s z) (includeRaw M.B)≠0){i:ℕ}(hi:i≤136504):
  eval (point g s z) (includeRaw (M.num i))=eval (point g s z) (includeRaw M.B)^i *
   embed (Polynomial.hasseDeriv i (g z)):=by
 rw[←aeval_eq_eval,raw_eval] at hb
 rw[←aeval_eq_eval,raw_eval,raw_eval]
 have hn:eval (physicalPoint g s z) M.B≠0:=fun h=>hb (by rw[h,map_zero])
 rw[M.correct (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
  liftPoly,Polynomial.hasseDeriv_map]
 rfl
theorem implicit_reads(hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0):
  Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
   (fun i=>includeRaw ((implicitMotor H).num i)) 136504:=by
 intro z hm i hi
 refine Motor.sample _ (implicit_regular _) ?_ (hb z hm) hi
 apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
 have he:=hz z hm
 rw[raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
 exact he
end
end
/- IrisRulingRates -/
section
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (support_partial)
local notation "v" => MvPolynomial.X
variable{F G H:Raw}{d w m n:ℕ}{a b:Fin 2→ℕ}
def Bound(F:Raw)(d w:ℕ)(a:Fin 2→ℕ):Prop:=
 F∈boxSpace slots BaseField d w a
theorem bound_iff:Bound F d w a↔
  ∀e∈F.support,e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a 0∧e 4≤a 1:=by
 rw[Bound,boxSpace,mem_restrictSupport_iff]
 constructor
 · exact fun h _ he=>⟨(h he).1,(h he).2.1,(h he).2.2 0,(h he).2.2 1⟩
 intro h e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h e he
 exact⟨h₁,h₂,fun i=>by fin_cases i<;>first | exact h₃ | exact h₄⟩
theorem bound_raw:Bound F d w a↔includeRaw F∈boxSpace slots Ω d w a:=by
 rw[Bound,boxSpace,boxSpace,mem_restrictSupport_iff,mem_restrictSupport_iff,raw_support]
theorem Bound.mono(h:Bound F d w a)(hd:d≤ m)(hw:w≤n)(ha:∀i,a i≤b i):
  Bound F m n b:=box_incl slots hd hw ha h
theorem Bound.mono_idx(h:Bound F d w a)(hw:w≤n):Bound F d n a:=
 h.mono le_rfl hw (fun _=>le_rfl)
theorem Bound.mul(h:Bound F d w a)(h':Bound G m n b):
  Bound (F*G) (d+m) (w+n) (fun i=>a i+b i):=box_mul slots h h'
theorem Bound.add(h:Bound F d w a)(h':Bound G d w a):
  Bound (F+G) d w a:=(boxSpace ..).add_mem h h'
theorem Bound.sub(h:Bound F d w a)(h':Bound G d w a):
  Bound (F-G) d w a:=(boxSpace ..).sub_mem h h'
theorem Bound.const_mul(h:Bound F d w a)(c:BaseField):
  Bound (C c*F) d w a:=by
 rw[←smul_eq_C_mul];exact(boxSpace ..).smul_mem _ h
theorem Bound.nat_mul(h:Bound F d w a)(k:ℕ):Bound ((k:Raw)*F) d w a:=by
 simpa using h.const_mul k
theorem Bound.two_mul(h:Bound F d w a):Bound (2*F) d w a:=by
 rw[_root_.two_mul];exact h.add h
theorem Bound.third(h:Bound F d w a):Bound (pderiv 2 F) d (w-2) a:=by
 apply bound_iff.mpr
 intro e he
 have hh:=bound_iff.mp h _ (support_partial he)
 simp at hh
 omega
theorem Bound.second(h:Bound F d w a):Bound (pderiv 1 F) d (w-1) a:=by
 apply bound_iff.mpr
 intro e he
 have hh:=bound_iff.mp h _ (support_partial he)
 simp at hh
 omega
theorem Bound.hop(h:Bound F d w a)(i j:Fin 5)
  (hc:(i=0∧j=1)∨(i=1∧j=2)):Bound (v j*pderiv i F) d (w+1) a:=by
 apply bound_iff.mpr
 intro e he
 rw[support_X_mul] at he
 obtain⟨m,hm,rfl⟩:=Finset.mem_map.mp he
 have hh:=bound_iff.mp h _ (support_partial hm)
 change (Finsupp.single j (1:ℕ)+m) 0+(Finsupp.single j (1:ℕ)+m) 1 +
  (Finsupp.single j (1:ℕ)+m) 2≤d∧(Finsupp.single j (1:ℕ)+m) 1 +
  2*(Finsupp.single j (1:ℕ)+m) 2≤w+1∧(Finsupp.single j (1:ℕ)+m) 3≤a 0 ∧
  (Finsupp.single j (1:ℕ)+m) 4≤a 1
 rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>simp at hh ⊢<;>omega
theorem Bound.move(h:Bound F d w a):Bound (Flow.move F) d (w+1) a:=by
 have he:Bound (pderivX F) d w a:=
  bound_iff.mpr fun _ he=>bound_iff.mp h _ (support_pderivX_subset F he)
 rw[Flow.move,drift,Flow.slope,mul_left_comm (v 2) 2]
 exact((he.mono_idx (Nat.le_succ _)).add (h.hop _ _ (.inl ⟨rfl,rfl⟩))).add
  (h.hop _ _ (.inr ⟨rfl,rfl⟩)).two_mul
end
end Iris71.Geo.Ruling
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRulingSpeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
section
open MvPolynomial Finset Flow Atlas71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w m n:ℕ}{a b:Fin 2→ℕ}{M:Motor}
structure Speed(M:Motor) (d w:ℕ) (a:Fin 2→ℕ):Prop where
 positive:1≤w
 range:w≤d
 denominator:Bound M.B d (w-1) a
 force:Bound M.force d (w+2) a
 loss:Bound M.loss d w a
theorem Speed.num(q:Speed M d w a)(i:ℕ):
  Bound (M.num i) ((5+i)*d) ((5+i)*w) (fun j=>(5+i)*a j):=by
 have h₀:=q.positive
 have h₁:=q.range
 induction i with
 | zero=>
  rw[Motor.num]
  apply bound_iff.mpr
  intro e he
  rw[support_X,mem_singleton] at he
  subst e
  simp
  omega
 | succ i ih=>
  have h₂:2≤(5+i)*w:=by rw[add_mul];omega
  rw[Motor.num,Motor.turn,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact(q.denominator.mul ih.move).mono (by omega) (by omega)
       (fun j=>by omega)
    exact(q.force.mul ih.third).mono (by omega) (by omega)
     (fun j=>by omega)
  exact((q.loss.nat_mul i).mul ih).mono (by omega) (by omega)
   (fun j=>by omega)
theorem Speed.tile_B(q:Speed M d w a):includeRaw M.B∈tile slots d w a 1:=by
 simp only[tile,one_mul]
 exact bound_raw.mp (q.denominator.mono_idx (Nat.sub_le ..))
theorem Speed.tile_G(q:Speed M d w a)(i:ℕ):
  includeRaw (M.num i)∈tile slots d w a (5+i):=bound_raw.mp (q.num i)
theorem implicit_speed(h:Bound H d w a)(hw:1≤w)(hd:w≤d):
  Speed (implicitMotor H) (2*d) (2*w) (fun i=>2*a i):=by
 refine⟨by omega,by omega,?_,?_,?_⟩
 · simp only[implicitMotor,sq]
   exact(h.third.mul h.third).mono (by omega) (by omega) (fun i=>by omega)
 · exact(h.third.mul h.move).mono (by omega) (by omega) (fun i=>by omega)
 apply Bound.two_mul
 exact Bound.sub
  ((h.third.mul h.third.move).mono (by omega) (by omega) (fun i=>by omega))
  ((h.move.mul h.third.third).mono (by omega) (by omega) (fun i=>by omega))
theorem active_speed(h:Bound H d w a)(hw:1≤w)(hd:w≤d):
  Speed (activeMotor H) d w a:=by
 refine⟨hw,hd,h.second.two_mul,h.move.move,?_⟩
 exact h.second.two_mul.move.mono_idx (by omega)
end
section
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
/- IrisRulingPrice -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{a:Fin 2→ℕ}{M:Motor}
variable{P:Ideal R}{g:Decoders}{s:K}{t Γ:Finset K}
theorem Speed.price(q:Speed M d w a)(hp:P.IsPrime)(hn:dim P=n)
  (ha:∀i,0<a i∨ ∃c:Ω,v (seedSlot slots i)-C c∈P)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hon:On g s P Γ)
  (hc:Reads (point g s) g Γ (includeRaw M.B) (fun i=>includeRaw (M.num i)) 136504)
  (hb:∀z∈Γ,eval (point g s z) (includeRaw M.B)≠0):
  (Γ.card:ℚ)≤65611^n*mixed P (List.replicate n (tile slots d w a 2)):=
 (Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).price q.range
  q.tile_B (fun i _=>q.tile_G i) hg hh hs hc hb (point_injective g s).injOn
  hp le_rfl hn hon
theorem implicit_sep(z:K):
  eval (point g s z) (includeRaw (implicitMotor H).B)≠0↔
   aeval (point g s z) (pderiv 2 (includeRaw H))≠0:=by
 simp only[implicitMotor,map_pow,includeRaw,pderiv_map,aeval_eq_eval,ne_eq,
  pow_eq_zero_iff (by decide:(2:ℕ)≠0)]
theorem implicit_price(hw:1≤w)(hd:w≤d)
  (hF:includeRaw H∈boxSpace slots Ω d w a)(hp:P.IsPrime)(hn:dim P=n)
  (ha:∀i,0<a i∨ ∃c:Ω,v (seedSlot slots i)-C c∈P)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hon:On g s P Γ)
  (hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))≠0):
  (Γ.card:ℚ)≤65611^n *
   mixed P (List.replicate n (tile slots (2*d) (2*w) (fun i=>2*a i) 2)):=by
 have ha':∀i,0<2*a i∨ ∃c:Ω,v (seedSlot slots i)-C c∈P:=by
  intro i
  rcases ha i with h|h
  · exact .inl (by omega)
  · exact .inr h
 have he:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0:=
  fun z hz=>(implicit_sep _).mpr (hb z hz)
 exact(implicit_speed (bound_raw.mpr hF) hw hd).price hp hn ha' hg hh hs hon
  (implicit_reads hz he) he
end
/- IrisRulingJet -/
section
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:Motor}
variable{J:Ideal JetRing}{g:Decoders}{s:K}{t Γ:Finset K}{F:R}
def jets(g:Decoders)(s z:K):Fin 3→Ω:=point g s z ∘ xSlot slots
theorem jets_inj(hg:Geo.Packet g s t h)(hs:Γ⊆t):Set.InjOn (jets g s) ↑Γ:=by
 obtain⟨r,B,V,F,a,q,_⟩:=hg
 intro x hx y hy he
 apply q.inj (hs hx) (hs hy)
 exact embed_injective (congrFun he 0)
theorem jets_eval(g:Decoders)(s z:K)(F:JetRing):
  eval (jets g s z) F=eval (point g s z) (fromJet F):=
 (eval_rename _ _ _).symm
theorem pull_jet(hf:F∈tile slots d w ![0,0] n):
  ∃f:JetRing,f∈tile threeSlots d w (fun _=>0) n∧fromJet f=F:=by
 have hh:(fun i=>n*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[tile,hh,←carry_box] at hf
 obtain⟨f,hm,he⟩:=hf
 exact⟨f,by simp only[tile,mul_zero];exact hm,he⟩
theorem Speed.jet_price(q:Speed M d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hc:Reads (point g s) g Γ (includeRaw M.B) (fun i=>includeRaw (M.num i)) 136504)
  (hb:∀z∈Γ,eval (point g s z) (includeRaw M.B)≠0):
  (Γ.card:ℚ)≤65611^n*mixed J (List.replicate n (tile threeSlots d w (fun _=>0) 2)):=by
 obtain⟨A,hA,ha⟩:=pull_jet q.tile_B
 choose G hG hg' using fun i=>pull_jet (q.tile_G i)
 have he:Coverage J threeSlots d w (fun _=>0):=
  Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i=>Fin.elim0 i)
 refine he.price q.range hA (fun i _=>hG i) hg hh hs ?_ ?_
  (jets_inj hg hs) hp le_rfl hn hon
 · intro z hz i hi
   rw[jets_eval,jets_eval,hg',ha];exact hc z hz i hi
 intro z hz
 rw[jets_eval,ha];exact hb z hz
theorem static_price(hw:1≤w)(hd:w≤d)
  (hF:includeRaw H∈boxSpace slots Ω d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))≠0):
  (Γ.card:ℚ)≤65611^n *
   mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _=>0) 2)):=by
 have he:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0:=
  fun z hz=>(implicit_sep _).mpr (hb z hz)
 have hq:=implicit_speed (bound_raw.mpr hF) hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 exact hq.jet_price hp hn hg hh hs hon (implicit_reads hz he) he
end
end
/- IrisRulingGraph -/
section
open Koala73.Geometry MvPolynomial Finset Flow
open Atlas71.Multi (deriv_degree)
local notation "v" => MvPolynomial.X
variable{H:Raw}{d:ℕ}{P:Ideal R}{F R₀ D N Q:R}
theorem freeW_add(h:degreeOf 2 F=0)(h':degreeOf 2 Q=0):
  degreeOf 2 (F+Q)=0:=Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le h.le h'.le))
theorem freeW_mul(h:degreeOf 2 F=0)(h':degreeOf 2 Q=0):
  degreeOf 2 (F*Q)=0:=Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw[h,h']))
theorem freeW_pow(h:degreeOf 2 F=0)(n:ℕ):
  degreeOf 2 (F^n)=0:=Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by simp[h]))
theorem clear_W(hq:Q=N+v 2*D)(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)(F:R):
  ∃(n:ℕ) (q f:R),degreeOf 2 f=0∧F*D^n=q*Q+f:=by
 induction F using MvPolynomial.induction_on with
 | C c=>exact⟨0,0,C c,degreeOf_C ..,by simp⟩
 | add g h hg hh=>
  obtain⟨m,q,f,hf,he⟩:=hg
  obtain⟨n,r,k,hk,hv⟩:=hh
  refine⟨m+n,q*D^n+r*D^m,f*D^n+k*D^m,
   freeW_add (freeW_mul hf (freeW_pow hd _)) (freeW_mul hk (freeW_pow hd _)),?_⟩
  rw[pow_add]
  linear_combination D^n*he+D^m*hv
 | mul_X g i hg=>
  obtain⟨m,q,f,hf,he⟩:=hg
  by_cases hi:i=2
  · subst i
    refine⟨m+1,q*v 2*D+f,-(f*N),by rw[degreeOf_neg];exact freeW_mul hf hn,?_⟩
    rw[pow_succ]
    linear_combination v 2*D*he-f*hq
  refine⟨m,q*v i,f*v i,freeW_mul hf (degreeOf_X_of_ne (Ne.symm hi)),?_⟩
  linear_combination v i*he
structure Graph(P:Ideal R) (H:Raw):Prop where
 prime:P.IsPrime
 free:degreeOf 2 H=0
 test:∀f:R,degreeOf 2 f=0→(f∈P↔includeRaw H∣f)
 live:includeRaw (Flow.slope H)∉P
 law:includeRaw (move H)∈P
theorem graph_of_plane(hp:P.IsPrime)(q:PlaneLaw P F d)(l:Lift F H)
  (hy:0<planeY F)(hl:planeY F<p7000)
  (he:F∣includeRaw H)(hz:includeRaw (move H)∈P):Graph P H:=by
 obtain⟨a,ha,hα⟩:=l.proportional he
 obtain⟨hw,hn⟩:=l.regular hy hl q.free he
 refine⟨hp,(l.fits q.free).free,?_,fun h=>hn ((q.test _ hw).mp h),hz⟩
 intro f hf
 rw[q.test f hf,hα]
 refine⟨fun h=>dvd_trans ?_ h,fun h=>dvd_trans (dvd_mul_left ..) h⟩
 exact⟨C a⁻¹,by rw[mul_right_comm,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]⟩
theorem Graph.main(q:Graph P H):includeRaw H∈P:=
 (q.test _ ((raw_var _ _).trans q.free)).mpr dvd_rfl
theorem Graph.eliminate(q:Graph P H)(hf:F∈P):
  ∃(n:ℕ) (A B:R),F*includeRaw (Flow.slope H^n) =
   A*includeRaw (move H)+B*includeRaw H:=by
 have h₀:degreeOf 2 (pderivX H)=0:=Nat.eq_zero_of_le_zero
  (degreeOf_le_iff.mpr fun _ h=>degreeOf_le_iff.mp q.free.le _ (support_pderivX_subset H h))
 have h₁ (i:Fin 5):degreeOf 2 (pderiv i H)=0:=
  Nat.eq_zero_of_le_zero ((deriv_degree _ _ H).trans q.free.le)
 have hD:degreeOf 2 (includeRaw (Flow.slope H))=0:=by
  rw[raw_var,Flow.slope,two_mul]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le (h₁ 1).le (h₁ 1).le))
 have hN:degreeOf 2 (includeRaw (drift H))=0:=by
  rw[drift,map_add,map_mul,show includeRaw (v 1)=v 1 from map_X ..]
  exact freeW_add ((raw_var ..).trans h₀)
   (freeW_mul (degreeOf_X_of_ne (by decide)) ((raw_var ..).trans (h₁ 0)))
 have hQ:includeRaw (move H)=includeRaw (drift H)+v 2*includeRaw (Flow.slope H):=by
  rw[move,map_add,map_mul,show includeRaw (v 2)=v 2 from map_X ..]
 obtain⟨n,A,f,hw,he⟩:=clear_W hQ hD hN F
 have hm:f∈P:=by
  apply(P.add_mem_iff_right (P.mul_mem_left A q.law)).mp
  rw[←he];exact P.mul_mem_right _ hf
 obtain⟨B,hB⟩:=(q.test _ hw).mp hm
 exact⟨n,A,B,by rw[map_pow,he,hB,mul_comm _ B]⟩
end
section
open Koala73.Geometry MvPolynomial Flow
/- IrisRulingTangent -/
section
variable{H f g:Raw}{P:Ideal R}{F:R}{M:Motor}
theorem Motor.turn_add(M:Motor)(f g:Raw):M.turn (f+g)=M.turn f+M.turn g:=by
 simp only[Motor.turn,move,drift,Flow.slope,pderivX_add,map_add]
 ring
theorem Graph.decompose(q:Graph P H)(hf:F∈P)(l:Ω →ₗ[BaseField] BaseField):
  ∃(n:ℕ) (A B:Raw),extract l F*(Flow.slope H)^n=A*move H+B*H:=by
 obtain⟨n,A,B,he⟩:=q.eliminate hf
 have hh:=congrArg (extract l) he
 rw[extract_add,extract_mul,extract_mul,extract_mul] at hh
 exact⟨n,_,_,hh⟩
theorem Graph.contract(q:Graph P H)(hf:F∈P)(l:Lift F f):includeRaw f∈P:=by
 obtain⟨L,rfl⟩:=l.source
 obtain⟨n,A,B,he⟩:=q.decompose hf L
 have hm:includeRaw (extract L F)*includeRaw (Flow.slope H)^n∈P:=by
  rw[←map_pow,←map_mul,he,map_add,map_mul,map_mul]
  exact P.add_mem (P.mul_mem_left _ q.law) (P.mul_mem_left _ q.main)
 exact(q.prime.mem_or_mem hm).resolve_right fun h=>q.live (q.prime.mem_of_pow_mem n h)
theorem unit_projection:∃l:Ω →ₗ[BaseField] BaseField,l 1=1:=by
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero BaseField (one_ne_zero:(1:Ω)≠0)
 exact⟨(l 1)⁻¹•l,by rw[LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hl]⟩
theorem Graph.raw_decompose(q:Graph P H)(hf:includeRaw f∈P):
  ∃(n:ℕ) (A B:Raw),f*(Flow.slope H)^n=A*move H+B*H:=by
 obtain⟨l,hl⟩:=unit_projection
 have he:extract l (includeRaw f)=f:=by
  have hh:=extract_mul l (C 1) f
  rw[extract_C,hl,map_one,map_one,one_mul,one_mul] at hh
  exact hh
 rw[←he]
 exact q.decompose hf l
theorem Graph.tangent(q:Graph P H)(hf:f∈P.comap includeRaw):
  (activeMotor H).turn f∈P.comap includeRaw:=by
 let J:=P.comap includeRaw
 have hp:=q.prime.comap includeRaw
 have hm:H∈J:=q.main
 have hq:move H∈J:=q.law
 have h₁:(activeMotor H).turn H∈J:=by
  have hw:pderiv 2 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h q.free)
  rw[Motor.turn,hw,mul_zero,sub_zero];exact J.mul_mem_left _ hq
 have h₂:(activeMotor H).turn (move H)=0:=by
  simp only[Motor.turn,activeMotor,active_slope q.free];ring
 obtain⟨n,A,B,he⟩:=q.raw_decompose (f:=f) hf
 have hh:(activeMotor H).turn (f*(Flow.slope H)^n)∈J:=by
  rw[he,Motor.turn_add,Motor.turn_mul,Motor.turn_mul,h₂,mul_zero,add_zero]
  exact J.add_mem (J.mul_mem_left _ hq)
   (J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_left _ h₁))
 rw[Motor.turn_mul] at hh
 have h₃:=(J.add_mem_iff_left (J.mul_mem_right _ hf)).mp hh
 exact(hp.mem_or_mem h₃).resolve_right fun h=>q.live (hp.mem_of_pow_mem n h)
end
/- IrisRulingTransfer -/
section
variable{H f g:Raw}{P:Ideal R}{F:R}{M N:Motor}{J:Ideal Raw}
structure Along(J:Ideal Raw) (M N:Motor):Prop where
 prime:J.IsPrime
 left:M.Regular
 right:N.Regular
 tangent:∀{f:Raw},f∈J→M.turn f∈J
 live:N.B∉J
 pair:∀v,N.B*M.turn v-M.B*N.turn v∈J
theorem Along.denom(q:Along J M N):M.turn N.B-M.B*N.loss∈J:=by
 have h:=q.pair N.B
 rw[show N.turn N.B=_ from q.right,mul_left_comm M.B] at h
 refine(q.prime.mem_or_mem ?_).resolve_left q.live
 rw[mul_sub]
 exact h
def gap(M N:Motor)(i:ℕ):Raw:=N.B^i*M.num i-M.B^i*N.num i
theorem gap_step(h:M.Regular)(i:ℕ):
  gap M N (i+1)=C (↑(i+1:ℕ):BaseField)⁻¹ *
   (N.B*M.turn (gap M N i) -
    (i:Raw)*(N.B*M.loss+M.B*N.loss)*gap M N i +
    M.B^i*(N.B*M.turn (N.num i)-M.B*N.turn (N.num i)) -
    (i:Raw)*N.B^i*M.num i*(M.turn N.B-M.B*N.loss)):=by
 rw[gap,gap,Motor.turn_sub,Motor.turn_mul,Motor.turn_mul,Motor.turn_pow,Motor.turn_pow,
  show M.turn M.B=_ from h,Motor.num,Motor.num]
 cases i with
 | zero=>simp;ring
 | succ i=>
  simp only[Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
  ring
theorem Along.gaps(q:Along J M N)(i:ℕ):gap M N i∈J:=by
 induction i with
 | zero=>simp[gap,Motor.num]
 | succ i ih=>
  rw[gap_step q.left]
  apply J.mul_mem_left
  exact J.sub_mem (J.add_mem (J.sub_mem (J.mul_mem_left _ (q.tangent ih)) (J.mul_mem_left _ ih))
   (J.mul_mem_left _ (q.pair _))) (J.mul_mem_left _ q.denom)
theorem Graph.along(q:Graph P H)(hf:includeRaw f∈P)
  (hb:includeRaw (pderiv 2 f)∉P):
  Along (P.comap includeRaw) (activeMotor H) (implicitMotor f):=by
 let J:=P.comap includeRaw
 have hp:=q.prime.comap includeRaw
 refine⟨hp,active_regular q.free,implicit_regular _,fun h=>q.tangent h,
  fun h=>hb (hp.mem_of_pow_mem 2 h),?_⟩
 intro v
 have hh:(activeMotor H).turn f∈J:=q.tangent hf
 have he:=J.mul_mem_left (pderiv 2 f*pderiv 2 v) hh
 convert he using 1
 simp only[implicitMotor,Motor.turn]
 ring
theorem Graph.recover(q:Graph P H)(hf:includeRaw f∈P)
  (hb:includeRaw (pderiv 2 f)∉P){x:Fin 5→Ω}(hx:x∈zeroLocus Ω P)
  (hi:eval x (includeRaw (implicitMotor f).B)≠0)(n:ℕ)(v:Ω)
  (h:eval x (includeRaw ((implicitMotor f).num n)) =
   eval x (includeRaw (implicitMotor f).B)^n*v):
  eval x (includeRaw ((activeMotor H).num n))=eval x (includeRaw (activeMotor H).B)^n*v:=by
 have he:=hx _ (show includeRaw (gap (activeMotor H) (implicitMotor f) n)∈P from
  (q.along hf hb).gaps n)
 rw[aeval_eq_eval,gap] at he
 simp only[map_sub,map_mul,map_pow,h] at he
 exact mul_left_cancel₀ (pow_ne_zero n hi) ((sub_eq_zero.mp he).trans (mul_left_comm ..))
end
end
/- IrisRulingMoved -/
section
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{H f:Raw}{d w n h:ℕ}{a:Fin 2→ℕ}{M:Motor}
variable{P J:Ideal R}{g:Decoders}{s:K}{t Γ Λ:Finset K}{x:K→Fin 5→Ω}
def Agrees(x:K→Fin 5→Ω)(g:Decoders)(s:K)(Γ:Finset K):Prop:=
 ∀z∈Γ,x z ∘ xSlot slots=jets g s z
theorem Agrees.inj(e:Agrees x g s Γ)(hg:Geo.Packet g s t h)(hs:Γ⊆t):
  Set.InjOn x ↑Γ:=by
 intro z hz y hy he
 apply jets_inj hg hs hz hy
 rw[←e z hz,←e y hy,he]
theorem Agrees.static(e:Agrees x g s Γ){F:R}{i:ℕ}
  (ha:F∈tile slots d w ![0,0] i)(z:K)(hz:z∈Γ):
  eval (x z) F=eval (point g s z) F:=by
 obtain⟨b,_,rfl⟩:=pull_jet ha
 rw[fromJet,eval_rename,e z hz]
 exact jets_eval g s z b
structure BaseReading(f:Raw) (P:Ideal R) (d w:ℕ):Prop where
 speed:Speed (implicitMotor f) d w ![0,0]
 main:includeRaw f∈P
 live:includeRaw (pderiv 2 f)∉P
structure Shifted(f:Raw) (P:Ideal R) (x:K→Fin 5→Ω) (g:Decoders) (s:K)
  (Γ:Finset K):Prop where
 agrees:Agrees x g s Γ
 on:∀z∈Γ,x z∈zeroLocus Ω P
 static:∀z∈Γ,aeval (point g s z) (includeRaw f)=0
 sep:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw f))≠0
theorem Shifted.weaken(q:Shifted f P x g s Γ)(hl:Λ⊆Γ):Shifted f P x g s Λ:=
 ⟨fun z hz=>q.agrees z (hl hz),fun z hz=>q.on z (hl hz),
  fun z hz=>q.static z (hl hz),fun z hz=>q.sep z (hl hz)⟩
theorem Shifted.live(q:Shifted f P x g s Γ)(r:BaseReading f P d w)(z:K)(hz:z∈Γ):
  eval (x z) (includeRaw (implicitMotor f).B)≠0:=by
 rw[q.agrees.static r.speed.tile_B z hz]
 exact(implicit_sep _).mpr (q.sep z hz)
theorem Shifted.reads(q:Shifted f P x g s Γ)(r:BaseReading f P d w):
  Reads x g Γ (includeRaw (implicitMotor f).B)
   (fun i=>includeRaw ((implicitMotor f).num i)) 136504:=by
 have he:=implicit_reads q.static (fun z hz=>(implicit_sep _).mpr (q.sep z hz))
 intro z hz i hi
 rw[q.agrees.static (r.speed.tile_G i) z hz,q.agrees.static r.speed.tile_B z hz]
 exact he z hz i hi
theorem Shifted.active(q:Shifted f P x g s Γ)(r:BaseReading f P d w)(p:Graph P H):
  Reads x g Γ (includeRaw (activeMotor H).B)
   (fun i=>includeRaw ((activeMotor H).num i)) 136504:=
 fun z hz i hi=>p.recover r.main r.live (q.on z hz) (q.live r z hz) i _
  (q.reads r z hz i hi)
theorem Speed.mass(q:Speed M d w a)
  (ha:∀i,0<a i∨ ∃c:Ω,v (seedSlot slots i)-C c∈J)
  (hp:J.IsPrime)(hn:dim J=n)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hi:Set.InjOn x ↑Γ)
  (hc:Reads x g Γ (includeRaw M.B) (fun i=>includeRaw (M.num i)) 136504)
  (hb:∀z∈Γ,eval (x z) (includeRaw M.B)≠0):
  mass x Γ n J≤65611^n*mixed J (List.replicate n (tile slots d w a 2)):=
 ((Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).ladder q.range
  q.tile_B (fun i _=>q.tile_G i)).mass_bound hg hh hs hc hb hi hp le_rfl hn
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
/- IrisRulingCut -/
section
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{L:List (Ideal (MvPolynomial σ Ω))}{u:Finset K}
variable{t n d:ℕ}{g:MvPolynomial σ Ω}{b:ℚ}
variable{D:Submodule Ω (MvPolynomial σ Ω)}
variable{l:List (Submodule Ω (MvPolynomial σ Ω))}
theorem mass_card(hp:P.IsPrime)(hd:dim P=n)(hz:∀z∈u,x z∈zeroLocus Ω P):
  (u.card:ℚ)≤ mass x u n P:=by
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n P:=Finset.sum_le_sum (fun z hx=>probe_lower hp hd (hz z hx))
theorem mass_cut(H:Divisor P g n L)(hl:ProperList l)(hlen:l.length=n)
  (hD:Good D)(hQ:g∈D)
  (ha:∀J∈L,mass x u n J≤b*mixed J l)(hb:0≤b)
  (hτ:∀z∈u,g∈thick (x z) t):
  (t:ℚ)*mass x u (n+1) P≤b*mixed P (D::l):=by
 have hh: ∑z∈u,(L.map ((probe (x z)).mass n)).sum ≤
   b*(L.map (fun J=>mixed J l)).sum:=by
  clear H
  induction L with
  | nil=>simp
  | cons J L ih=>
   simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
   exact add_le_add (ha J (List.mem_cons_self ..)) (ih (fun _ h=>ha _ (List.mem_cons_of_mem _ h)))
 have hh':=H.globals _ _ hl hlen hD hQ
 refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
 rw[mass,Finset.mul_sum]
 exact Finset.sum_le_sum fun z hz=>H.germs _ _ (probe_order (hτ z hz))
theorem mass_subdivide(P:Ideal A)(x:K→σ→Ω)(u:Finset K)(n:ℕ)(p:K→ Prop):
  mass x u n P=mass x (u.filter p) n P+mass x (u.filter (fun z=> ¬p z)) n P:=
 (Finset.sum_filter_add_sum_filter_not u p _).symm
theorem mass_filter(P:Ideal A)(x:K→σ→Ω)(u:Finset K)(n:ℕ):
  mass x u n P=mass x (u.filter fun z=>x z∈zeroLocus Ω P) n P:=
 (Finset.sum_subset (filter_subset _ _) (fun z hz hn=>
  probe_away (fun h=>hn (mem_filter.mpr ⟨hz,h⟩)))).symm
theorem mass_curve(hp:P.IsPrime)(hd:dim P=1)(hi:Set.InjOn x ↑u)
  (hD:Good D)(hQ:g∈D)(hg:g∉P)
  (hz:∀z∈u,aeval (x z) g=0):mass x u 1 P≤ mixed P [D]:=by
 obtain⟨L,H⟩:=proper_cut (n:=0) hp hg hd
 have he:=mass_cut H (l:=[]) (by simp[ProperList]) rfl hD hQ (b:=1)
  (fun J hj=>by rw[one_mul];exact mass_zero (H.has J hj).1 (H.has J hj).2.2.2 hi)
  zero_le_one (fun z hz'=>thick_one.mpr (hz z hz'))
 simpa using he
end
/- IrisRulingSlice -/
section
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{u:Finset K}{x:K→Fin 5→Ω}
variable{g:R}{D E:System}{c:Ω}
theorem slicing_mem(c:Ω):v 3-C c∈S:=by
 apply S.sub_mem
 · rw[S_varied,varied]
   exact Submodule.subset_span (by simp)
 exact Submodule.one_le.mpr S_good.1 (Submodule.mem_one.mpr ⟨c,rfl⟩)
theorem choose_slice(L:List (Ideal R)):
  ∃bad:Finset Ω, ∀c∉bad, ∀J∈L,J.IsPrime→v 3-C c∉J:=by
 let pick (J:Ideal R):=if h:∃a:Ω,v 3-C a∈J then h.choose else 0
 refine⟨L.toFinset.image pick,?_⟩
 intro c hc J hj hp hv
 have he:∃a:Ω,v 3-C a∈J:=⟨c,hv⟩
 have hh:v 3-C (pick J)∈J:=by
  unfold pick;rw[dif_pos he];exact he.choose_spec
 have hz:C (pick J-c)∈J:=by
  rw[map_sub]
  convert J.sub_mem hv hh using 1
  ring
 have hu:pick J=c:=by
  by_contra hn
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr hn)).map _))
 exact hc (Finset.mem_image.mpr ⟨J,List.mem_toFinset.mpr hj,hu⟩)
theorem slice_thick(hs:∀z∈u,x z 3=c)(z:K)(hz:z∈u):
  v 3-C c∈thick (x z) 1:=by
 rw[thick_one,map_sub,aeval_X,aeval_C,hs z hz];exact sub_self _
theorem slice_main(hp:Parent P false)(hD:Good D)(hs:∀z∈u,x z 3=c)
  (hz:∀z∈u,x z∈zeroLocus Ω P)
  (h:∀J:Ideal R,J.IsPrime→dim J=2→mass x u 2 J≤65611^2*mixed J [D,D]):
  (u.card:ℚ)≤65611^2*mixed P [S,D,D]:=by
 obtain⟨L,H⟩:=proper_cut (n:=2) hp.prime (seed_first hp.seeds c) hp.size
 have hl:ProperList [D,D]:=by simpa[ProperList] using hD
 have hh:=mass_cut H hl rfl S_good (slicing_mem c)
  (fun J hj=>h J (H.has J hj).1 (H.has J hj).2.2.2) (by norm_num) (slice_thick hs)
 rw[Nat.cast_one,one_mul] at hh
 exact(mass_card hp.prime hp.size hz).trans hh
theorem slice_error(hp:Parent P false)(hD:Good D)(hE:Good E)
  (hs:∀z∈u,x z 3=c)(hz:∀z∈u,x z∈zeroLocus Ω P)
  (H:Divisor P (g^2) 2 L)(hq:g^2∈D)(hg:∀z∈u,eval (x z) g=0)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (h:∀J:Ideal R,J.IsPrime→dim J=1→mass x u 1 J≤65611*mixed J [E]):
  2*(u.card:ℚ)≤65611*mixed P [D,S,E]:=by
 have hl:ProperList [E]:=by simpa[ProperList] using hE
 have hh:∀J∈L,mass x u 2 J≤65611*mixed J [S,E]:=by
  intro J hj
  obtain⟨hj',_,_,hd⟩:=H.has J hj
  obtain⟨L',H'⟩:=proper_cut (n:=1) hj' (he J hj hj') hd
  have ht:=mass_cut H' hl rfl S_good (slicing_mem c)
   (fun J' hj=>h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by norm_num) (slice_thick hs)
  simpa only[Nat.cast_one,one_mul] using ht
 have hτ (z:K) (hz:z∈u):g^2∈thick (x z) 2:=by
  rw[thick_eq_pow]
  exact Ideal.pow_mem_pow (thick_one.mpr (by rw[aeval_eq_eval];exact hg z hz)) _
 have hu:=mass_cut H (hl.cons S_good) rfl hD hq hh (by norm_num) hτ
 rw[Nat.cast_ofNat] at hu
 exact(mul_le_mul_of_nonneg_left (mass_card hp.prime hp.size hz) (by norm_num)).trans hu
end
end
/- IrisRulingCore -/
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{Γ t:Finset K}{x:K→Fin 5→Ω}
variable{g:Koala73.Slices.Decoders}{s:K}{d w a b h k l:ℕ}
variable{H f:Raw}{M:Motor}{c:Ω}{e:Fin 2→ℕ}
theorem Speed.weaken(q:Speed M d w ![0,0]):Speed M d w ![1,1]:=by
 have ha:∀i,(![0,0]:Fin 2→ℕ) i≤(![1,1]: Fin 2→ℕ) i:=by
  intro i;fin_cases i<;>decide
 exact⟨q.positive,q.range,q.denominator.mono le_rfl le_rfl ha,
  q.force.mono le_rfl le_rfl ha,q.loss.mono le_rfl le_rfl ha⟩
theorem Speed.square(q:Speed M d w e):includeRaw M.B^2∈tile slots d w e 2:=by
 rw[sq];exact tile_mul q.tile_B q.tile_B
theorem Shifted.main(q:Shifted f P x g s Γ)(hp:Parent P false)
  (r:BaseReading f P d w)(p:Graph P H)
  (b₀:Speed (activeMotor H) k l e)(ha:∀i,0<e i)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hn:∀z∈Γ,eval (x z) (includeRaw (Flow.slope H))≠0):
  (Γ.card:ℚ)≤65611^2*mixed P [S,tile slots k l e 2,tile slots k l e 2]:=by
 apply slice_main hp (box_good ..) hx q.on
 intro J hj hd
 exact b₀.mass (fun i=> .inl (ha i)) hj hd hg hh hs (q.agrees.inj hg hs) (q.active r p) hn
theorem Shifted.error(q:Shifted f P x g s Γ)(hp:Parent P false)
  (r:BaseReading f P d w)(b₀:Speed (activeMotor H) k l e)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (includeRaw (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (hn:∀z∈Γ,eval (x z) (includeRaw (Flow.slope H))=0):
  2*(Γ.card:ℚ)≤65611*mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]:=by
 apply slice_error hp (box_good ..) (box_good ..) hx q.on hL b₀.square hn he
 intro J hj hd
 have ha:∀i,0<(![1,1]: Fin 2→ℕ) i:=by intro i;fin_cases i<;>decide
 have hc:=r.speed.weaken.mass (fun i=> .inl (ha i)) hj hd hg hh hs (q.agrees.inj hg hs)
  (q.reads r) (q.live r)
 rw[pow_one] at hc;exact hc
def Core(P:Ideal R)(d w k l:ℕ)(e:Fin 2→ℕ):=
 65611^2*mixed P [S,tile slots k l e 2,tile slots k l e 2] +
  65611/2*mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]
theorem Shifted.core(q:Shifted f P x g s Γ)(hp:Parent P false)
  (r:BaseReading f P d w)(p:Graph P H)
  (b₀:Speed (activeMotor H) k l e)(ha:∀i,0<e i)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (includeRaw (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J):
  (Γ.card:ℚ)≤Core P d w k l e:=by
 let u z:=eval (x z) (includeRaw (Flow.slope H))=0
 let Λ:=Γ.filter u
 let Λ':=Γ.filter fun z=> ¬u z
 have hl:Λ⊆Γ:=filter_subset _ _
 have hl':Λ'⊆Γ:=filter_subset _ _
 have h₁:=(q.weaken hl').main hp r p b₀ ha hg hh (hl'.trans hs)
  (fun z hz=>hx z (hl' hz)) (fun _ hz=>(mem_filter.mp hz).2)
 have h₂:=(q.weaken hl).error hp r b₀ hg hh (hl.trans hs)
  (fun z hz=>hx z (hl hz)) hL he (fun _ hz=>(mem_filter.mp hz).2)
 have hc:(Λ.card:ℚ)+Λ'.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not u
 unfold Core
 linarith only[hc,h₁,h₂]
end
end Iris71.Geo.Ruling
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n i:ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable{P:Ideal (MvPolynomial (Fin (n+1)) k)}{F:MvPolynomial (Fin (n+1)) k}
/- AtlasLast71 -/
section
def roll(k:Type)[Field k](n:ℕ):
  MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k):=
 (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq(f:A):roll k n f=finSuccEquiv k n (rename (finRotate (n+1)) f):=rfl
theorem shift_rotate(i:Fin n):finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
theorem roll_degree(f:A):(roll k n f).natDegree=degreeOf (Fin.last n) f:=by
 rw[roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
  (finRotate (n+1)).injective]
theorem roll_rename(f:B):roll k n (rename Fin.castSucc f)=Polynomial.C f:=by
 let h:B →ₐ[k] Polynomial B:=(roll k n).toAlgHom.comp (rename Fin.castSucc)
 let h':B →ₐ[k] Polynomial B:=Polynomial.CAlgHom
 have he:h=h':=by
  ext i:1
  change roll k n (rename Fin.castSucc (MvPolynomial.X i))=Polynomial.C (MvPolynomial.X i)
  rw[roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
 exact AlgHom.congr_fun he f
theorem roll_eval(x:Fin n→k)(y:k)(f:A):
  eval (Fin.snoc (α:=fun _=>k) x y) f =
   Polynomial.eval y (Polynomial.map (eval x) (roll k n f)):=by
 rw[roll_eq,←eval_eq_eval_mv_eval',eval_rename,Fin.snoc_eq_cons_rotate]
 rfl
theorem roll_support{d:Fin n →₀ ℕ}
  (h:d∈((roll k n F).coeff i).support):
  ∃m∈F.support, ∀j:Fin n,d j=m j.castSucc:=by
 rw[roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
  (finRotate (n+1)).injective] at h
 obtain⟨m,hm,he⟩:=mem_image.mp h
 refine⟨m,hm,fun j=> ?_⟩
 have hv:=Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
 rw[he,shift_rotate,Finsupp.cons_succ] at hv
 exact hv
end
/- AtlasLastResult71 -/
section
theorem ideal_root[IsAlgClosed k]{I:Ideal (Polynomial k)}(h:(1:Polynomial k)∉I):
  ∃y:k, ∀f∈I,Polynomial.eval y f=0:=by
 let D:=Submodule.IsPrincipal.generator I
 have hs:Ideal.span {D}=I:=Ideal.span_singleton_generator I
 have hd:D.degree≠0:=by
  intro he
  have hn:D≠0:=fun he'=>by simp[he'] at he
  have hd:=Polynomial.eq_C_of_natDegree_eq_zero
   (show D.natDegree=0 by rw[Polynomial.natDegree,he];rfl)
  have hc:D.coeff 0≠0:=fun hz=>hn (by rw[hd,hz,map_zero])
  have hu:IsUnit D:=by exact hd.symm ▸ (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
  exact h (by rw[←hs,Ideal.mem_span_singleton];exact hu.dvd)
 obtain⟨y,hy⟩:=IsAlgClosed.exists_root D hd
 refine⟨y,?_⟩
 intro f hf
 rw[←hs,Ideal.mem_span_singleton] at hf
 obtain⟨g,rfl⟩:=hf
 rw[Polynomial.eval_mul,hy.eq_zero,zero_mul]
theorem eliminate(hf:F∈P)(hg:0<degreeOf (Fin.last n) F){G:A}(h:G∈P):
  (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
   P.comap (rename Fin.castSucc:B →ₐ[k] A):=by
 have hn:(roll k n F).natDegree≠0:=by rw[roll_degree];exact hg.ne'
 obtain⟨p,q,_,_,he⟩:=Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
  le_rfl le_rfl (.inl hn)
 rw[←roll_rename] at he
 have he':=congrArg (roll k n).symm he
 rw[map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
  AlgEquiv.symm_apply_apply] at he'
 rw[Ideal.mem_comap,←he']
 exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
theorem lift_point[IsAlgClosed k]{x:Fin n→k}
  (hx:∀f:B,rename Fin.castSucc f∈P→eval x f=0)
  (hf:F∈P)(hg:0<degreeOf (Fin.last n) F)
  (hc:eval x (roll k n F).leadingCoeff≠0):
  ∃y:k, ∀f∈P,eval (Fin.snoc (α:=fun _=>k) x y) f=0:=by
 let φ:=(Polynomial.mapRingHom (eval x)).comp (roll k n).toRingEquiv.toRingHom
 have hs:Function.Surjective φ:=
  (Polynomial.map_surjective _ (show Function.Surjective (eval x)
   from fun c=>⟨MvPolynomial.C c,eval_C _⟩)).comp (roll k n).surjective
 have hn:(1:Polynomial k)∉P.map φ:=by
  intro h
  obtain⟨G,hG,he⟩:=(Ideal.mem_map_iff_of_surjective φ hs).mp h
  have hr:=hx _ (eliminate hf hg hG)
  change Polynomial.map (eval x) (roll k n G)=1 at he
  rw[←Polynomial.resultant_map_map,he,←Polynomial.C_1,Polynomial.resultant_C_right,
   Polynomial.coeff_map,one_pow,mul_one] at hr
  exact pow_ne_zero _ hc hr
 obtain⟨y,hy⟩:=ideal_root hn
 refine⟨y,fun f h=> ?_⟩
 rw[roll_eval]
 exact hy (φ f) (Ideal.mem_map_of_mem φ h)
end
end Atlas71.Last
namespace Iris71.Geo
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
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable{ξ:Fin 5→Ω}{δ:Fin 4→Ω}{δ₀:Fin 3→Ω}{v₀:Ω}
/- AtlasLastImage71 -/
section
def thinMap:Fin 3→Fin 4:= ![0,1,3]
theorem thinMap_inj:Function.Injective thinMap:=by
 intro i j he;fin_cases i<;>fin_cases j<;>simp[thinMap] at *
theorem PlaneLaw.thin(q:PlaneLaw P F d)(hb:1≤planeB F):
  (P.comap appendT).comap (rename thinMap:JetRing →ₐ[Ω] FourJet)= ⊥ := by
 apply eq_bot_iff.mpr
 intro f hf
 let v:Fin 3→Fin 5:=Fin.castSucc ∘ thinMap
 let G:R:=rename v f
 have h:G∈P:=by
  change rename Fin.castSucc (rename thinMap f)∈P at hf
  rwa[MvPolynomial.rename_rename] at hf
 have he (i:Fin 5) (hi:∀j,v j≠i):degreeOf i G=0:=by
  by_contra hn
  obtain⟨j,_,hj⟩:=mem_vars_rename v f (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  exact hi j hj
 have hw:=he 2 (by intro j;fin_cases j<;>decide)
 have ht:=he 4 (by intro j;fin_cases j<;>decide)
 have hz:G=0:=by
  by_contra hn
  obtain⟨g,hg⟩:=(q.test G hw).mp h
  rw[hg] at hn ht
  rw[MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
  unfold planeB at hb
  omega
 rw[Ideal.mem_bot]
 exact MvPolynomial.rename_injective v (Fin.castSucc_injective 4 |>.comp thinMap_inj)
  (hz.trans (map_zero _).symm)
theorem PlaneLaw.proj_dim(hp:Parent P false)(q:PlaneLaw P F d)(hb:1≤planeB F):
  dim (P.comap appendT)=3:=by
 have hu:=dim_pullback appendT hp.prime
 have hl:=dim_pullback (rename thinMap:JetRing →ₐ[Ω] FourJet) (hp.prime.comap appendT)
 rw[q.thin hb,dim_zero_ideal,Fintype.card_fin] at hl
 exact le_antisymm (hu.trans hp.size.le) hl
theorem nested_cast(f:JetRing):appendT (appendS f)=fromJet f:=by
 rw[MvPolynomial.rename_rename]
 have he:(Fin.castSucc ∘ Fin.castSucc:Fin 3→Fin 5)=xSlot slots:=by
  funext i;fin_cases i<;>rfl
 rw[he]
theorem PlaneLaw.cylinder(hp:Parent P false)(q:PlaneLaw P F d)(hb:1≤planeB F)
  (hξ:∀f∈P,aeval ξ f=0)(hδ:∀i:Fin 3,δ i.castSucc=ξ (xSlot slots i))
  (g:FourJet)(hg:appendT g∈P):eval δ g=0:=by
 obtain⟨u,a,b,hu⟩:=jet_law hp
 obtain⟨v,hv,he⟩:=prime_view hp.prime (Fin.castSucc_injective 4)
  (show dim (P.comap appendT)+1=Fintype.card (Fin 4) by rw[q.proj_dim hp hb,Fintype.card_fin])
 have h₀ (w:FourJet) (hw:appendT w∈P):v∣w:=by
  have ht:w∈P.comap appendT:=hw
  rw[he,Ideal.mem_span_singleton] at ht
  exact ht
 have hv':appendT v∣fromJet u:=by
  rw[←nested_cast]
  exact map_dvd _ (h₀ _ (by rw[nested_cast];exact hu.mem))
 have hh:fromJet u∣appendT g:=
  ((hu.prime.irreducible.dvd_iff.mp hv').resolve_left hv.not_isUnit).dvd.trans
   (map_dvd appendT (h₀ g hg))
 have hi':appendS u∣g:=by
  obtain⟨t,ht⟩:=hh
  rw[←nested_cast] at ht
  have hx:=congrArg (roll Ω 4) ht
  rw[map_mul,roll_rename,roll_rename] at hx
  have hm:=congrArg (Polynomial.eval 0) hx
  rw[Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C] at hm
  exact⟨_,hm⟩
 have hx:=hξ _ hu.mem
 rw[fromJet,MvPolynomial.aeval_rename,←show δ ∘ Fin.castSucc=ξ ∘ xSlot slots from funext hδ] at hx
 obtain⟨t,ht⟩:=hi'
 rw[ht,map_mul,MvPolynomial.eval_rename]
 change eval (δ ∘ Fin.castSucc) u=0 at hx
 rw[hx,zero_mul]
end
/- AtlasLastTop71 -/
section
def topT(F:R):FourJet:=(roll Ω 4 F).leadingCoeff
def topS(F:R):JetRing:=(roll Ω 3 (topT F)).leadingCoeff
theorem topS_mem{m:Fin 3 →₀ ℕ}(h:m∈(topS F).support):
  ∃y∈F.support, ∀i:Fin 3,m i=y (xSlot slots i):=by
 obtain⟨w,hw,he⟩:=roll_support (F:=topT F) (i:=(roll Ω 3 (topT F)).natDegree) h
 obtain⟨y,hy,hq⟩:=roll_support (F:=F) (i:=(roll Ω 4 F).natDegree) hw
 refine⟨y,hy,fun i=>(he i).trans ?_⟩
 have hh:i.castSucc.castSucc=xSlot slots i:=by fin_cases i<;>rfl
 rw[←hh,hq]
theorem topS_clean(q:PlaneLaw P F d):
  fromJet (topS F)≠0∧degreeOf 2 (fromJet (topS F))=0 ∧
  planeX (fromJet (topS F))≤planeX F:=by
 have hx:topT F≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 4).injective).mpr q.prime.ne_zero)
 have hy:topS F≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 3).injective).mpr hx)
 have hi:Function.Injective fromJet:=MvPolynomial.rename_injective _ jet_inj
 refine⟨(map_ne_zero_iff _ hi).mpr hy,?_,?_⟩
 · change degreeOf (xSlot slots 2) (fromJet (topS F))=0
   rw[fromJet,MvPolynomial.degreeOf_rename_of_injective jet_inj]
   apply Nat.eq_zero_of_le_zero
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro m hm
   obtain⟨y,hy',h⟩:=topS_mem hm
   rw[h]
   exact MvPolynomial.degreeOf_le_iff.mp q.free.le _ hy'
 unfold planeX wt fromJet
 rw[MvPolynomial.support_rename_of_injective jet_inj]
 apply Finset.sup_le
 intro m hm
 obtain⟨x,hx',rfl⟩:=mem_image.mp hm
 obtain⟨y,hy',he⟩:=topS_mem hx'
 apply le_trans _ (Finset.le_sup (f:=jetF slots) hy')
 simp only[jetF,Finsupp.mapDomain_apply_of_injective jet_inj,he,le_refl]
def jetAt(ξ:Fin 5→Ω):Fin 3→Ω:=ξ ∘ xSlot slots
def toSeed(ξ:Fin 5→Ω)(a:Ω):Fin 4→Ω:=
 Fin.snoc (α:=fun _=>Ω) (jetAt ξ) a
def topPoly(F:R)(ξ:Fin 5→Ω):=
 Polynomial.map (eval (jetAt ξ)) (roll Ω 3 (topT F))
theorem topPoly_ne(h:aeval ξ (fromJet (topS F))≠0):topPoly F ξ≠0:=by
 intro he
 have hh:=congrArg (fun f:Polynomial Ω=>f.coeff (roll Ω 3 (topT F)).natDegree) he
 simp only[topPoly,Polynomial.coeff_map,Polynomial.coeff_zero] at hh
 rw[fromJet,MvPolynomial.aeval_rename] at h
 exact h hh
theorem PlaneLaw.free_choice(hp:Parent P false)(q:PlaneLaw P F d)(hb:1≤planeB F)
  (hξ:∀f∈P,aeval ξ f=0)(hv:Polynomial.eval v₀ (topPoly F ξ)≠0):
  ∃y:Ω, ![ξ 0,ξ 1,ξ 2,v₀,y]∈MvPolynomial.zeroLocus Ω P:=by
 let δ:=toSeed ξ v₀
 have hh:=q.cylinder hp hb hξ (δ:=δ) (by
  intro i
  exact Fin.snoc_castSucc _ _ _)
 have hc:eval δ (roll Ω 4 F).leadingCoeff≠0:=by
  change eval (toSeed ξ v₀) (topT F)≠0
  rw[toSeed,roll_eval]
  exact hv
 obtain⟨y,hy⟩:=lift_point (n:=4) hh q.mem hb hc
 refine⟨y,?_⟩
 have he: ![ξ 0,ξ 1,ξ 2,v₀,y]=Fin.snoc (α:=fun _=>Ω) δ y:=by
  funext i
  fin_cases i<;>rfl
 rw[he,MvPolynomial.mem_zeroLocus_iff]
 exact hy
end
/- AtlasFixedLift71 -/
section
theorem fixed_lift(hp:Parent P false)(_hd:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(hb:1≤planeB F)(pk:Packet g w₀ Γ h)(ht:Tuning c h)
  (hs:Γ'⊆Γ)(hz:On g w₀ P Γ')(bad:Finset Ω):
  ∃a:Ω,a∉bad∧ ∃Λ:Finset K,Λ⊆Γ'∧Γ'.card≤Λ.card+546500*(planeX F)^2 ∧
   ∀z∈Λ, ∃b:Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
    MvPolynomial.zeroLocus Ω P:=by
 by_cases hd:planeX F<p7000
 · let H:=fromJet (topS F)
   let ok:=fun z=>aeval (point g w₀ z) H≠0
   let Λ:=Γ'.filter ok
   let holes:Finset Ω:=Λ.biUnion fun z=>(topPoly F (point g w₀ z)).roots.toFinset
   obtain⟨a,ha⟩:=Infinite.exists_notMem_finset (bad ∪ holes)
   refine⟨a,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
   · obtain⟨hn,hw,hx⟩:=topS_clean q
     have hc:=static_plane_count pk ht
      (show Γ'.filter (fun z=> ¬ok z)⊆Γ from (filter_subset ..).trans hs)
      hn hw (fixed_jet _) (hx.trans_lt hd) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
     have hl:(Γ'.filter fun z=> ¬ok z).card≤546500*(planeX F)^2:=by
      exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
     exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
   intro z h
   obtain⟨hu,hm⟩:=mem_filter.mp h
   refine q.free_choice hp hb (hz z hu) ?_
   intro he
   have ht':=(Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g w₀ z) hm)).mpr he
   exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
 obtain⟨a,ha⟩:=Infinite.exists_notMem_finset bad
 refine⟨a,ha,∅,empty_subset _,?_,fun z hz=>(notMem_empty z hz).elim⟩
 have hl:p7000≤planeX F:=le_of_not_gt hd
 have hh:=card_le_card hs
 obtain⟨_,_,_,_,_,_,_,_,hΓ,_⟩:=pk
 rw[←hΓ] at hh
 rw[card_empty,zero_add]
 exact hh.trans (le_trans (by decide:250500000000000000≤546500*p7000^2)
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)))
end
end Iris71.Geo
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
/- IrisRulingLift -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:Decoders}{s:K}
variable{d w j h:ℕ}{H f:Raw}{c:Dual.Phase}
def pins(F:R):Fin 2→ℕ:= ![planeA F+1,planeB F]
theorem graph_speed(q:PlaneLaw P F j)(l:Lift F H)(hy:1≤planeY F):
  Speed (activeMotor H) (planeX F) (planeY F) (pins F):=by
 apply active_speed _ hy q.xy
 apply bound_iff.mpr
 intro m hm
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=l.fits q.free _ hm
 change _∧_∧m 3≤planeA F+1∧m 4≤planeB F
 omega
theorem regular_graph(hp:Parent P false)(hd:dim (planeIdeal P)=3)
  (q:PlaneLaw P F j)(hy:1≤planeY F)(hb:1≤planeB F)
  (p:Graph P H)(l:Lift F H)(r:BaseReading f P d w)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)
  (hs:Γ⊆t)(hz:On g s P Γ)
  (he:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw f))≠0):
  (Γ.card:ℚ)≤Core P d w (planeX F) (planeY F) (pins F)+546500*(planeX F:ℚ)^2:=by
 have hn:includeRaw (Flow.slope H)^2∉P:=fun h=>p.live (hp.prime.mem_of_pow_mem 2 h)
 obtain⟨L,hL⟩:=proper_cut (n:=2) hp.prime hn hp.size
 obtain⟨bad,hbad⟩:=choose_slice L
 obtain⟨a,ha,Λ,hl,hc,hx⟩:=fixed_lift hp hd q hb hg ht hs hz bad
 choose! b hb' using hx
 let x (z:K):= ![point g s z 0,point g s z 1,point g s z 2,a,b z]
 have hq:Shifted f P x g s Λ:=by
  refine⟨?_,hb',fun z hm=>hz z (hl hm) _ r.main,fun z hm=>he z (hl hm)⟩
  intro z hm
  ext i
  fin_cases i<;>rfl
 have hu:∀i,0<pins F i:=by
  intro i
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 have hl':=hq.core hp r p (graph_speed q l hy) hu hg ht.high (hl.trans hs)
  (c:=a) (fun _ _=>rfl) hL (hbad a ha)
 refine le_trans ?_ (add_le_add hl' (le_refl _))
 exact_mod_cast hc
end
/- IrisRulingHigher -/
section
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable{H:Raw}{d w n h:ℕ}{M:Motor}
variable{J:Ideal JetRing}{g:Decoders}{s:K}{t Γ:Finset K}{f:JetRing}
def stage(d w:ℕ):=tile threeSlots (2*d) (2*w) (fun _=>0) 2
theorem stage_good(d w:ℕ):Good (stage d w):=box_good ..
def partials(f:JetRing):ℕ→JetRing
 | 0=>f
 | i+1=>pderiv 2 (partials f i)
def visible(f:JetRing)(y:Fin 3→Ω):= ∃i,aeval y (partials f i)≠0
theorem partials_from(f:JetRing)(i:ℕ):
  pderiv 2 (fromJet (partials f i))=fromJet (partials f (i+1)):=
 pderiv_rename jet_inj 2 (partials f i)
theorem partials_raw(hf:includeRaw H=fromJet f)(hq:Bound H d w ![0,0])(i:ℕ):
  ∃U:Raw,includeRaw U=fromJet (partials f i)∧Bound U d w ![0,0]:=by
 induction i with
 | zero=>exact⟨H,hf,hq⟩
 | succ i ih=>
  obtain⟨U,hu,hb⟩:=ih
  refine⟨pderiv 2 U,?_,hb.third.mono_idx (Nat.sub_le ..)⟩
  rw[←partials_from,←hu,includeRaw,pderiv_map]
theorem partials_mem(hf:includeRaw H=fromJet f)(hq:Bound H d w ![0,0])(i:ℕ):
  partials f i∈stage d w:=by
 obtain⟨U,hu,hb⟩:=partials_raw hf hq i
 have ht:=bound_raw.mp hb
 rw[hu,fromJet_mem] at ht
 exact box_incl threeSlots (by omega) (by omega) (fun i=>Fin.elim0 i) ht
theorem partials_eval(g:Decoders)(s z:K)(f:JetRing):
  aeval (point g s z) (fromJet f)=aeval (jets g s z) f:=by
 rw[aeval_eq_eval,aeval_eq_eval,jets_eval]
theorem jet_mass(hw:1≤w)(hd:w≤d)(hF:Bound H d w ![0,0])
  (hp:J.IsPrime)(hn:dim J=1)(hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (includeRaw H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))≠0):
  mass (jets g s) Γ 1 J≤65611*mixed J [stage d w]:=by
 have he:∀z∈Γ,eval (point g s z) (includeRaw (implicitMotor H).B)≠0:=
  fun z hz=>(implicit_sep _).mpr (hb z hz)
 have hc:=implicit_reads hz he
 have hq:=implicit_speed hF hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 obtain⟨A,hA,ha⟩:=pull_jet hq.tile_B
 choose G hG hg' using fun i=>pull_jet (hq.tile_G i)
 have hh':Coverage J threeSlots (2*d) (2*w) (fun _=>0):=
  Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i=>Fin.elim0 i)
 have hu:=hh'.ladder hq.range hA (fun i _=>hG i)
 rw[←pow_one (65611:ℚ)]
 refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
 · intro z hz i hi
   rw[jets_eval,jets_eval,hg',ha];exact hc z hz i hi
 intro z hz
 rw[jets_eval,ha];exact he z hz
end
end Iris71.Geo.Ruling
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRulingVisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
section
variable{H:Raw}{d w h:ℕ}{J:Ideal JetRing}
variable{g:Decoders}{s:K}{t Γ:Finset K}{f:JetRing}
theorem first_partial(hf:f∈J){y:Fin 3→Ω}(hy:y∈zeroLocus Ω J)
  (hv:visible f y):∃i,partials f i∈J∧partials f (i+1)∉J:=by
 by_contra! hn
 have he (i:ℕ):partials f i∈J:=by
  induction i with
  | zero=>exact hf
  | succ i ih=>exact hn i ih
 obtain⟨i,hi⟩:=hv
 exact hi (hy _ (he i))
theorem visible_curve(hw:1≤w)(hd:w≤d)(hf:includeRaw H=fromJet f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=1)(hm:f∈J)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hv:∀z∈Γ,visible f (jets g s z)):
  mass (jets g s) Γ 1 J≤65612*mixed J [stage d w]:=by
 let U:=Γ.filter fun z=>jets g s z∈zeroLocus Ω J
 have hu:U⊆Γ:=filter_subset _ _
 have hu' (z:K) (hz:z∈U):jets g s z∈zeroLocus Ω J:=(mem_filter.mp hz).2
 rw[mass_filter]
 change mass _ U _ _≤_
 have hd':ProperList [stage d w]:=by simpa[ProperList] using stage_good d w
 rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
 · rw[he,mass,sum_empty]
   exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
 obtain⟨i,hi,hi'⟩:=first_partial hm (hu' z hz) (hv z (hu hz))
 let p z:=aeval (jets g s z) (partials f (i+1))=0
 let V:=U.filter p
 let W:=U.filter fun z=> ¬p z
 have h₀:V⊆U:=filter_subset _ _
 have h₁:W⊆U:=filter_subset _ _
 have h₂:mass (jets g s) V 1 J≤ mixed J [stage d w]:=
  mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
   (partials_mem hf hq (i+1)) hi' (fun _ hz=>(mem_filter.mp hz).2)
 obtain⟨F,hF,hb⟩:=partials_raw hf hq i
 have h₃:mass (jets g s) W 1 J≤65611*mixed J [stage d w]:=by
  refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
  · intro z hz
    rw[hF,partials_eval];exact hu' z (h₁ hz) _ hi
  intro z hz
  rw[hF,partials_from,partials_eval];exact(mem_filter.mp hz).2
 rw[mass_subdivide J _ U 1 p]
 change mass (jets g s) V 1 J+mass (jets g s) W 1 J≤_
 linarith only[h₂,h₃]
theorem visible_singular(hw:1≤w)(hd:w≤d)(hf:includeRaw H=fromJet f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)(hm:f∈J)
  (hu:pderiv 2 f∉J)(hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hv:∀z∈Γ,visible f (jets g s z))
  (he:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)=0):
  (Γ.card:ℚ)≤65612/4*mixed J [stage d w,stage d w]:=by
 obtain⟨L,hL⟩:=proper_cut (n:=1) hp hu hn
 have hl:ProperList [stage d w]:=by simpa[ProperList] using stage_good d w
 have hc:∀I∈L,mass (jets g s) Γ 1 I≤65612*mixed I [stage d w]:=by
  intro I hi
  obtain⟨hi',hj,_,hd'⟩:=hL.has I hi
  exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
 obtain⟨H₁,he₁,hb₁⟩:=partials_raw hf hq 1
 have h₁:=bound_raw.mp hb₁
 rw[he₁,fromJet_mem] at h₁
 have ha:=box_good Atlas71.Physical.threeSlots Ω d w (fun _=>0)
 have hi:(boxSpace Atlas71.Physical.threeSlots Ω d w (fun _=>0))^4≤ stage d w:=by
  unfold stage tile
  rw[show 2*(2*d)=4*d by omega,show 2*(2*w)=4*w by omega]
  intro u h
  exact box_pow Atlas71.Physical.threeSlots h
 have hu':=mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
 rw[mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
 have ht:=mass_cut hL hl rfl ha h₁ hc (by norm_num)
  (fun z hz=>thick_one.mpr (he z hz))
 rw[Nat.cast_one,one_mul] at ht
 linarith only[hu',ht,mass_card hp hn hz]
end
/- IrisRulingInvisible -/
section
variable{f:JetRing}{y:Fin 3→Ω}{a b:Ω}
theorem ridge_degree(a b:Ω)(f:JetRing):
  (ridgeEval a b f).natDegree≤f.totalDegree:=by
 apply le_trans _ (degreeOf_le_totalDegree f 2)
 conv=>lhs;rw[as_sum f,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 rw[ridgeEval,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
 change (Polynomial.C _*(Polynomial.C a^m 0*Polynomial.C b^m 1 *
  Polynomial.X^m 2)).natDegree≤_
 rw[←map_pow,←map_pow,←map_mul]
 refine(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
 rw[Polynomial.natDegree_X_pow]
 exact degreeOf_le_iff.mp le_rfl _ hm
theorem ridge_at(y:Fin 3→Ω)(f:JetRing):
  Polynomial.aeval (y 2) (ridgeEval (y 0) (y 1) f)=aeval y f:=by
 have hh:(Polynomial.aeval (y 2)).comp (ridgeEval (y 0) (y 1))=aeval y:=by
  ext i
  rw[AlgHom.comp_apply,ridgeEval,aeval_X,aeval_X]
  fin_cases i<;>simp
 exact DFunLike.congr_fun hh _
theorem invisible_zero(hn:¬ visible f y)(hd:f.totalDegree<p7000):
  ridgeEval (y 0) (y 1) f=0:=by
 suffices ∀i,ridgeEval (y 0) (y 1) (partials f i)=0 from this 0
 intro i
 have hu:∀j,aeval y (partials f j)=0:=not_exists_not.mp hn
 have hd' (j:ℕ):(partials f j).totalDegree≤f.totalDegree:=by
  induction j with
  | zero=>exact le_rfl
  | succ j ih=>
   rw[partials]
   by_cases h:pderiv 2 (partials f j)=0
   · rw[h,totalDegree_zero];exact Nat.zero_le _
   exact(partial_smaller h).le.trans ih
 induction hi:(ridgeEval (y 0) (y 1) (partials f i)).natDegree using Nat.strong_induction_on generalizing i with
 | ind n ih=>
  let p:=ridgeEval (y 0) (y 1) (partials f i)
  have hp:p.natDegree=n:=hi
  by_cases he:n=0
  · have h₀:=(ridge_at y (partials f i)).trans (hu i)
    rw[Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),Polynomial.aeval_C] at h₀
    rw[Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),show(ridgeEval (y 0) (y 1) (partials f i)).coeff 0=0 from h₀,map_zero]
  have hh:=Polynomial.natDegree_derivative_lt (hp.trans_ne he)
  have hz:p.derivative=0:=by
   rw[show p.derivative=ridgeEval (y 0) (y 1) (partials f (i+1)) from
    (ridge_deriv ..).symm]
   exact ih _ (by rw[partials,ridge_deriv];exact hh.trans_eq hp) _ rfl
  have hs:n<p7000:=hp.symm.trans_lt ((ridge_degree ..).trans_lt ((hd' i).trans_lt hd))
  have hc:=Polynomial.coeff_derivative p (n-1)
  rw[hz,Polynomial.coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,show n-1+1=n by omega] at hc
  rw[←hp,Polynomial.coeff_natDegree] at hc
  exact Polynomial.leadingCoeff_eq_zero.mp
   ((mul_eq_zero.mp hc.symm).resolve_right (nat_ne (by omega) (hp.trans_lt hs)))
end
/- IrisRulingVertical -/
section
variable{f:JetRing}{y:Fin 3→Ω}{g:Decoders}{s:K}{t Γ:Finset K}
variable{J:Ideal JetRing}{h:ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
def vertical(y:Fin 3→Ω):=RingHom.ker (ridgeEval (y 0) (y 1))
theorem vertical_prime(y:Fin 3→Ω):(vertical y).IsPrime:=RingHom.ker_isPrime _
theorem vertical_pos(y:Fin 3→Ω):0<dim (vertical y):=by
 let q (c:Ω):Fin 3→Ω:= ![y 0,y 1,c]
 have hi:Function.Injective q:=fun _ _ h=>congrFun h 2
 have hs:Set.range q⊆zeroLocus Ω (vertical y):=by
  rintro _ ⟨c,rfl⟩ f hf
  rw[←ridge_at]
  change Polynomial.aeval c (ridgeEval (y 0) (y 1) f)=0
  rw[show ridgeEval (y 0) (y 1) f=0 from hf,map_zero]
 exact Nat.pos_of_ne_zero (fun he=>(Set.infinite_range_of_injective hi).mono hs
  ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mpr he))
theorem vertical_anchor{z:Fin 3→Ω}(h:vertical y=vertical z):y 0=z 0:=by
 have hh:v 0-C (y 0)∈vertical y:=by
  rw[vertical,RingHom.mem_ker,ridgeEval,map_sub,aeval_X,aeval_C];exact sub_self _
 rw[h,vertical,RingHom.mem_ker,ridgeEval,map_sub,aeval_X,aeval_C] at hh
 exact Polynomial.C_injective (sub_eq_zero.mp hh).symm
theorem vertical_member(hp:J.IsPrime)(hn:dim J=2)(he:J=Ideal.span {f})
  (hu:pderiv 2 f∉J)(hd:f.totalDegree<p7000)(hv:¬visible f y)
  {L:List (Ideal JetRing)}(hl:Divisor J (pderiv 2 f) 1 L):vertical y∈L:=by
 have hz:=invisible_zero hv hd
 have h₀:J≤vertical y:=by
  rw[he];exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
 have h₁:pderiv 2 f∈vertical y:=by
  rw[vertical,RingHom.mem_ker,ridge_deriv,hz,map_zero]
 have h₂:=dim_strict hp (lt_of_le_not_ge h₀ (fun h=>hu (h h₁))) (vertical_prime y).ne_top
 have h₃:=vertical_pos y
 exact hl.full _ (vertical_prime y) h₀ h₁ (by omega)
theorem invisible_count(hp:J.IsPrime)(hn:dim J=2)(he:J=Ideal.span {f})
  (hu:pderiv 2 f∉J)(hd:f.totalDegree<p7000)
  (hg:Geo.Packet g s t h)(hs:Γ⊆t)(hv:∀z∈Γ, ¬visible f (jets g s z)):
  (Γ.card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨L,hl⟩:=proper_cut (n:=1) hp hu hn
 have hi:Γ.card≤L.toFinset.card:=by
  apply Finset.card_le_card_of_injOn (fun z=>vertical (jets g s z))
  · exact fun z hz=>List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
  obtain⟨r,A,B,F,a,q,_⟩:=hg
  intro z hz z' hz' h
  exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
 have hv':ProperList [std]:=by simpa[ProperList] using standard_good (Fin 3) Ω
 have hs':(L.length:ℚ)≤(L.map (fun I=>mixed I [std])).sum:=by
  have hh:=hl.has
  clear hi hl
  induction L with
  | nil=>simp
  | cons I L ih=>
   obtain⟨hI,_,_,hd'⟩:=hh I (List.mem_cons_self ..)
   simp only[List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
   linarith only[jet_line_pos hI hd',ih (fun _ hi=>hh _ (List.mem_cons_of_mem _ hi))]
 have hm:pderiv 2 f∈std^f.totalDegree:=by
  rw[standard_pow,mem_restrictTotalDegree]
  exact(partial_smaller (fun h=>hu (h.symm ▸ J.zero_mem))).le
 have ht:=hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
 have hf:f≠0:=fun h=>hu (by rw[h,map_zero];exact J.zero_mem)
 have h₁:=ordinary_deg J
 rw[deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
  affineDegree_span_singleton hf] at h₁
 rw[mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
 exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end
/- IrisRulingSingular -/
section
variable{H:Raw}{f:JetRing}{g:Decoders}{s:K}{t Γ:Finset K}
variable{J:Ideal JetRing}{d w h:ℕ}
theorem singular_price(hw:1≤w)(hd:w≤d)(hf:includeRaw H=fromJet f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)
  (he:J=Ideal.span {f})(hu:pderiv 2 f∉J)(hc:f.totalDegree<p7000)
  (hg:Geo.Packet g s t h)(hh:h≤5433)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (h₀:∀z∈Γ,aeval (point g s z) (pderiv 2 (includeRaw H))=0):
  (Γ.card:ℚ)≤65612/4*mixed J [stage d w,stage d w]+(f.totalDegree:ℚ)^2:=by
 let p z:=visible f (jets g s z)
 let U:=Γ.filter p
 let W:=Γ.filter fun z=> ¬p z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hF:f∈J:=by rw[he];exact Ideal.mem_span_singleton_self _
 have hu':∀z∈U,aeval (jets g s z) (pderiv 2 f)=0:=by
  intro z hz
  have hm:=h₀ z (hU hz)
  rw[hf,show pderiv 2 (fromJet f)=fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
   partials_eval] at hm
  exact hm
 have h₁:=visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
  (fun z h=>hz z (hU h)) (fun z h=>(mem_filter.mp h).2) hu'
 have h₂:=invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h=>(mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
 exact_mod_cast (card_filter_add_card_filter_not p).symm
end
end
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
section
open Atlas71.Physical (threeSlots)
/- IrisRulingVolume -/
section
open scoped Classical
variable{d w:ℕ}{f:JetRing}
local notation "botJ" => (⊥ : Ideal JetRing)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem stage_box(d w:ℕ):stage d w=boxSpace threeSlots Ω (4*d) (2*(2*w)) zeroS:=by
 rw[stage,tile,show 2*(2*d)=4*d by omega]
theorem stage_ample(hw:1≤w)(hd:w≤d):Ample (stage d w):=by
 rw[stage_box]
 exact ample_coords (box_one threeSlots)
  (box_X threeSlots (fun i=>Fin.elim0 i) (by omega) (by omega))
theorem stage_volume(hw:1≤w)(hd:w≤d):
  mixed botJ [stage d w,stage d w,stage d w]=96*(w:ℚ)^2*(2*d-w)/2:=by
 have hx:dim botJ≤3:=by simp
 have hh:=pure_symbol botJ (stage_good d w) (stage_ample hw hd) hx
 have hv:=(VolumeLaw.box (D:=4*d) (m:=2*w) zeroS (fun i=>Fin.elim0 i)
  (by omega) (by omega)).lead
 simp only[Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
 have he:(fun i=>col botJ ((stage d w)^i)) =
   fun i:ℕ=>(((i*(2*w)+1)^2*(i*(4*d-2*w)+1):ℕ):ℤ):=by
  funext i
  have:=((stage_good d w).pow i).2
  rw[col_bot,stage_box,boxSpace_rank threeSlots Ω (m:=2*w) (by omega)]
  simp
 rw[he] at hh
 change (symbol botJ (List.replicate 3 (stage d w)):ℚ)=_
 rw[←hv.unique hh,Int.cast_natCast]
 norm_num[Nat.cast_sub (show 2*w≤4*d by omega),Nat.factorial]
 ring
theorem stage_cut(hw:1≤w)(hd:w≤d)(hf:f≠0)
  (he:f∈boxSpace threeSlots Ω d w zeroS):
  mixed (Ideal.span {f}) [stage d w,stage d w]≤12*(w:ℚ)^2*(2*d-w):=by
 have hx:dim botJ≤2+1:=by simp
 have hd':2*(2*w)≤4*d:=by omega
 have hs:=box_sharp threeSlots hd' zeroS hf
 rw[←stage_box] at hs
 have hq:=hs.symbol (stage_ample hw hd) (stage_good d w) (envelope_good threeSlots f) hx
 have hu:(envelope threeSlots f)^4≤ stage d w:=by
  rw[stage_box,show 2*(2*w)=4*w by omega]
  intro u h
  exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 4 h)
 have hl:=ProperList.replicate (stage_good d w) 2
 have hm:=mixed_mono hl hx ((envelope_good threeSlots f).pow 4) (stage_good d w) hu
 rw[mixed_pow hl hx (envelope_good threeSlots f) 4] at hm
 have ha:=stage_volume hw hd
 change mixed botJ (List.replicate 3 (stage d w))=_ at ha
 change _≤ mixed botJ (List.replicate 3 (stage d w)) at hm
 rw[ha,mixed,hq] at hm
 change (symbol (Ideal.span {f}) (List.replicate 2 (stage d w)):ℚ)≤_
 norm_num only[Nat.cast_ofNat] at hm
 linarith only[hm]
end
/- IrisRulingBalance -/
section
open Iris71.Link Iris71.Plane
open scoped Classical
variable{d w i j:ℕ}{f:JetRing}{P:Ideal R}{x y I:ℚ}
theorem stage_arithmetic(h:Index x y)(hi:Link.jet θ x y≤I):
  12*y^2*(2*max x y-y)≤16*I^3/V^2:=by
 have hv:=V_pos
 have ha:=h.jet_nn Dual.slope
 have hr:16*Link.jet θ x y^3/V^2≤16*I^3/V^2:=by
  exact div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hi _) (by norm_num)) (sq_nonneg _)
 apply le_trans _ hr
 rcases le_total x y with he|he
 · rw[max_eq_right he]
   have hh:=h.jet_ge Dual.slope
   have hn:=mul_nonneg Dual.slope.ap.le h.pos
   have hm:=pow_le_pow_left₀ hn hh 3
   have hp:=pow_nonneg h.pos 3
   norm_num[V,θ,a] at hm ⊢
   linarith only[hm,hp]
 · rw[max_eq_left he]
   have hn:=h.pos
   have hx:=add_nonneg (div_nonneg (sub_nonneg.mpr h.cap)
    (show 0≤2-θ by norm_num[θ])) (div_nonneg (mul_nonneg (show(0:ℚ)≤8 by norm_num) hn) θ_pos.le)
   have hu:=mul_nonneg (sq_nonneg ((2*x-y)/(2-θ)-y/θ)) hx
   norm_num[V,θ,Link.jet,c,a] at hu ⊢
   linarith only[hu]
def depth(f:JetRing):=wt (idxF threeSlots) f
theorem depth_limit(f:JetRing):depth f≤2*f.totalDegree:=by
 rw[←jet_width f,planeX,jet_weight]
 apply Finset.sup_le
 intro m hm
 have hh:m 0+m 1+m 2≤wt (jetF threeSlots) f:=Finset.le_sup (f:=jetF threeSlots) hm
 change m 1+2*m 2≤_
 omega
theorem depth_live(h:0<degreeOf 2 f):1≤depth f:=by
 rw[degreeOf_eq_sup] at h
 obtain hu|hu:=f.support.eq_empty_or_nonempty
 · simp[hu] at h
 obtain⟨m,hm,he⟩:=f.support.exists_mem_eq_sup hu (fun m=>m 2)
 rw[he] at h
 have hx:m 1+2*m 2≤depth f:=Finset.le_sup (f:=idxF threeSlots) hm
 omega
theorem depth_index(f:JetRing):Index f.totalDegree (depth f):=
 ⟨by positivity,by exact_mod_cast depth_limit f⟩
theorem depth_mem(f:JetRing):f∈boxSpace threeSlots Ω
  (max f.totalDegree (depth f)) (depth f) (fun _=>0):=by
 rw[box_mem,←jet_weight,←show wt (jetF slots) (fromJet f)=_ from jet_width f]
 exact⟨le_max_left ..,le_rfl,fun i=>Fin.elim0 i⟩
theorem depth_fee(f:JetRing):
  staticFee slots (fromJet f)=Link.jet θ f.totalDegree (depth f):=by
 rw[staticFee,area_formula,jet_index_weight,←jet_width f,planeX]
 norm_num[depth,Link.jet,θ,c,a]
 ring
theorem depth_le(q:JetLaw P f i j)(hi:0<degreeI P):
  Link.jet θ f.totalDegree (depth f)≤degreeI P:=by
 have hp:0< i:=by
  by_contra! hb
  rw[q.degreeI_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
  exact lt_irrefl _ hi
 rw[q.degreeI_eq,depth_fee]
 exact le_mul_of_one_le_left ((depth_index f).jet_nn Dual.slope) (by exact_mod_cast hp)
theorem depth_stage(q:JetLaw P f i j)(hi:0<degreeI P)(hw:1≤depth f):
  mixed (jetIdeal P) [stage (max f.totalDegree (depth f)) (depth f),
   stage (max f.totalDegree (depth f)) (depth f)]≤16*degreeI P^3/V^2:=by
 rw[q.equation]
 apply(stage_cut hw (le_max_right ..) (by intro h;apply q.prime.ne_zero;rw[h,fromJet,map_zero]) (depth_mem f)).trans
 rw[Nat.cast_max]
 exact stage_arithmetic (depth_index f) (depth_le q hi)
end
end
/- IrisRulingPair -/
section
open Iris71.Height
open scoped Classical
variable{P:Ideal R}{D E:System}{d w:ℕ}{a:Fin 2→ℕ}{axis:Bool}
local notation "U" => axisU
local notation "M" => frame 2 2
def pair(P:Ideal R)(D E:System):=mixed P [D,E,S]
theorem pair_flip(hd:dim P=3)(hD:Good D)(hE:Good E):
  pair P D E=pair P E D:=three_swap hd hD hE S_good
theorem pair_nn(hd:dim P=3)(hD:Good D)(hE:Good E):
  0≤pair P D E:=mixed_nonneg (((proper1 S_good).cons hE).cons hD) hd.le
theorem pair_zero(hp:Parent P axis)(Q:R):
  pair P (varied Ω Q) (varied Ω Q)=0:=by
 let π:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=aeval ![Q,MvPolynomial.X 3]
 let L i:=varied Ω (MvPolynomial.X i:MvPolynomial (Fin 2) Ω)
 have hL (i):Good (L i):=varied_good _
 have hv (i):carry π (L i)=varied Ω (![Q,MvPolynomial.X 3] i):=by
  unfold carry L varied
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
  rw[show π (MvPolynomial.X i)=_ from aeval_X ![Q,MvPolynomial.X 3] i]
 have ht:dim (P.comap π)≤2:=by
  apply(dim_anti (bot_le: ⊥ ≤ P.comap π)).trans
  rw[dim_zero_ideal,Fintype.card_fin]
 have he:=projection_drop hp.prime π [L 0,L 0,L 1]
  (((show ProperList [L 1] by simpa[ProperList] using hL 1).cons (hL 0)).cons (hL 0))
  hp.size.le (by simp;omega)
 simp only[List.map_cons,List.map_nil,hv] at he
 rw[pair,S_varied]
 exact he
theorem pair_seed(hp:Parent P axis)(hE:Good E):
  pair P S E=0:=by
 have hh:=graph_seed hp.prime hp.size (seed_first hp.seeds) hE
 rw[graphArea,add_eq_right] at hh
 rw[pair_flip hp.size S_good hE,pair]
 exact(mul_eq_zero.mp hh).resolve_left (by norm_num[p7000])
theorem pair_other(hd:dim P=3)(hE:Good E):
  pair P T E=mixed P [E,S,T]:=rotate3 hd.le T_good hE S_good
theorem tile_box(d w:ℕ)(a:Fin 2→ℕ):tile slots d w a 2 =
  frame (2*d) (w*2)*S^(2*a 0)*T^(2*a 1):=by
 rw[tile,frame,S,T,seeds_pow,seeds_pow,←box_seed_add,←box_seed_add,mul_comm 2 w]
 congr 1
 funext i;fin_cases i
 · change 2*a 0=0+2*a 0*1+2*a 1*0
   ring
 · change 2*a 1=0+2*a 0*0+2*a 1*1
   ring
theorem pair_tile(hp:Parent P axis)(hE:Good E)(hw:w≤d)(a:Fin 2→ℕ):
  pair P (tile slots d w a 2) E =
  2*((d:ℚ)-w)*pair P U E+w*pair P M E+2*a 1*pair P T E:=by
 have h:=(proper1 S_good).cons hE
 have hd:w*2≤2*d:=by omega
 have hz:=pair_seed hp hE
 unfold pair at *
 rw[tile_box,mixed_mul h hp.size.le ((frame_good ..).mul (S_good.pow _)) (T_good.pow _),
  mixed_mul h hp.size.le (frame_good ..) (S_good.pow _),mixed_pow h hp.size.le S_good,
  mixed_pow h hp.size.le T_good,jet_mixed_gen h hp.size.le _ _ hd,hz,Nat.cast_sub hd]
 push_cast
 ring
theorem pair_jet(hd:dim P=3)(hE:Good E):
  pair P «Y» E = 59128*pair P U E+14448*pair P M E :=
 jet_mixed ((proper1 S_good).cons hE) hd.le
theorem pair_order(hd:dim P=3)(hE:Good E):2*pair P U E≤pair P M E:=by
 have h:=(proper1 S_good).cons hE
 exact(mul_le_mul_of_nonneg_left (mixed_mono h hd.le axisU_good (frame_good 1 1)
  (axisU_in.trans (frame_order le_rfl (by decide)))) (by norm_num)).trans (jet_index h hd.le)
end
end
section
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
section
open Iris71.Height
open scoped Classical
/- IrisRulingCross -/
section
variable{P:Ideal R}{D E:System}{x y d w:ℕ}{a:Fin 2→ℕ}{axis:Bool}{F:R}
variable{k l:ℚ}
theorem tile_major(hp:Parent P axis)(hE:Good E)(hw:w≤d)
  (hu:(d:ℚ)≤k)(hv:(w:ℚ)≤θ*k)(a:Fin 2→ℕ):
  pair P (tile slots d w a 2) E ≤
  2*k/88024*pair P «Y» E + 2*a 1*pair P T E := by
 rw[pair_tile hp hE hw,pair_jet hp.size hE]
 have h₁:=mul_le_mul_of_nonneg_right hu (pair_nn hp.size axisU_good hE)
 have h₂:=mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (pair_order hp.size hE))
 unfold θ at h₂
 linarith only[h₁,h₂]
theorem tile_cross(hp:Parent P axis)(hw:w≤d)
  (hu:(d:ℚ)≤k)(hv:(w:ℚ)≤θ*k)
  (hy:y≤x)(h₁:(x:ℚ)≤l)(h₂:(y:ℚ)≤θ*l)(a:Fin 2→ℕ):
  mixed P [tile slots d w a 2,S,tile slots x y ![1,1] 2] ≤
   4*k*l*degreeI P+4*(k+a 1*l)*degreeG P:=by
 have hD:Good (tile slots d w a 2):=box_good ..
 have hE:Good (tile slots x y ![1,1] 2):=box_good ..
 rw[three_swap hp.size hD S_good hE,rotate3 hp.size.le S_good hD hE]
 have hk:=(Nat.cast_nonneg _).trans hu
 apply(tile_major hp hE hw hu hv a).trans
 rw[pair_flip hp.size jet_good hE,pair_flip hp.size T_good hE]
 have hA:=tile_major hp jet_good hy h₁ h₂ ![1,1]
 have hB:=tile_major hp T_good hy h₁ h₂ ![1,1]
 rw[pair_other hp.size jet_good] at hA
 rw[pair_flip hp.size jet_good T_good,pair_other hp.size jet_good,
  show pair P T T=0 by rw[T_varied];exact pair_zero hp _] at hB
 apply(add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
  (mul_le_mul_of_nonneg_left hB (by positivity))).trans
 simp only[pair,degreeI,degreeG,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_one]
 exact le_of_eq (by ring)
end
/- IrisRulingShape -/
section
variable{P:Ideal R}{D E:System}{d w:ℕ}{a:Fin 2→ℕ}{axis:Bool}{F:R}
local notation "U" => axisU
local notation "M" => frame 2 2
def changeX(P:Ideal R):=pair P M U
def changeY(P:Ideal R):=pair P M M/2-changeX P
theorem changeX_nn(hd:dim P=3):0≤changeX P:=
 pair_nn hd (frame_good ..) axisU_good
theorem changeY_nn(hd:dim P=3):0≤changeY P:=by
 have h:=pair_order hd (frame_good 2 2)
 rw[pair_flip hd axisU_good (frame_good ..)] at h
 unfold changeY changeX
 linarith only[h]
theorem changeX_bound(hp:Parent P axis)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d):2*(planeB F:ℚ)≤changeX P:=by
 have h:=jet_index ((proper1 S_good).cons axisU_good) hp.size.le
 rw[three_swap hp.size (frame_good 1 1) axisU_good S_good,
  (plane_widths hp.prime hp.size hv).1,q.first] at h
 exact(mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
  (show(1:ℚ)≤d by exact_mod_cast q.pos)) (by norm_num)).trans h
theorem changeI(hp:Parent P axis):
  degreeI P=Link.c θ*changeY P+Plane.a θ*changeX P:=by
 change pair P «Y» «Y» / 88024^2 = _
 rw[pair_jet hp.size jet_good,pair_flip hp.size axisU_good jet_good,
  pair_flip hp.size (frame_good 2 2) jet_good,pair_jet hp.size axisU_good,
  pair_jet hp.size (frame_good 2 2),pair_flip hp.size axisU_good (frame_good 2 2),
  show pair P U U=0 from pair_zero hp _]
 unfold changeY changeX
 norm_num[Link.c,Plane.a,θ]
 ring
theorem pair_diagonal(hp:Parent P axis)(hw:w≤d)(a:Fin 2→ℕ):
  mixed P [S,tile slots d w a 2,tile slots d w a 2]/4 =
  (w:ℚ)^2/2*changeY P+((d:ℚ)*w-(w:ℚ)^2/2)*changeX P +
  2*a 1*(w*depthM P+((d:ℚ)-w)*depthN P):=by
 have hD:Good (tile slots d w a 2):=box_good ..
 rw[rotate3 hp.size.le S_good hD hD]
 change pair P _ _/4=_
 rw[pair_tile hp hD hw,pair_flip hp.size axisU_good hD,
  pair_flip hp.size (frame_good 2 2) hD,pair_flip hp.size T_good hD,
  pair_tile hp axisU_good hw,pair_tile hp (frame_good 2 2) hw,pair_tile hp T_good hw,
  pair_flip hp.size axisU_good (frame_good 2 2),pair_flip hp.size axisU_good T_good,
  pair_flip hp.size (frame_good 2 2) T_good,
  show pair P U U=0 from pair_zero hp _,
  show pair P T T=0 by rw[T_varied];exact pair_zero hp _,
  pair_other hp.size axisU_good,pair_other hp.size (frame_good 2 2)]
 unfold depthM depthN changeY changeX
 ring
end
end
section
open Iris71.Height Iris71.Plane
open scoped Classical
/- IrisRulingDiagonal -/
section
variable{P:Ideal R}{d:ℕ}{axis:Bool}{F:R}{x y b m n g x₁ y₁:ℚ}
theorem diagonal_increase(hy:0≤y)(hx:y≤x)(hm:x≤ m)(hn:y≤n)
  (ho:n≤ m)(hb:2*b≤x₁)(hX:0≤x₁)(hY:0≤y₁):
  y^2/2*y₁+(x*y-y^2/2)*x₁+2*b*(y*m+(x-y)*n)≤n^2/2*y₁+3*(m*n-n^2/2)*x₁:=by
 have hp:=hy.trans hn
 have h₁:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hn 2) hY
 have he:x*y-y^2/2≤ m*n-n^2/2:=by
  linarith only[mul_le_mul_of_nonneg_right hm hy,
   mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho),sq_nonneg (n-y)]
 have hu:y*m+(x-y)*n≤2*m*n-n^2:=by
  linarith only[mul_le_mul_of_nonneg_right hm hp,
   mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho)]
 have h₂:=mul_le_mul hb hu (add_nonneg (mul_nonneg hy (hp.trans ho))
  (mul_nonneg (sub_nonneg.mpr hx) hp)) hX
 linarith only[h₁,h₂,mul_le_mul_of_nonneg_right he hX]
theorem diagonal_payment(hn:0≤n)(ho:n≤ m)(hg:fee θ m n=g)
  (hX:0≤x₁)(hY:0≤y₁):
  n^2/2*y₁+3*(m*n-n^2/2)*x₁ ≤
   3/4*(Link.c θ*y₁+a θ*x₁)*(g/a θ)^2:=by
 have hs:=area_square θ m n
 rw[hg,Plane.area] at hs
 have hl:=Dual.slope.le_fee ho
 rw[hg] at hl
 have hn':n^2/2≤3/4*Link.c θ*(g/a θ)^2:=by
  have hh:=pow_le_pow_left₀ hn hl 2
  norm_num[Link.c,θ,a]
  linarith only[hh,sq_nonneg g]
 have hm:3*(m*n-n^2/2)≤3/4*a θ*(g/a θ)^2:=by
  norm_num[a,θ] at hs ⊢
  linarith only[hs]
 linarith only[mul_le_mul_of_nonneg_right hn' hY,mul_le_mul_of_nonneg_right hm hX]
theorem diagonal(hp:Parent P axis)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d):
  mixed P [S,tile slots (planeX F) (planeY F) (pins F) 2,
   tile slots (planeX F) (planeY F) (pins F) 2]/4 ≤
   3/4*degreeI P*(degreeG P/a θ)^2:=by
 rw[pair_diagonal hp q.xy,changeI hp]
 have hx:=changeX_nn hp.size
 have hy:=changeY_nn hp.size
 have hn:=depth_height q
 have ho:=depth_order hp.size
 apply(diagonal_increase (Nat.cast_nonneg _) (Nat.cast_le.mpr q.xy)
  (depth_width hp.size q) hn ho (changeX_bound hp hv q) hx hy).trans
 exact diagonal_payment ((Nat.cast_nonneg _).trans hn) ho (graph_fee hp.size) hx hy
end
/- IrisRulingLimits -/
section
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:JetRing}{axis:Bool}
def extent(f:JetRing):=max f.totalDegree (depth f)
theorem static_caps(q:JetLaw P f i j)(hi:0<degreeI P):
  ((2*extent f:ℕ):ℚ)≤2*degreeI P/Link.c θ ∧
  ((2*depth f:ℕ):ℚ)≤θ*(2*degreeI P/Link.c θ):=by
 have hs:=jet_size q hi
 have hw:=((depth_index f).jet_ge Dual.slope).trans (depth_le q hi)
 unfold extent
 rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
 have hc:(depth f:ℚ)≤degreeI P/Link.c θ:=by
  norm_num[θ,a,Link.c] at hw ⊢
  linarith only[hw,hi]
 have hn:=max_le hs hc
 refine⟨by rw[mul_div_assoc];exact mul_le_mul_of_nonneg_left hn (by norm_num),?_⟩
 norm_num[θ,a,Link.c] at hw ⊢
 linarith only[hw,hi]
theorem plane_caps(hd:dim P=3)(p:PlaneLaw P F d):
  (planeX F:ℚ)≤degreeG P/θ∧(planeY F:ℚ)≤θ*(degreeG P/θ):=by
 have h:=p.fee_le hd
 have hu:=Dual.slope.le_fee (Nat.cast_le.mpr p.xy:(planeY F:ℚ)≤planeX F)
 rw[mul_div_cancel₀ _ θ_pos.ne']
 refine⟨(le_div_iff₀ θ_pos).mpr ?_,hu.trans h⟩
 unfold Plane.fee at h
 linarith only[h,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
theorem plane_base(hp:Parent P axis)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d):2*a θ*planeB F≤degreeI P:=by
 have hl:=le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeB F))
  (show(1:ℚ)≤d by exact_mod_cast p.pos)
 apply(mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) Dual.slope.ap.le)).trans
 rw[show 2*a θ=2*θ-θ^2 by unfold a;ring]
 exact p.lowerI hp.prime hp.size hv
theorem ruling_cross(hp:Parent P axis)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(q:JetLaw P f i j)(hi:0<degreeI P):
  mixed P [tile slots (planeX F) (planeY F) (pins F) 2,S,
   tile slots (2*extent f) (2*depth f) ![1,1] 2] ≤
   8*degreeG P*degreeI P^2*(1/(θ*Link.c θ)+1/(2*a θ*Link.c θ))+
   4*degreeG P^2/θ:=by
 obtain⟨h₁,h₂⟩:=plane_caps hp.size p
 obtain⟨h₃,h₄⟩:=static_caps q hi
 have h₅:2*depth f≤2*extent f:=Nat.mul_le_mul_left _ (le_max_right ..)
 apply(tile_cross hp p.xy h₁ h₂ h₅ h₃ h₄ (pins F)).trans
 have hb:=plane_base hp hv p
 have hg:0≤degreeG P:=((Nat.cast_nonneg _).trans
  (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
 have hh:=mul_le_mul_of_nonneg_right hb (mul_nonneg hi.le hg)
 rw[show pins F 1=planeB F from rfl]
 norm_num[a,Link.c,θ] at hh ⊢
 linarith only[hh]
end
end
/- IrisRulingBill -/
section
open Iris71.Height Iris71.Plane Iris71.Link
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:JetRing}{axis:Bool}
variable{g u:ℚ}
def graphPrice(g u:ℚ):=
 inflate*(681/1000*(89/10)*Census.p*u*(g/a θ)^2 +
  400520*(u^3/V^2+u^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
theorem comparison(_hg:0≤g)(hu:1/2≤u):
  65611^2*(4*(3/4*u*(g/a θ)^2)) +
  65611/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
  65612/4*(16*u^3/V^2)≤graphPrice g u:=by
 have hi:=(show(0:ℚ)≤1/2 by norm_num).trans hu
 have h₁:=mul_le_mul_of_nonneg_right hu (sq_nonneg g)
 have h₂:=mul_nonneg hi (sq_nonneg (u-g))
 have h₃:=mul_nonneg hi (sq_nonneg g)
 have h₄:=pow_nonneg hi 3
 norm_num[graphPrice,inflate,Census.p,a,c,V,θ]
 linarith only[h₁,h₂,h₃,h₄,sq_nonneg g]
theorem graph_price_limit(hp:Parent P axis)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(q:JetLaw P f i j)(hb:1≤planeB F)(hw:1≤depth f):
  Core P (2*extent f) (2*depth f) (planeX F) (planeY F) (pins F) +
   65612/4*mixed (jetIdeal P) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
   graphPrice (degreeG P) (degreeI P):=by
 have h₀:=plane_base hp hv p
 have hu:1/2≤degreeI P:=by
  have hl:(1:ℚ)≤planeB F:=by exact_mod_cast hb
  norm_num[a,θ] at h₀
  linarith only[hl,h₀]
 have hi:0<degreeI P:=lt_of_lt_of_le (by norm_num) hu
 have hg:0≤degreeG P:=((Nat.cast_nonneg _).trans
  (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
 have hD:=diagonal hp hv p
 have hC:=ruling_cross hp hv p q hi
 have hS:=depth_stage q hi hw
 unfold Core extent
 unfold extent at hC
 exact(add_le_add (add_le_add (mul_le_mul_of_nonneg_left
  ((div_le_iff₀' (show(0:ℚ)<4 by norm_num)).mp hD) (by norm_num))
  (mul_le_mul_of_nonneg_left hC (by norm_num)))
  (mul_le_mul_of_nonneg_left hS (by norm_num))).trans (comparison hg hu)
end
end
/- IrisRulingDescent -/
section
open Koala73.Geometry MvPolynomial Flow Iris71.Dual
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:JetRing}{H A:Raw}
theorem scalar_jet(q:JetLaw P f i j){u:Ω}(hu:u≠0):
  JetLaw P (C u*f) i j:=by
 refine⟨?_,?_,q.first,q.second⟩
 · rw[map_mul,fromJet,rename_C]
   exact(associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime q.prime
 rw[q.equation,Ideal.span_singleton_eq_span_singleton]
 exact associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)
theorem graph_jet_exists(hp:Parent P false)(p:Graph P H):
  ∃f i j A,JetLaw P f i j∧includeRaw A=fromJet f:=by
 obtain⟨f,i,j,q⟩:=jet_law hp
 obtain⟨A,l⟩:=choose_lift q.prime.ne_zero
 have hm:=p.contract q.mem l
 have hs (i:Fin 5) (h:degreeOf i (fromJet f)=0):
   degreeOf i (includeRaw A)=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  exact fun m h'=>degreeOf_le_iff.mp h.le m (l.small h')
 have hh:=(q.test hp ⟨hs _ (fixed_jet f).1,hs _ (fixed_jet f).2⟩).mp hm
 obtain⟨u,hu,he⟩:=l.proportional hh
 exact⟨_,_,_,A,scalar_jet q hu,by rw[map_mul,fromJet,rename_C];exact he⟩
theorem static_bound(he:includeRaw A=fromJet f):Bound A (extent f) (depth f) ![0,0]:=by
 rw[bound_raw,he,fromJet_mem]
 exact depth_mem f
theorem static_live(q:JetLaw P f i j)(hi:0<degreeI P)(hl:degreeI P≤19000):
  f.totalDegree<p7000:=by
 have hh:=jet_size q hi
 apply Nat.cast_lt (α:=ℚ) |>.mp
 exact hh.trans_lt ((div_le_div_of_nonneg_right hl (Link.c_pos Dual.slope).le).trans_lt
  (by norm_num[θ,Link.c,p7000]))
theorem static_reads(q:JetLaw P f i j)(he:includeRaw A=fromJet f)
  (hw:1≤depth f)(hu:pderiv 2 f∉jetIdeal P):
  BaseReading A P (2*extent f) (2*depth f):=by
 have hx:=implicit_speed (static_bound he) hw (show depth f≤extent f from le_max_right ..)
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hx
 refine⟨hx,by rw[he];exact q.mem,?_⟩
 rw[show includeRaw (pderiv 2 A)=pderiv 2 (includeRaw A) by rw[includeRaw,pderiv_map],
  he,show pderiv 2 (fromJet f)=fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f]
 exact hu
end
/- IrisRulingCount -/
section
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:Decoders}{s:K}
variable{d w j h:ℕ}{H:Raw}{c:Phase}
theorem graph_count(hp:Parent P false)(hd:dim (planeIdeal P)=3)
  (q:PlaneLaw P F j)(hy:1≤planeY F)(hb:1≤planeB F)
  (p:Graph P H)(l:Lift F H)(hi:0<degreeI P)(hl:degreeI P≤19000)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤graphPrice (degreeG P) (degreeI P) +
   (Flow.curveLoss (degreeG P)+(degreeI P/Link.c θ)^2):=by
 obtain⟨f,i,k,A,r,he⟩:=graph_jet_exists hp p
 have hx:=last_positive r q hb
 have hw:=depth_live hx
 have hc:=static_live r hi hl
 have hu:=(static_partial r hx hc).1
 have ha:=static_reads r he hw hu
 let test z:=aeval (point g s z) (pderiv 2 (includeRaw A))=0
 let U:=Γ.filter test
 let V:=Γ.filter (fun z=> ¬test z)
 have hU:U⊆Γ:=filter_subset _ _
 have hV:V⊆Γ:=filter_subset _ _
 have hn:∀z∈U,jets g s z∈zeroLocus Ω (jetIdeal P):=by
  intro z h m hm
  rw[←partials_eval]
  exact hz z (hU h) _ hm
 have h₁:=singular_price (J:=jetIdeal P) hw (show depth f≤extent f from le_max_right ..) he (static_bound he)
  (hp.prime.comap fromJet) (show dim (jetIdeal P)=2 from hp.jets)
  r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h=>(mem_filter.mp h).2)
 have h₂:=regular_graph hp hd q hy hb p l ha hg ht (hV.trans hs)
  (fun _ h=>hz _ (hV h)) (fun _ h=>(mem_filter.mp h).2)
 have h₃:=graph_price_limit hp hd q r hb hw
 have h₄:=pow_le_pow_left₀ (Nat.cast_nonneg _) (jet_size r hi) 2
 have h₅:=pow_le_pow_left₀ (Nat.cast_nonneg _) (plane_caps hp.size q).1 2
 have h₆:(Γ.card:ℚ)=U.card+(V.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not test).symm
 rw[Flow.curveLoss]
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (planeX F:ℚ)]
end
end Iris71.Geo.Ruling
/- IrisRulingHigh -/
section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
structure InGraph(P:Ideal R) (F:R) (H:Raw):Prop where
 lift:Lift F H
 graph:Graph P H
 proportional:F∣includeRaw H
theorem PlaneLaw.branch(p:PlaneLaw P F d)(hp:P.IsPrime)(hl:planeY F<p7000):
  ParentProbe P F∨ ∃H,InGraph P F H:=by
 by_cases hy:0<planeY F
 · obtain⟨H,l⟩:=choose_lift p.prime.ne_zero
   have hb:=l.fits p.free
   by_cases hd:F∣includeRaw H
   · obtain⟨hw,hn⟩:=l.regular hy hl p.free hd
     by_cases hz:includeRaw (move H)∈P
     · exact .inr ⟨H,l,graph_of_plane hp p l hy hl hd hz,hd⟩
     exact .inl (fun _=>⟨_,_,_,
      ⟨hb.polar p.xy hy,fun _ hm=>hn ((p.test _ hw).mp hm),H,l,.inr rfl⟩,hz⟩)
   have hw:=(raw_var 2 H).trans hb.free
   exact .inl (fun _=>⟨_,_,_,
    ⟨hb.direct p.xy hy,fun hm=>(hd ((p.test _ hw).mp hm)).elim,H,l,.inl rfl⟩,
    fun hm=>hd ((p.test _ hw).mp hm)⟩)
 exact .inl fun h=>(hy h).elim
theorem Host.graph_high(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hb:1≤planeB F)
  (hy:1≤planeY F)(hf:Classified .full P)(u:InGraph P F H):
  Outcome c A₀ P z:=by
 have h₁:=Ruling.graph_count q.parent hv p hy hb u.graph u.lift (q.active_height hv p hb)
  q.direct_limit.1 q.packet q.tuning q.sample q.labels
 have hi:degreeI P=z.I:=q.linkedI
 rw[q.linkedG,hi] at h₁
 have hh:GraphBill z:=by
  change z.N*Census.scale≤graphPrice z.G z.I
  linarith only[hd,h₁,debit_le q.charged]
 have hu:=q.refresh .full
 have hm:=q.linked_min p (hy.trans p.xy)
 have hp:0<z.G:=lt_of_lt_of_le (by norm_num[val,unit,Certificate.rat]) hm
 refine⟨.full,hf,.linked hu.charged hm (hu.alloc.link_graph hu.frame hu.charged hp rfl hh ?_)⟩
 intro i hi ht
 obtain⟨J,Γ',b,he⟩:=hu.linked_panel hv i hi ht
 rw[he]
 exact b.invariant p ((u.lift.fits p.free).polar p.xy hy) u.graph.law u.graph.live
theorem Host.active_high(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hb:1≤planeB F)
  (hw:2≤planeY F∨(1≤planeY F∧6≤planeX F)∨11≤planeX F):
  Outcome c A₀ P z:=by
 by_cases hy:0<planeY F
 · rcases p.branch q.parent.prime ((p.xy.trans (q.direct_width p)).trans_lt (by decide)) with h|⟨H,u⟩
   · exact q.direct_high hd hv p hb hw h
   exact q.graph_high hd hv p hb hy (p.full hw) u
 exact q.direct_high hd hv p hb hw (fun h=>(hy h).elim)
end Iris71.Geo
end
namespace Iris71.Geo.Pin
/- IrisPinAggregate -/
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{L:List (Ideal R)}{l r:List System}{D:System}{k M:ℚ}
theorem list_split(L:List (Ideal R))(l r:List System)(k:ℚ):
  (L.map (fun J=>k*mixed J l+mixed J r)).sum =
  k*(L.map (fun J=>mixed J l)).sum+(L.map (fun J=>mixed J r)).sum:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
  rw[List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
  ring
theorem slice_list(hp:P.IsPrime)(hd:dim P=i+1)(hF:F∉P)(hL:Divisor P F i L)
  (hD:Good D)(hf:F∈D)(hl:ProperList l)(hl':l.length=i)
  (hr:ProperList r)(hr':r.length=i)(hk:0≤k)(hM:mixed P (D::l)≤M)
  (hz:∀z∈Γ,x z∈zeroLocus Ω P)(he:∀z∈Γ,aeval (x z) F=0)
  (hh:∀J∈L,J.IsPrime→dim J=i→mixed J l≤M →
   ∀Λ:Finset K,Λ⊆Γ→(∀z∈Λ,x z∈zeroLocus Ω J) →
   (Λ.card:ℚ)≤k*mixed J l+mixed J r):
  (Γ.card:ℚ)≤k*mixed P (D::l)+mixed P (D::r):=by
 have h₁:=hL.globals _ _ hl hl' hD hf
 have h₂:=hL.globals _ _ hr hr' hD hf
 let part:=fun J:Ideal R=>Γ.filter fun z=>x z∈zeroLocus Ω J
 have hc (z) (h:z∈Γ):∃J∈L,z∈part J:=by
  let e:=MvPolynomial.aeval (R:=Ω) (x z)
  obtain⟨J,hJ,hu⟩:=div_hit hL hp hd hF (RingHom.ker_isPrime e)
   (fun _ h'=>hz _ h _ h') (he _ h)
  exact⟨J,hJ,mem_filter.mpr ⟨h,fun _ h'=>hu h'⟩⟩
 have hu:=list_count (price:=fun J=>k*mixed J l+mixed J r) hc
  (by norm_num:(0:ℚ)≤1) (by
  intro J hj
  obtain⟨hp',_,_,hd'⟩:=hL.has J hj
  have hm:mixed J l≤M:=(list_bound (f:=fun J=>mixed J l) hj (by
   intro W hw
   exact mixed_nonneg hl ((hL.has W hw).2.2.2.trans hl'.symm).le)).trans (h₁.trans hM)
  rw[one_mul]
  exact hh J hj hp' hd' hm (part J) (filter_subset ..) (fun _ h=>(mem_filter.mp h).2))
 rw[one_mul,list_split] at hu
 exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hk) h₂)
end
section
open Koala73.Geometry MvPolynomial Flow Ruling
section
open scoped Classical
/- IrisPinKernel -/
section
variable{σ:Raw →+* Ω}{Q:Raw}
def frozen(a:Fin 5→BaseField):Raw →ₐ[BaseField] Polynomial BaseField:=
 aeval (fun i=>if i=4 then Polynomial.X else Polynomial.C (a i))
def returnT:Polynomial BaseField →ₐ[BaseField] Raw:=
 Polynomial.aeval (MvPolynomial.X 4)
def plug(a:Fin 5→BaseField):Raw →ₐ[BaseField] Raw:=returnT.comp (frozen a)
def Leibniz(D:Raw→Raw):Prop:=
 (∀f g,D (f+g)=D f+D g)∧(∀f g,D (f*g)=D f*g+f*D g)
theorem root_transfer(a:Fin 5→BaseField)(D E:Raw→Raw)
  (hd:Leibniz D)(he:Leibniz E)
  (hπ:∀f,σ (plug a f)=σ f)
  (hD:∀f,σ (D (plug a f))=σ (D f))
  (hE:∀f,σ (E (plug a f))=σ (E f))
  (h:σ Q=0)(h₁:σ (D Q)=0)(h₂:σ (E Q)≠0):
  ∀f,σ f=0→σ (D f)=0:=by
 let I:=RingHom.ker (σ.comp returnT.toRingHom)
 let G:=Submodule.IsPrincipal.generator I
 have hi:Ideal.span {G}=I:=Ideal.span_singleton_generator I
 have hg:σ (returnT G)=0:=show G∈I by rw[←hi];exact Ideal.mem_span_singleton_self _
 have hm (f:Raw) (hf:σ f=0):∃k,plug a f=returnT G*k:=by
  have hu:frozen a f∈I:=(hπ f).trans hf
  rw[←hi,Ideal.mem_span_singleton] at hu
  obtain⟨z,hz⟩:=hu
  exact⟨returnT z,by rw[plug,AlgHom.comp_apply,hz,map_mul]⟩
 obtain⟨k,hk⟩:=hm Q h
 rw[←hD Q,hk,hd.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₁
 rw[←hE Q,hk,he.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₂
 have hc:=(mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul h₂)
 intro f hf
 obtain⟨v,hv⟩:=hm f hf
 rw[←hD f,hv,hd.2,map_add,map_mul,map_mul,hg,hc,zero_mul,zero_mul,add_zero]
theorem plug_const(a:Fin 5→BaseField)(b:BaseField):plug a (C b)=C b:=
 (plug a).commutes b
theorem plug_var(a:Fin 5→BaseField)(i:Fin 5):
  plug a (MvPolynomial.X i)=if i=4 then MvPolynomial.X i else C (a i):=by
 rw[plug,AlgHom.comp_apply,frozen,aeval_X]
 split_ifs with h
 · rw[returnT,Polynomial.aeval_X,h]
 exact returnT.commutes _
theorem plug_preserves(a:Fin 5→BaseField){D:Raw→Raw}
  (hd:Leibniz D)
  (h₀:∀i,i≠4→σ (C (a i))=σ (MvPolynomial.X i))
  (h₁:∀i,i≠4→σ (D (C (a i)))=σ (D (MvPolynomial.X i))):
  ∀f,σ (plug a f)=σ f∧σ (D (plug a f))=σ (D f):=by
 have ht (i:Fin 5):σ (plug a (MvPolynomial.X i))=σ (MvPolynomial.X i) ∧
   σ (D (plug a (MvPolynomial.X i)))=σ (D (MvPolynomial.X i)):=by
  rw[plug_var]
  split_ifs with h
  · exact⟨rfl,rfl⟩
  exact⟨h₀ i h,h₁ i h⟩
 intro f
 induction f using MvPolynomial.induction_on with
 | C b=>rw[plug_const];exact⟨rfl,rfl⟩
 | add f g hf hg=>simp only[map_add,hd.1,hf.1,hg.1,hf.2,hg.2,and_self]
 | mul_X f i hf=>simp only[map_mul,hd.2,map_add,hf.1,hf.2,(ht i).1,(ht i).2,and_self]
end
/- IrisPinDerivative -/
section
variable{x:Fin 5→Ω}{a:Fin 5→BaseField}{H:Raw}
local notation "ι" => algebraMap BaseField Ω
local notation "v" => MvPolynomial.X
def read(x:Fin 5→Ω):Raw →+* Ω:=(eval x).comp includeRaw
def diff(a:Fin 5→BaseField)(f:Raw):Raw:=
 move f+C (dX (a 2))*pderiv 2 f
theorem read_C(x:Fin 5→Ω)(b:BaseField):read x (C b)=ι b:=by
 rw[read,RingHom.comp_apply,includeRaw,map_C,eval_C]
theorem read_X(x:Fin 5→Ω)(i:Fin 5):read x (v i)=x i:=by
 rw[read,RingHom.comp_apply,includeRaw,map_X,eval_X]
theorem diff_C(a:Fin 5→BaseField)(b:BaseField):diff a (C b)=C (dX b):=by
 simp only[diff,move,drift,Flow.slope,pderivX_C,pderiv_C,mul_zero,add_zero]
theorem diff_rule(a:Fin 5→BaseField):Leibniz (diff a):=by
 constructor
 · intro f g
   simp only[diff,move,drift,Flow.slope,pderivX_add,map_add]
   ring
 intro f g
 simp only[diff,move_mul,Derivation.leibniz,smul_eq_mul]
 ring
theorem last_rule:Leibniz (pderiv 4:Raw→Raw):=by
 refine⟨fun _ _=>map_add ..,?_⟩
 intro f g
 simp only[Derivation.leibniz,smul_eq_mul]
 ring
structure Input(x:Fin 5→Ω) (a:Fin 5→BaseField):Prop where
 lift:∀i,i≠4→ι (a i)=x i
 zero:dX (a 0)=a 1
 one:dX (a 1)=2*a 2
 three:dX (a 3)=0
theorem Input.compatible(u:Input x a)(i:Fin 5)(h:i≠4):
  read x (diff a (C (a i)))=read x (diff a (v i)):=by
 rw[diff_C,read_C]
 have h₁:=u.lift 1 (by decide)
 have h₂:=u.lift 2 (by decide)
 fin_cases i<;>norm_num[diff,move,Flow.slope,drift,pderivX_X,pderiv_X,
  u.zero,u.one,u.three,read_C,read_X,h₁,h₂] at *
 rw[map_ofNat,map_ofNat,mul_comm]
theorem Input.stable(u:Input x a)(hw:degreeOf 2 H=0)
  (hf:read x H=0)(hm:read x (move H)=0)(hl:read x (pderiv 4 H)≠0):
  ∀f,read x f=0→ read x ((activeMotor H).turn f)=0:=by
 have hc (i:Fin 5) (h:i≠4):read x (C (a i))=read x (v i):=by
  rw[read_C,read_X,u.lift i h]
 have h₀:=plug_preserves a (diff_rule a) hc u.compatible
 have h₁:=plug_preserves a last_rule hc (by
  intro i hi
  rw[pderiv_C,pderiv_X_of_ne hi])
 have hh:read x (diff a H)=0:=by
  have ht:pderiv 2 H=0:=pderiv_eq_zero_of_notMem_vars
   (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hw)
  rw[diff,ht,mul_zero,add_zero,hm]
 have hs:=root_transfer a _ _ (diff_rule a) last_rule
  (fun f=>(h₀ f).1) (fun f=>(h₀ f).2) (fun f=>(h₁ f).2) hf hh hl
 have he:=hs _ hm
 rw[diff,active_slope hw,map_add,map_mul] at he
 intro f h
 have hj:=hs f h
 rw[diff,map_add,map_mul] at hj
 simp only[Motor.turn,activeMotor,map_sub,map_mul]
 linear_combination read x (Flow.slope H)*hj-read x (pderiv 2 f)*he
end
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable{x:Fin 5→Ω}{a:Fin 5→BaseField}{H:Raw}{M:Motor}
variable{y:Polynomial L}{i:ℕ}{g:Decoders}{s z:K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
/- IrisPinMotor -/
section
theorem turn_C(M:Motor)(u:BaseField):M.turn (C u)=M.B*C (dX u):=by
 simp only[Motor.turn,move,drift,Flow.slope,pderivX_C,pderiv_C,mul_zero,add_zero,sub_zero]
theorem sample(hx:x 0=j (ι y))(hr:M.Regular)
  (hs:∀f,read x f=0→ read x (M.turn f)=0)(hi:i≤136504):
  read x (M.num i)=read x M.B^i*j (ι (Polynomial.hasseDeriv i y)):=by
 induction i with
 | zero=>rw[Motor.num,read_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  have hv:=ih (by omega)
  have he:=hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
   (by rw[map_sub,map_mul,map_pow,read_C,hv,sub_self])
  rw[M.turn_sub,M.turn_mul,M.turn_pow,show M.turn M.B=_ from hr,
   turn_C,Motor.hasse_step,map_sub,sub_eq_zero] at he
  rw[Motor.num,map_mul,read_C,map_sub,he]
  simp only[map_mul,map_add,map_pow,read_C,hv]
  have hv':j (↑(i+1:ℕ):BaseField)≠0:=fun h=>Motor.succ_ne hi ((j).injective (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hv'
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ (Motor.succ_ne hi),map_one,one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
   ring
end
/- IrisPinSample -/
section
def origin(g:Decoders)(z:K)(u:BaseField):Fin 5→BaseField:=
 ![ι (liftPoly (g z)),ι (liftPoly (g z)).derivative,ι (Polynomial.hasseDeriv 2 (liftPoly (g z))),u,0]
def lifted(g:Decoders)(_s z:K)(u:BaseField)(b:Ω):=
 ![j (origin g z u 0),j (origin g z u 1),j (origin g z u 2),j u,b]
theorem lift_input{u:BaseField}(hu:dX u=0)(g:Decoders)(s z:K)(b:Ω):
  Input (lifted g s z u b) (origin g z u):=by
 refine⟨?_,dX_algebraMap (liftPoly (g z)),?_,hu⟩
 · intro i hi
   fin_cases i<;>first | contradiction | rfl
 change dX (ι (liftPoly (g z)).derivative) =
  2*ι (Polynomial.hasseDeriv 2 (liftPoly (g z)))
 rw[dX_algebraMap,←two_mul_hasse2,map_mul,map_ofNat]
theorem lift_sample{u:BaseField}{b:Ω}{P:Ideal R}
  (p:Graph P H)(hu:dX u=0)
  (hz:lifted g s z u b∈zeroLocus Ω P)
  (ht:read (lifted g s z u b) (pderiv 4 H)≠0)(hi:i≤136504):
  eval (lifted g s z u b) (includeRaw ((activeMotor H).num i)) =
   eval (lifted g s z u b) (includeRaw (activeMotor H).B)^i *
   embed (Polynomial.hasseDeriv i (g z)):=by
 have hh (A:Raw) (h:includeRaw A∈P):read (lifted g s z u b) A=0:=
  by rw[read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
 have hs:=(lift_input hu g s z b).stable p.free (hh _ p.main) (hh _ p.law) ht
 have hr:=sample (x:=lifted g s z u b) (y:=liftPoly (g z)) rfl (active_regular p.free) hs hi
 rw[liftPoly,Polynomial.hasseDeriv_map] at hr
 exact hr
end
end
end
end Iris71.Geo.Pin
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPinLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{g:Decoders}{s:K}{c:Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem constants_aux(p:ℕ)[CharP BaseField p][ExpChar BaseField p](bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad:=by
 let:Infinite BaseField:=Infinite.of_injective (algebraMap (Polynomial L) BaseField)
  (IsFractionRing.injective _ _)
 let f:BaseField→Ω:=fun b=>j (b^p)
 have hi:Function.Injective f:=(j).injective.comp (frobenius_inj BaseField p)
 obtain⟨b,hb⟩:=Infinite.exists_notMem_finset (bad.preimage f hi.injOn)
 exact⟨b^p,by rw[dX_pow,CharP.cast_eq_zero BaseField p,zero_mul,zero_mul],
  fun h=>hb (mem_preimage.mpr h)⟩
theorem constants(bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad:=constants_aux p7000 bad
private theorem lifted_generic(g:Decoders)(s z:K)(u:BaseField)(b:Ω)(n:ℕ):
  let y:Fin 5→Ω:=fun i=>j (coords (liftPoly (g z)) (algebraMap K L (z-s)) n i)
  lifted g s z u b= ![y 0,y 1,y 2,j u,b]:=rfl
theorem lifted_point(g:Decoders)(s z:K)(u:BaseField)(b:Ω):
  lifted g s z u b= ![point g s z 0,point g s z 1,point g s z 2,j u,b]:=
  lifted_generic g s z u b p7000
theorem pin_above(hp:Parent P false)(q:PlaneLaw P F i)
  (hx:planeX F<p7000)(hb:1≤planeB F)(hg:Geo.Packet g s t h)
  (ht:Tuning c h)(hs:Γ⊆t)(hz:On g s P Γ)(bad:Finset Ω):
  ∃u:BaseField,dX u=0∧j u∉bad∧ ∃Λ:Finset K,Λ⊆Γ ∧
   Γ.card≤Λ.card+546500*(planeX F)^2 ∧
   ∀z∈Λ, ∃b:Ω,lifted g s z u b∈zeroLocus Ω P:=by
 let ok:K→ Prop:=fun z=>aeval (point g s z) (fromJet (topS F))≠0
 let Λ:=Γ.filter ok
 let holes:=Λ.biUnion fun z=>(topPoly F (point g s z)).roots.toFinset
 obtain⟨u,hu,ha⟩:=constants (bad ∪ holes)
 refine⟨u,hu,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx'⟩:=topS_clean q
   have hc:=static_plane_count hg ht
    (show Γ.filter (fun z=> ¬ok z)⊆t from (filter_subset ..).trans hs)
    hn hw (fixed_jet _) (hx'.trans_lt hx) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ.filter fun z=> ¬ok z).card≤546500*(planeX F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨h',hm⟩:=mem_filter.mp h
 simp only[lifted_point]
 refine q.free_choice hp hb (hz z h') ?_
 intro he
 have ht':=(Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g s z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end
section
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{g:Decoders}{s:K}{c:Dual.Phase}{D:System}{M:ℚ}
local notation "B₁" => frame 1 1
/- IrisPinCurve -/
section
theorem pair_match(hx:Agrees x g s Γ){z:K}(hz:z∈Γ)(f:PairRing):
  aeval (point g s z) (fromPair f)=aeval (x z) (fromPair f):=by
 have he:x z ∘ pairVar=point g s z ∘ pairVar:=by
  ext i
  fin_cases i
  · exact congrFun (hx z hz) 0
  exact congrFun (hx z hz) 1
 rw[fromPair,aeval_rename,aeval_rename,he]
theorem one_price(hp:P.IsPrime)(hd:dim P=1)(hD:Good D)(ha:Ample D):
  1≤ mixed P [D]:=by
 have hh:0<deg P D:=deg_positive hp.ne_top hD ha
 rw[deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
 have hcast:(0:ℤ)<symbol P [D]:=by exact_mod_cast hh
 unfold mixed
 exact_mod_cast (show(1:ℤ)≤ symbol P [D] by omega)
theorem curve_bound(hp:P.IsPrime)(hd:dim P=1)(hD:Good D)(ha:Ample D)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hx:Agrees x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hm:mixed P [B₁]≤M)(hM:M<p7000):
  (Γ.card:ℚ)≤(546500*M)*mixed P [B₁]+mixed P [D]:=by
 have h₀:=one_price hp hd hD ha
 have h₁:=mixed_nonneg (proper1 (frame_good 1 1)) hd.le
 by_cases hu:Nonconstant P 0
 · obtain⟨f,hf,he,hl⟩:=pair_equation hp hd (Or.inl hu)
   have h₂:planeX (fromPair f)<p7000:=Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
   have hh:=static_plane_count hg ht hs hf (pair_excludes f 2 le_rfl)
    ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ h₂ (fun z h=>by
     rw[pair_match hx h];exact hz z h _ he)
   apply hh.trans
   rw[mul_assoc 546500 M,sq]
   exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
    ((by norm_num:(0:ℚ)≤1).trans h₀)
 obtain⟨a,hv⟩:=not_forall_not.mp hu
 have he (z) (h:z∈Γ):point g s z 0=a:=by
  have hh:=hz z h _ hv
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
  exact(show x z 0=point g s z 0 from congrFun (hx z h) 0).symm.trans hh
 obtain⟨r,B,V,Y₀,b,q,_⟩:=hg
 have hc:Γ.card≤1:=Finset.card_le_one.mpr fun z h y hy=>
  q.inj (hs h) (hs hy) (embed_injective ((he z h).trans (he y hy).symm))
 exact(show(Γ.card:ℚ)≤1 by exact_mod_cast hc).trans
  (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end
section
variable{L:List (Ideal R)}{A:System}{u:Ω}
/- IrisPinCuts -/
section
theorem exceptional(hp:Parent P false)(hF:F∉P)(hL:Divisor P F 2 L)
  (hA:Good A)(hf:F∈A)(hD:Good D)(ha:Ample D)(hM:M<p7000)
  (hm:mixed P [A,S,B₁]≤M)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C u∉J)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hx:Agrees x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hu:∀z∈Γ,x z 3=u)(he:∀z∈Γ,aeval (x z) F=0):
  (Γ.card:ℚ)≤546500*M^2+mixed P [A,S,D]:=by
 have hl:=(proper1 (frame_good 1 1)).cons S_good
 have hr:=(proper1 hD).cons S_good
 have hn:=(mixed_nonneg (hl.cons hA) hp.size.le).trans hm
 have hb:0≤546500*M:=mul_nonneg (by norm_num) hn
 refine le_trans ?_ (add_le_add (show 546500*M*mixed P [A,S,B₁]≤546500*M^2 by
  rw[sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
 apply slice_list hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
 intro J hj hJ hd hm' Λ hs' hz'
 obtain⟨K',hk'⟩:=proper_cut (n:=1) hJ (hk J hj hJ) hd
 have hv (z) (h:z∈Λ):aeval (x z) (MvPolynomial.X 3-C u)=0:=by
  rw[map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
 apply slice_list hJ hd (hk J hj hJ) hk' S_good (slicing_mem u)
  (proper1 (frame_good 1 1)) rfl (proper1 hD) rfl hb hm' hz' hv
 intro W _ hw hd' hh Λ' hΛ' he'
 exact curve_bound hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
  (fun _ h=>hx _ (hs' (hΛ' h))) he' hh hM
end
section
variable{d:ℕ}{H:Raw}
/- IrisPinWeights -/
section
def testBox(F:R):=slab (planeX F) (planeY F) (planeA F) (planeB F)
def screen(F:R):=tile slots (planeX F) (planeY F) (pins F) 2
theorem test_good(F:R):Good (testBox F):=slab_good ..
theorem screen_good(F:R):Good (screen F):=box_good ..
theorem screen_ample(q:PlaneLaw P F d)(hy:1≤planeY F)(hb:1≤planeB F):
  Ample (screen F):=by
 have hx:=hy.trans q.xy
 have hh:∀i,0<2*pins F i:=by
  intro i
  fin_cases i
  · change 0<2*(planeA F+1)
    omega
  change 0<2*planeB F
  omega
 exact ample_coords (box_one slots) (box_X slots hh (by omega) (by omega))
theorem test_le(q:PlaneLaw P F d):testBox F≤ screen F:=by
 have he:=slab_budget q.xy (le_refl _) (planeA F) (planeB F)
 apply he.trans
 rw[screen,tile_box,budget,←mul_assoc]
 apply mul_le_mul' _ _
 · apply mul_le_mul' (frame_order (by omega) (by omega))
   exact pow_le_pow_right' (Submodule.one_le.mpr S_good.1) (show planeA F≤2*pins F 0 by change _≤2*(planeA F+1);omega)
 exact pow_le_pow_right' (Submodule.one_le.mpr T_good.1) (show planeB F≤2*pins F 1 by change _≤2*planeB F;omega)
theorem test_weight(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(hd:d=1):
  mixed P [testBox F,S,B₁]=2*planeX F*(planeB F:ℚ):=by
 have hh:mixed P [S,B₁,S]=0:=pair_seed hp (frame_good ..)
 have hu:mixed P [testBox F,S,B₁]=mixed P [testBox F,B₁,S]:=
  (rotate3 hp.size.le (test_good F) S_good (frame_good ..)).trans
   (three_swap hp.size S_good (frame_good ..) (test_good F) |>.trans
    (rotate3 hp.size.le (test_good F) (frame_good ..) S_good).symm)
 rw[hu,testBox,slab_mixed ((proper1 S_good).cons (frame_good 1 1)) hp.size.le q.xy,
  (plane_widths hp.prime hp.size hv).1,q.first,hh,
  rotate3 hp.size.le T_good (frame_good 1 1) S_good,q.total,hd,Nat.cast_one]
 ring
end
/- IrisPinPartial -/
section
theorem test_partial(q:PlaneLaw P F d)(l:Lift F H)(i:Fin 5):
  includeRaw (pderiv i H)∈testBox F:=by
 refine Fits.occurs ?_
 intro m hm
 have hu:=l.fits q.free _ (support_partial hm)
 simp only[Finsupp.add_apply] at hu
 omega
theorem test_slope(q:PlaneLaw P F d)(l:Lift F H):
  includeRaw (Flow.slope H)∈testBox F:=by
 rw[Flow.slope,two_mul,map_add]
 exact(testBox F).add_mem (test_partial q l 1) (test_partial q l 1)
theorem pure_last(q:PlaneLaw P F d)(v:InGraph P F H)
  (hb:0<planeB F)(hl:planeB F<p7000):includeRaw (pderiv 4 H)∉P:=by
 obtain⟨a,ha,he⟩:=v.lift.proportional v.proportional
 have h₁:degreeOf 4 (includeRaw H)=planeB F:=by
  rw[he,degreeOf_mul_eq (by simpa using ha) q.prime.ne_zero,degreeOf_C,zero_add];rfl
 have h₀:pderiv 4 (includeRaw H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nat_ne hb hl)
 have hw:degreeOf 2 (pderiv 4 (includeRaw H))=0:=
  Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans ((raw_var 2 H).trans v.graph.free).le)
 rw[show includeRaw (pderiv 4 H)=pderiv 4 (includeRaw H) by rw[includeRaw,pderiv_map]]
 intro h
 have ht:=(var_dvd 4 ((q.test _ hw).mp h) h₀).trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at ht
 exact(Nat.sub_lt hb (by decide:0<1)).not_ge ht
theorem graph_one(hp:Parent P false)(q:PlaneLaw P F d)
  (v:InGraph P F H)(hy:0<planeY F):d=1:=
 q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy) v.graph.law v.graph.live
end
section
variable{r:BaseField}{b:K→Ω}{Q:R}
local notation "j" => algebraMap BaseField Ω
/- IrisPinRates -/
section
theorem agrees(g:Decoders)(s:K)(r:BaseField)(b:K→Ω)(Γ:Finset K):
  Agrees (fun z=>lifted g s z r (b z)) g s Γ:=by
 intro z hz
 simp only[lifted_point]
 ext i;fin_cases i<;>rfl
theorem main_rate(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:0<planeY F)(hb:0<planeB F)(hr:dX r=0)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hz:∀z∈Γ,lifted g s z r (b z)∈zeroLocus Ω P)
  (h₀:∀z∈Γ,read (lifted g s z r (b z)) (pderiv 4 H)≠0)
  (h₁:∀z∈Γ,read (lifted g s z r (b z)) (Flow.slope H)≠0):
  (Γ.card:ℚ)≤65611^2*mixed P [S,screen F,screen F]:=by
 have ha (i:Fin 2):0<pins F i:=by
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 apply slice_main hp (screen_good F) (c:=j r) (fun _ _=>rfl) hz
 intro J hJ hd
 exact(graph_speed q v.lift hy).mass (fun i=> .inl (ha i)) hJ hd hg ht.high hs
  ((agrees g s r b Γ).inj hg hs) (fun z h i hi=>lift_sample v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem exception_rate(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)(hy:0<planeY F)(hb:0<planeB F)
  (hM:2*planeX F*(planeB F:ℚ)<p7000)
  (hQ:Q∉P)(hL:Divisor P Q 2 L)(hf:Q∈testBox F)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C (j r)∉J)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)
  (hz:∀z∈Γ,lifted g s z r (b z)∈zeroLocus Ω P)
  (he:∀z∈Γ,aeval (lifted g s z r (b z)) Q=0):
  (Γ.card:ℚ)≤546500*(2*planeX F*(planeB F:ℚ))^2+mixed P [S,screen F,screen F]:=by
 have hD:=screen_good F
 apply(exceptional hp hQ hL (test_good F) hf hD (screen_ample q hy hb) hM
  (test_weight hp hv q (graph_one hp q v hy)).le hk hg ht hs (agrees g s r b Γ) hz
  (fun _ _=>rfl) he).trans
 rw[three_swap hp.size S_good hD hD]
 exact add_le_add le_rfl (mixed_mono ((proper1 hD).cons S_good) hp.size.le (test_good F) hD (test_le q))
end
/- IrisPinPartition -/
section
def pinPrice(F:R)(P:Ideal R):=
 (65611^2+2)*mixed P [S,screen F,screen F]+2*546500*(2*planeX F*(planeB F:ℚ))^2
theorem slice_price(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)(hy:0<planeY F)(hb:0<planeB F)
  (hM:2*planeX F*(planeB F:ℚ)<p7000)
  (hg:Geo.Packet g s t h)(ht:Tuning c h)(hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤pinPrice F P+546500*(planeX F:ℚ)^2:=by
 have hx:=hy.trans_le q.xy
 have h':2*planeX F*planeB F<p7000:=by exact_mod_cast hM
 have hl:=(Nat.le_mul_of_pos_left (planeB F) (show 0<2*planeX F by omega)).trans_lt h'
 have hl':=(Nat.le_mul_of_pos_right _ hb).trans_lt h'
 have hQ:=pure_last q v hb hl
 obtain⟨L₁,hL₁⟩:=proper_cut (n:=2) hp.prime hQ hp.size
 obtain⟨L₂,hL₂⟩:=proper_cut (n:=2) hp.prime v.graph.live hp.size
 obtain⟨bad,hbad⟩:=choose_slice (L₁++L₂)
 obtain⟨u,hu,hu',Λ,hl₀,hc,hζ⟩:=pin_above hp q (by omega) hb hg ht hs hz bad
 choose! b hb' using hζ
 let p z:=read (lifted g s z u (b z)) (pderiv 4 H)=0
 let e z:=read (lifted g s z u (b z)) (Flow.slope H)=0
 let Λ':=Λ.filter fun z=> ¬p z
 let E₁:=Λ.filter p
 let E₂:=Λ'.filter e
 let U:=Λ'.filter fun z=> ¬e z
 have ha:E₁⊆Λ:=filter_subset _ _
 have hk:Λ'⊆Λ:=filter_subset _ _
 have ha':E₂⊆Λ':=filter_subset _ _
 have he:U⊆Λ':=filter_subset _ _
 have hs':=hl₀.trans hs
 have hh₁:=exception_rate hp hv q v hy hb hM hQ hL₁ (test_partial q v.lift 4)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_left L₂ hj))
  hg ht (ha.trans hs') (b:=b) (fun z h=>hb' z (ha h)) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hh₂:=exception_rate hp hv q v hy hb hM v.graph.live hL₂ (test_slope q v.lift)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_right L₁ hj))
  hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h=>hb' z (hk (ha' h))) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hm:=main_rate hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
  (fun z h=>hb' z (hk (he h))) (fun _ h=>(mem_filter.mp (he h)).2) (fun _ h=>(mem_filter.mp h).2)
 have h₁:(Λ.card:ℚ)=E₁.card+(Λ'.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not p).symm
 have h₂:(Λ'.card:ℚ)=E₂.card+(U.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not e).symm
 have h₃:(Γ.card:ℚ)≤Λ.card+546500*(planeX F:ℚ)^2:=by exact_mod_cast hc
 unfold pinPrice
 linarith only[h₁,h₂,h₃,hh₁,hh₂,hm]
end
end
end
end
end
end Iris71.Geo.Pin
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisPinClear -/
section
theorem Host.small_front(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤val 6000000*z.H):Outcome c A₀ P z:=by
 refine⟨.base,.inl rfl,.small (.front rfl ?_) (q.refresh .base).plain⟩
 intro x _
 exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q.charged.height)
theorem Host.small_back(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤val 3030000*z.J):Outcome c A₀ P z:=
 ⟨.base,.inl rfl,.small (.back rfl hu) (q.refresh .base).plain⟩
theorem Host.zero_charge(q:Host c E P axis z g s t Γ h I D sh cv)
  (hu:z.N≤0):Outcome c A₀ P z:=
 q.small_front (hu.trans (mul_nonneg (val_nn _) q.charged.height))
theorem Host.middle_B(q:Host c E P false z g s t Γ h I D sh cv)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:1≤planeY F):
  (planeB F:ℚ)≤15907:=by
 by_cases hb:18≤planeB F
 · have hl:=q.grades.front (p.front hy (.inl ⟨hy.trans p.xy,hb⟩))
   have hu:=plane_base q.parent hv p
   rw[q.linkedI] at hu
   norm_num[Plane.a,θ,Dual.B] at hu
   linarith only[hu,hl,q.charged.degree]
 exact_mod_cast (show planeB F≤15907 by omega)
namespace Pin
theorem G_cap_tight(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5):degreeG P≤297/100:=by
 have h₁:=q.invariant_price hp.prime hp.size hp.seeds
  ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
 have hd:=graph_one hp q v hy.ge
 have hx':(planeX F:ℚ)≤5:=by exact_mod_cast hx
 rw[q.exactG hp.size]
 norm_num[Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
 linarith only[h₁,hx']
theorem G_cap(hp:Parent P false)(q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5):degreeG P≤3:=
 (G_cap_tight hp q v hy hx).trans (by norm_num)
theorem pin_cap(hp:Parent P false)(hv:dim (planeIdeal P)=3)
  (q:PlaneLaw P F d)(v:InGraph P F H)
  (hy:planeY F=1)(hx:planeX F≤5)(hb:(planeB F:ℚ)≤15907):
  pinPrice F P≤4200000000000*degreeI P:=by
 have hG:=G_cap_tight hp q v hy hx
 have h₁:=plane_base hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
 have hn:depthN P=1:=by rw[depth_value q,graph_one hp q v hy.ge,hy];norm_num
 have hm:depthM P≤71/10:=by
  have he:=graph_fee hp.size
  rw[hn] at he
  norm_num[Plane.fee,θ] at he
  linarith only[he,hG]
 have ht:(planeX F:ℚ)≤5:=by exact_mod_cast hx
 have h₂:=pair_diagonal hp q.xy (pins F)
 rw[hy,hn,show pins F 1=planeB F from rfl] at h₂
 have hi:=changeI hp
 have hX:=changeX_nn hp.size
 have hY:=changeY_nn hp.size
 have hbX:=changeX_bound hp hv q
 have hw:=mul_le_mul_of_nonneg_right ht hX
 have hmB:=mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (planeB F))
 have hxB:=mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₃:(2*planeX F*(planeB F:ℚ))^2≤100*(15907*planeB F):=by
  have hu:2*planeX F*(planeB F:ℚ)≤10*planeB F:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact_mod_cast (show 2*planeX F≤10 by omega)
  linarith only[pow_le_pow_left₀ (by positivity) hu 2,
   mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (planeB F))]
 unfold pinPrice screen
 rw[hy]
 norm_num[Plane.a,Link.c,θ] at h₁ h₂ hi
 linarith only[h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end Pin
end
/- IrisPinHost -/
section
theorem Host.low_graph(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(hx:planeX F≤5)(hy:planeY F=1)
  (hb:1≤planeB F)(v:InGraph P F H):Outcome c A₀ P z:=by
 have hu:=q.middle_B hv p hy.ge
 have hx':(planeX F:ℚ)≤5:=by exact_mod_cast hx
 have hl:2*planeX F*(planeB F:ℚ)<p7000:=by
  exact(mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
   (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num[p7000])
 have hh:=Pin.slice_price q.parent hv p v hy.ge hb hl q.packet q.tuning q.sample q.labels
 have hm:=Pin.pin_cap q.parent hv p v hy hx hu
 rw[q.linkedI] at hm
 have h₁:=(plane_caps q.parent.size p).1
 rw[q.linkedG] at h₁
 have h₂:=pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
 have h₃:=(le_add_of_nonneg_right (sq_nonneg _)).trans (debit_le q.charged)
 unfold Flow.curveLoss at h₃
 apply q.small_front
 norm_num[Dual.B] at hm
 norm_num[val,unit,Certificate.rat]
 unfold Census.scale at hd
 linarith only[q.charged.height,q.charged.degree,hd,hm,h₂,h₃,hh,sq_nonneg (planeX F:ℚ)]
theorem Host.active_graph(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)(hv:dim (planeIdeal P)=3)
  (p:PlaneLaw P F d)(hy:1≤planeY F)(hb:1≤planeB F)(v:InGraph P F H):
  Outcome c A₀ P z:=by
 by_cases hx:planeX F≤5∧planeY F=1
 · exact q.low_graph hd hv p hx.1 hx.2 hb v
 exact q.graph_high hd hv p hb hy (p.full (by omega)) v
end
end Iris71.Geo
end
end
/- IrisRadialAPI -/
section
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def layers(g:Decoders)(w:K)(t:Finset K)(h A B i:ℕ):System:=
 sections slots ![A-1,B-1] (marks5 g w t) (loadWeights (47294+h) (3*h)) (i+1)
def SupplyPrice:Prop:=
 ∀{g:Decoders} {w:K} {t:Finset K} {h A B:ℕ},
 Packet g w t h→980≤h→h≤5433→0<A→ A<p7000→0<B→B<p7000 →
 ((57937429/100000000:ℚ)-95705696/(1000000*h) -
  (12956932/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (horizon h),(Module.finrank Ω (layers g w t h A B i):ℚ)
def radius(h d m:ℕ):ℚ:=(9920+h)*d/((129/1000)*p7000*m:ℚ)
def cost(x:ℚ):ℚ:=max (89/10) (4/(1-x)^2+(4001/1000)/(1-x))
def ValuePrice:Prop:=
 ∀{g:Decoders} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Packet g w t h→980≤h→h≤5433→Γ⊆t →
 0< m→ radius h d m<1→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈thick ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (radius h d m)*d*e+(e+(d:ℚ))*m
end Iris71.Geo.Radial
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
/- IrisScalarFold -/
section
variable{F:R}{n:ℕ}
def scalarSlots:Fin 2→Fin 5:= ![3,0]
theorem scalar_inj:Function.Injective scalarSlots:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
theorem scalar_pre(hw:degreeOf 2 F=0)(hy:planeY F=0)(hb:planeB F=0):
  ∃f:MvPolynomial (Fin 2) Ω,rename scalarSlots f=F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ scalar_inj
 intro i hi
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨1,rfl⟩
 · exact(hn hy).elim
 · exact(hn hw).elim
 · exact⟨0,rfl⟩
 · exact(hn hb).elim
theorem scalar_fold(hf:F≠0)(hw:degreeOf 2 F=0)(hy:planeY F=0)
  (ha:planeA F<n):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0∧degreeOf 0 f≤planeA F+n*planeB F ∧
   degreeOf 1 f≤planeX F∧ ∀y:Fin 5→Ω,y 4=y 3^n→aeval y F=0 →
    f∈thick ![y 3,y 0] 1:=by
 obtain⟨f,he⟩:=scalar_pre
  (Nat.eq_zero_of_le_zero ((put_degree (by decide:(2:Fin 5)<3) F n).trans hw.le))
  (Nat.eq_zero_of_le_zero ((put_degree (by decide:(1:Fin 5)<3) F n).trans hy.le))
  (put_free F n)
 refine⟨f,fun hh=>put_ne hf ha (he.symm.trans (by rw[hh,map_zero])),?_,?_,?_⟩
 · rw[←degreeOf_rename_of_injective scalar_inj,he]
   exact put_height _ _
 · rw[←degreeOf_rename_of_injective scalar_inj,he]
   apply le_trans (put_degree (by decide:scalarSlots 1<3) F n)
   apply degreeOf_le_iff.mpr
   intro m hm
   exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (show m 0+m 1+m 2≤planeX F from Finset.le_sup (f:=jetF slots) hm)
 intro y hv hz
 have hm:(MvPolynomial.X 3:R)^n-MvPolynomial.X 4∈RingHom.ker (aeval y):=by
  rw[RingHom.mem_ker,map_sub,map_pow,aeval_X,aeval_X,hv,sub_self]
 have hu:=(put_mem hm F).mpr hz
 rw[RingHom.mem_ker,←he,aeval_rename] at hu
 have hδ:y ∘ scalarSlots= ![y 3,y 0]:=by
  funext i;fin_cases i<;>rfl
 rw[thick_one,←hδ]
 exact hu
end
/- IrisScalarCost -/
section
variable{F:R}{n h d m e:ℕ}{x y:ℚ}{g:Decoders}{s:K}{Γ t:Finset K}
theorem cost_mono(h:x≤y)(hy:y<1):cost x≤cost y:=by
 have h₁:=sub_le_sub_left h (1:ℚ)
 apply max_le_max le_rfl
 exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
  (pow_pos (sub_pos.mpr hy) _) (pow_le_pow_left₀ (sub_nonneg.mpr hy.le) h₁ 2))
  (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy) h₁)
theorem radius_le(hh:h≤5433)(hd:d≤n*m)(hm:0< m):
  radius h d m≤radius 5433 n 1:=by
 have h₁:(9920+h:ℚ)≤9920+5433:=by exact_mod_cast Nat.add_le_add_left hh 9920
 have h₂:(d:ℚ)≤n*m:=by exact_mod_cast hd
 have hp:(0:ℚ)<p7000:=by norm_num[p7000]
 have h₃:(9920+h:ℚ)*d≤(9920+5433)*(n*m:ℚ):=
  mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
 have hm':(0:ℚ)< m:=by exact_mod_cast hm
 unfold radius
 norm_num[p7000]
 field_simp
 linarith only[h₃]
theorem cost_short(hh:h≤5433)(hd:d≤451*m)(hm:0< m):
  radius h d m<1∧cost (radius h d m)≤10:=by
 have hx:=radius_le hh hd hm
 have hy:radius 5433 451 1<1:=by norm_num[radius,p7000]
 exact⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num[cost,radius,p7000])⟩
theorem cost_long(hh:h≤5433)(hd:d≤1500*m)(hm:0< m):
  radius h d m<1∧cost (radius h d m)≤14:=by
 have hx:=radius_le hh hd hm
 have hy:radius 5433 1500 1<1:=by norm_num[radius,p7000]
 exact⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num[cost,radius,p7000])⟩
theorem value_one(r:ValuePrice)(p:Packet g s t h)(hl:980≤h)
  (hh:h≤5433)(ht:Γ⊆t)
  (hr:radius h d 1<1∧cost (radius h d 1)≤x)
  (hf:F≠0)(hw:degreeOf 2 F=0)(hy:planeY F=0)
  (ha:planeA F<p7000)(hd:planeX F≤d)
  (he:planeA F+p7000*planeB F≤e)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤(x*d+1)*e+d:=by
 obtain⟨f,hf',h₁,h₂,h₃⟩:=scalar_fold hf hw hy ha
 have hc:=r p hl hh ht zero_lt_one hr.1 hf' (h₁.trans he) (h₂.trans hd)
  (fun z hΓ=>h₃ (point g s z) (seeds_eq g s z) (hz z hΓ))
 have hu:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 norm_num at hc
 linarith only[hu,hc]
end
end Iris71.Geo.Radial
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisScalarSupport -/
section
theorem debit_linear(hz:Charged c z):
  100000000*(z.G+z.H+z.J)≤debit z:=by
 have h₀:=Census.p_pos
 have hi:=hz.I_nn
 have hj:=hz.R_nn
 have ha:=Dual.slope.ap
 unfold debit
 exact le_add_of_nonneg_left (by positivity)
theorem Host.scalar_support(q:Host c E P axis z g s t Γ h I D sh cv)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  (planeX F:ℚ)≤4*z.G∧(planeA F:ℚ)≤300*z.J∧(planeB F:ℚ)≤23*z.H:=by
 have h₁:=plane_base q.parent hv p
 have h₂:=(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F))
    (show(1:ℚ)≤d by exact_mod_cast p.pos))
  (show 0≤2*θ-θ^2 by norm_num[θ])).trans
   (p.lowerJ q.parent.prime q.parent.size hv)
 have h₃:=(plane_caps q.parent.size p).1
 have hg:0≤degreeG P:=by simpa using (le_div_iff₀ θ_pos).mp ((Nat.cast_nonneg _).trans h₃)
 have hi:0≤degreeI P:=
  (mul_nonneg (mul_nonneg (by norm_num) Dual.slope.ap.le) (Nat.cast_nonneg _)).trans h₁
 have hj:0≤degreeJ P:=
  (mul_nonneg (by norm_num[θ]) (Nat.cast_nonneg _)).trans h₂
 have h₄:degreeG P≤z.G:=(le_mul_of_one_le_left hg he).trans_eq q.degree.symm
 have h₅:degreeG P/2+degreeI P/(4*Dual.B)≤z.H:=
  (le_mul_of_one_le_left (by have:=Dual.B_pos;positivity) he).trans_eq q.height.symm
 have h₆:degreeG P/2+degreeJ P/(4*Dual.A)≤z.J:=
  (le_mul_of_one_le_left (by have:=Dual.A_pos;positivity) he).trans_eq q.reverse.symm
 norm_num[Dual.A,Dual.B,θ,Plane.a] at h₁ h₂ h₃ h₅ h₆
 exact⟨by linarith only[h₃,h₄,hg],by linarith only[h₂,h₆,hg,hj],
  by linarith only[h₁,h₅,hg,hi]⟩
theorem Host.scalar_limit(q:Host c E P axis z g s t Γ h I D sh cv)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):planeA F<p7000:=by
 have h₁:=(q.scalar_support he hv p).2.1
 have h₂:=q.grades.J
 exact_mod_cast ((h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_lt
  (show(300:ℚ)*1500<p7000 by norm_num[p7000]))
end
/- IrisScalarPrice -/
section
theorem Host.scalar_width(q:Host c E P axis z g s t Γ h I D sh cv)
  (p:PlaneLaw P F d){r:ℚ}(he:r≤ multiplier axis E)(hr:0≤r)
  (hx:11≤planeX F):r*(planeX F:ℚ)≤1259:=by
 have h₁:=(plane_caps q.parent.size p).1
 have h₂:=(q.grades.full (p.full (.inr (.inr hx)))).1
 rw[q.degree] at h₂
 have h₃:=(le_div_iff₀ θ_pos).mp h₁
 have h₄:=(mul_le_mul he h₃ (by have:=θ_pos;positivity) (hr.trans he)).trans h₂
 norm_num[θ] at h₄
 linarith only[h₄]
theorem Host.scalar_short(q:Host c E P axis z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:planeY F=0)
  (hx:planeX F≤90)(r:Radial.ValuePrice):Outcome c A₀ P z:=by
 obtain⟨hh,ha,hb⟩:=q.scalar_support he hv p
 have hu:=Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
  (Radial.cost_short q.tuning.high (show planeX F≤451*1 by omega) zero_lt_one)
  p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl le_rfl
  (fun _ hm=>q.labels _ hm _ p.mem)
 have h₁:10*(planeX F:ℚ)+1≤901:=by exact_mod_cast (show 10*planeX F+1≤901 by omega)
 have h₂:=mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F+p7000*planeB F))
 apply q.small_front
 norm_num[Census.scale] at hd
 norm_num[p7000] at hu h₂
 norm_num[val,unit,Certificate.rat]
 linarith only[q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,hb,h₂,
  debit_linear q.charged]
theorem Host.scalar_single(q:Host c E P axis z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (he:1≤ multiplier axis E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:planeY F=0)
  (hb:planeB F=0)(r:Radial.ValuePrice):Outcome c A₀ P z:=by
 obtain⟨hh,ha,_⟩:=q.scalar_support he hv p
 have hx:planeX F≤1500:=by
  by_cases hl:11≤planeX F
  · have hu:=q.scalar_width p he zero_le_one hl
    rw[one_mul] at hu
    exact_mod_cast hu.trans (show(1259:ℚ)≤1500 by norm_num)
  omega
 have hu:=Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
  (Radial.cost_long q.tuning.high (show planeX F≤1500*1 by omega) zero_lt_one)
  p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl
   (show planeA F+p7000*planeB F≤planeA F by rw[hb,mul_zero,add_zero])
  (fun _ hm=>q.labels _ hm _ p.mem)
 have h₁:14*(planeX F:ℚ)+1≤21001:=by
  exact_mod_cast (show 14*planeX F+1≤21001 by omega)
 have h₂:=mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F))
 apply q.zero_charge
 norm_num[Census.scale] at hd
 linarith only[q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,h₂,
  debit_linear q.charged]
theorem Host.scalar_axis(q:Host c E P true z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)(he:14≤E)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:planeY F=0)
  (r:Radial.ValuePrice):Outcome c A₀ P z:=by
 apply q.scalar_short hd (by change 1≤E;linarith only[he]) hv p hy _ r
 by_cases hl:11≤planeX F
 · have hu:=q.scalar_width p (r:=14) he (by norm_num) hl
   exact_mod_cast (show(planeX F:ℚ)≤90 by linarith only[hu])
 omega
end
end Iris71.Geo
namespace Iris71.Geo.Slope
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{F Q:R}{n h d m e:ℕ}{g:Decoders}{s:K}{Γ t:Finset K}
/- IrisSlopeLinear -/
section
def det(F Q:R):=(pderiv 1 F)*Q-F*pderiv 1 Q
theorem det_ne(hf:Prime F)(hy:planeY F=1)(hq:¬ F∣Q):
  det F Q≠0:=by
 have hn:pderiv 1 F≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by change (planeY F:Ω)≠0;rw[hy];simp)
 intro he
 have hh:=(hf.dvd_or_dvd (show F∣pderiv 1 F*Q by
  rw[sub_eq_zero.mp he];exact dvd_mul_right ..)).resolve_right hq
 have h:degreeOf 1 F≤degreeOf 1 F-1:=
  (var_dvd 1 hh hn).trans (degreeOf_pderiv_le_sub_one _ _)
 change degreeOf 1 F=1 at hy
 omega
theorem linear_slope(hy:planeY F≤1):degreeOf 1 (pderiv 1 F)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_eq_zero_of_le hy).le)
theorem det_free(hy:planeY F≤1)(hq:planeY Q≤1):
  planeY (det F Q)=0:=by
 have h₁ (f:R) (h:degreeOf 1 f=0):pderiv 1 f=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 have he:pderiv 1 (det F Q)=0:=by
  rw[det,map_sub,pderiv_mul,pderiv_mul,h₁ _ (linear_slope hy),h₁ _ (linear_slope hq)]
  simp
 have h₂:degreeOf 1 (det F Q)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degreeOf_mul_le ..).trans ?_))
  · rw[linear_slope hy,zero_add];exact hq
  rw[linear_slope hq,add_zero];exact hy
 by_contra hn
 change degreeOf 1 (det F Q)≠0 at hn
 exact pderiv_ne_zero_of_natCast_ne_zero _ _ (by
  rw[show degreeOf 1 (det F Q)=1 by omega];simp) he
theorem det_degree(i:Fin 5):
  degreeOf i (det F Q)≤degreeOf i F+degreeOf i Q:=
 (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
  (Nat.add_le_add_right (deriv_degree ..) _)) ((degreeOf_mul_le ..).trans
  (Nat.add_le_add_left (deriv_degree ..) _)))
theorem slope_width:
  planeX (pderiv 1 F)≤planeX F-1:=by
 apply Finset.sup_le
 intro a ha
 rw[mem_support_iff,coeff_pderiv] at ha
 have hh:=Finset.le_sup (f:=jetF slots) (mem_support_iff.mpr (left_ne_zero_of_mul ha))
 rw[jetF_add] at hh
 have hi:jetF slots (Finsupp.single 1 1)=1:=by
  change Finsupp.single 1 1 (0:Fin 5)+Finsupp.single 1 1 (1:Fin 5) +
   Finsupp.single 1 1 (2:Fin 5)=1
  simp
 rw[hi] at hh
 exact Nat.le_sub_one_of_lt hh
theorem det_width{x:ℕ}
  (hf:planeX F≤x)(hg:planeX Q≤x):
  planeX (det F Q)≤2*x-1:=by
 have h₁ {A:R} (hb:planeX A≤x):planeX (pderiv 1 A)≤x-1:=
  slope_width.trans (Nat.sub_le_sub_right hb _)
 apply Finset.sup_le
 intro m hm
 rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h|h
 · exact(Finset.le_sup (f:=jetF slots) h).trans
    ((wt_product (jetF_add slots) (h₁ hf) hg).trans (by omega))
 exact(Finset.le_sup (f:=jetF slots) h).trans
  ((wt_product (jetF_add slots) hf (h₁ hg)).trans (by omega))
end
/- IrisSlopePrice -/
section
variable{P:Ideal R}{c:Dual.Phase}{H:Raw}{x a b:ℕ}
theorem pair(r:Radial.ValuePrice)(p:Packet g s t h)(hh:Tuning c h)(ht:Γ⊆t)
  (q:PlaneLaw P F d)(hy:planeY F=1)(hw:degreeOf 2 Q=0)
  (hv:planeY Q≤1)(hq:¬ F∣Q)
  (hx:planeX F≤x)(hu:planeX Q≤x)(hk:x≤226)
  (ha:planeA F+planeA Q≤a)(hb:planeB F+planeB Q≤b)(hl:a<p7000)
  (hf:On g s P Γ)(hz:∀z∈Γ,aeval (point g s z) Q=0):
  (Γ.card:ℚ)≤(10*((2*x-1:ℕ):ℚ)+1)*(a+(p7000:ℚ)*b)+((2*x-1:ℕ):ℚ):=by
 have hA:planeA (det F Q)≤a:=(det_degree 3).trans ha
 have hB:planeB (det F Q)≤b:=(det_degree 4).trans hb
 have hW:degreeOf 2 (det F Q)=0:=
  Nat.eq_zero_of_le_zero ((det_degree 2).trans (by rw[q.free,hw]))
 have hY:=det_free hy.le hv
 have hX:=det_width hx hu
 have hn:=det_ne q.prime hy hq
 have he:=Nat.add_le_add hA (Nat.mul_le_mul_left p7000 hB)
 have hh':=Radial.value_one r p hh.low hh.high ht
  (Radial.cost_short hh.high (show 2*x-1≤451*1 by omega) zero_lt_one)
  hn hW hY (hA.trans_lt hl) hX he (fun z hΓ=>by
   rw[det,map_sub,map_mul,map_mul,hz z hΓ,hf z hΓ _ q.mem,mul_zero,zero_mul,sub_self])
 push_cast at hh'
 exact hh'
theorem lost(r:Radial.ValuePrice)(p:Packet g s t h)(hh:Tuning c h)(ht:Γ⊆t)
  (q:PlaneLaw P F d)(hy:planeY F=1)(hx:planeX F≤6)
  (ha:planeA F≤450000)(hb:planeB F≤30)
  (hf:On g s P Γ)(l:Lift F H)(h₀:¬ F∣includeRaw H):
  Γ.card≤15000000000000:=by
 have hi (i:Fin 5):degreeOf i (includeRaw H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:planeX (includeRaw H)≤planeX F:=Finset.sup_mono l.small
 have hp:=pair r p hh ht q hy (Nat.eq_zero_of_le_zero ((hi 2).trans q.free.le))
  ((hi 1).trans hy.le) h₀ hx (hu.trans hx) (by decide)
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans (show 450000+450000≤900000 by decide))
  ((Nat.add_le_add hb ((hi 4).trans hb)).trans (show 30+30≤60 by decide)) (by decide)
  hf (fun z hz=>by rw[raw_eval,l.zeros _ _ _ (hf z hz _ q.mem),map_zero])
 exact_mod_cast hp.trans (show(10*((2*6-1:ℕ):ℚ)+1)*(900000+(p7000:ℚ)*60)+
  ((2*6-1:ℕ):ℚ)≤15000000000000 by norm_num[p7000])
end
end Iris71.Geo.Slope
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGaussSlot -/
noncomputable section
namespace Iris71.Gauss
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Polynomial Finset
open scoped Polynomial Classical
section
variable{K:Type} [Field K]{V:ValuationSubring K}
variable{a b u w:K}{f g:K[X]}{i j k m n:ℕ}
section
def Within(V:ValuationSubring K)(f:K[X]):= ∀n,f.coeff n∈V
structure Normal(V:ValuationSubring K) (u a:K):Prop where
 nonzero:a≠0
 scale:a∈V
 slot:a*u∈V
 primitive:a=1∨a*u=1
theorem normal_exists(V:ValuationSubring K)(u:K):∃a,Normal V u a:=by
 by_cases h:u∈V
 · exact⟨1,one_ne_zero,V.one_mem,by simpa using h,.inl rfl⟩
 have e:u≠0:=fun he=>h (he.symm ▸ V.zero_mem)
 have h':=(V.mem_or_inv_mem u).resolve_left h
 exact⟨u⁻¹,inv_ne_zero e,h',by rw[inv_mul_cancel₀ e];exact V.one_mem,
  .inr (inv_mul_cancel₀ e)⟩
theorem Normal.divide(h:Normal V u a)(hb:b∈V)(hb':b*u∈V):b/a∈V:=by
 rcases h.primitive with h'|h'
 · rwa[h',div_one]
 rw[div_eq_iff h.nonzero |>.mpr (show b=b*u*a by rw[mul_assoc,mul_comm u,h',mul_one])]
 exact hb'
def linear(u a:K):=C a*Polynomial.X-C (a*u)
theorem linear_eq(u a:K):linear u a=C a*(Polynomial.X-C u):=by
 rw[linear,mul_sub,←C_mul]
theorem linear_coeff(u a:K)(f:K[X])(n:ℕ):
  (linear u a*f).coeff (n+1)=a*f.coeff n-a*u*f.coeff (n+1):=by
 rw[linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul]
theorem linear_zero(u a:K)(f:K[X]):
  (linear u a*f).coeff 0= -(a*u*f.coeff 0):=by
 rw[linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,zero_sub]
theorem Normal.cancel(h:Normal V u a)(hf:Within V (linear u a*f)):
  Within V f:=by
 intro n
 rcases h.primitive with h'|h'
 · have hn:n≤n+f.natDegree+1:=by omega
   refine Nat.decreasingInduction (motive:=fun k _=>f.coeff k∈V) ?_ ?_ hn
   · intro k _ ih
     have he:=hf (k+1)
     rw[linear_coeff,h',one_mul] at he
     have hi:1*u∈V:=h' ▸ h.slot
     simpa only[sub_add_cancel] using add_mem he (mul_mem hi ih)
   · rw[coeff_eq_zero_of_natDegree_lt (by omega)];exact V.zero_mem
 induction n with
 | zero=>
  have he:=hf 0
  rw[linear_zero,h',one_mul] at he
  simpa using neg_mem he
 | succ k ih=>
  have he:=hf (k+1)
  rw[linear_coeff,h',one_mul] at he
  simpa only[sub_sub_cancel] using sub_mem (mul_mem h.scale ih) he
theorem Normal.cancel_pow(h:Normal V u a)(hf:Within V (linear u a^j*f)):
  Within V f:=by
 induction j with
 | zero=>simpa using hf
 | succ j ih=>
  rw[pow_succ',mul_assoc] at hf
  exact ih (h.cancel hf)
end
/- IrisGaussTrim -/
section
theorem Normal.evaluate(h:Normal V u a)(hf:Within V f)(hn:f.natDegree≤n):
  a^n*f.eval u∈V:=by
 rw[eval_eq_sum_range,mul_sum]
 apply sum_mem
 intro i hi
 have hi':i≤n:=(Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn
 rw[show a^n*(f.coeff i*u^i)=a^(n-i)*f.coeff i*(a*u)^i from by
  rw[mul_pow]
  conv=>lhs;rw[←Nat.sub_add_cancel hi',pow_add]
  ring]
 exact mul_mem (mul_mem (pow_mem h.scale _) (hf _)) (pow_mem h.slot _)
theorem Normal.trim(h:Normal V u a)
  (hf:Within V ((Polynomial.X-C u)^j*g))(hn:g.natDegree≤j+n)
  (hb:b∈V)(hb':b*u∈V):b^n*g.eval u∈V:=by
 have ha:=h.nonzero
 let q:=C (a⁻¹^j)*g
 have hq:Within V q:=by
  apply h.cancel_pow (j:=j)
  rw[linear_eq,mul_pow,←C_pow,show q=_ from rfl]
  rw[show C (a^j)*(Polynomial.X-C u)^j*(C (a⁻¹^j)*g) =
    C (a^j*a⁻¹^j)*((Polynomial.X-C u)^j*g) by rw[map_mul];ring,
   ←mul_pow,mul_inv_cancel₀ ha,one_pow,map_one,one_mul]
  exact hf
 have h₀:q.natDegree≤j+n:=by
  unfold q
  simpa only[natDegree_C,zero_add] using (natDegree_mul_le (p:=C (a⁻¹^j)) (q:=g)).trans
   (add_le_add (le_refl _) hn)
 have hh:=mul_mem (pow_mem (h.divide hb hb') n) (h.evaluate hq h₀)
 rw[show q.eval u=_ from eval_mul,eval_C] at hh
 convert hh using 1
 rw[pow_add,div_pow,inv_pow]
 field_simp
theorem trim(hf:Within V ((Polynomial.X-C u)^j*g))
  (hn:g.natDegree≤j+n)(hb:b∈V)(hb':b*u∈V):
  b^n*g.eval u∈V:=by
 obtain⟨a,h⟩:=normal_exists V u
 exact h.trim hf hn hb hb'
end
/- IrisGaussDilate -/
section
def shrink(a:K):K[X] →ₐ[K] K[X]:=aeval (C a⁻¹*Polynomial.X)
theorem shrink_X(a:K):shrink a Polynomial.X=C a⁻¹*Polynomial.X:=by
 rw[shrink,aeval_X]
theorem shrink_C(a b:K):shrink a (C b)=C b:=
 (shrink a).commutes _
theorem shrink_coeff(a:K)(f:K[X])(i:ℕ):
  (shrink a f).coeff i=f.coeff i*a⁻¹^i:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,coeff_add,hf,hg,coeff_add,add_mul]
 | monomial n b=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,shrink_X,shrink_C,mul_pow,←C_pow,
   ←mul_assoc,←C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
   coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply]
  split
  · rename_i h;rw[h]
  simp
theorem shrink_natDegree(a:K)(f:K[X]):(shrink a f).natDegree≤f.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[shrink_coeff,coeff_eq_zero_of_natDegree_lt hn,zero_mul]
theorem shrink_eval(ha:a≠0)(f:K[X])(u:K):
  (shrink a f).eval (a*u)=f.eval u:=by
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le (shrink_natDegree a f)),eval_eq_sum_range]
 apply sum_congr rfl
 intro i hi
 rw[shrink_coeff,mul_assoc,←mul_pow,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem shrink_linear(ha:a≠0)(u:K):
  shrink a (Polynomial.X-C u)=C a⁻¹*(Polynomial.X-C (a*u)):=by
 rw[map_sub,shrink_X,shrink_C,mul_sub,←C_mul,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem shrink_trim(ha:a≠0)(hf:Within V (C w*shrink a ((Polynomial.X-C u)^j*g)))
  (hn:g.natDegree≤j+n)(hb:b∈V)(hb':b*(a*u)∈V):
  b^n*(w*a⁻¹^j*g.eval u)∈V:=by
 let r:=C (w*a⁻¹^j)*shrink a g
 have hr:r.natDegree≤j+n:=
  (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
 have he:Within V ((Polynomial.X-C (a*u))^j*r):=by
  rw[map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
  unfold r
  rw[map_mul C w (a⁻¹^j),show(Polynomial.X-C (a*u))^j*
   (C w*C (a⁻¹^j)*shrink a g)=C w *
   (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
  exact hf
 have hx:=trim he hr hb hb'
 unfold r at hx
 rwa[eval_mul,eval_C,shrink_eval ha] at hx
end
/- IrisGaussLocal -/
section
def Multiple(V:ValuationSubring K)(t x:K):= ∃c∈V,x=t*c
def Near(V:ValuationSubring K)(t x y:K):=Multiple V t (x-y)
def Live(V:ValuationSubring K)(x:K):=x∉V.nonunits
variable{t x y z:K}
theorem Multiple.zero(V:ValuationSubring K)(t:K):
  Multiple V t 0:=⟨0,V.zero_mem,(mul_zero t).symm⟩
theorem Multiple.base(V:ValuationSubring K)(t:K):
  Multiple V t t:=⟨1,V.one_mem,(mul_one t).symm⟩
theorem Multiple.sum(h:Multiple V t x)(h':Multiple V t y):
  Multiple V t (x+y):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a+b,add_mem ha hb,(mul_add _ _ _).symm⟩
theorem Multiple.minus(h:Multiple V t x)(h':Multiple V t y):
  Multiple V t (x-y):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a-b,sub_mem ha hb,(mul_sub _ _ _).symm⟩
theorem Multiple.right(h:Multiple V t x)(hy:y∈V):
  Multiple V t (x*y):=by
 obtain⟨a,ha,rfl⟩:=h
 exact⟨a*y,mul_mem ha hy,mul_assoc _ _ _⟩
theorem Multiple.left(h:Multiple V t x)(hy:y∈V):
  Multiple V t (y*x):=by rw[mul_comm];exact h.right hy
theorem Multiple.times(h:Multiple V t x)(h':Multiple V y z):
  Multiple V (t*y) (x*z):=by
 obtain⟨a,ha,rfl⟩:=h
 obtain⟨b,hb,rfl⟩:=h'
 exact⟨a*b,mul_mem ha hb,by ring⟩
theorem Multiple.bound(h:Multiple V t x)(ht:t∈V):x∈V:=by
 obtain⟨c,hc,rfl⟩:=h
 exact mul_mem ht hc
theorem Multiple.vanish(h:Multiple V t x)(ht:t∈V.nonunits):x∈V.nonunits:=by
 obtain⟨c,hc,rfl⟩:=h
 rw[V.mem_nonunits_iff,map_mul]
 exact(mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr hc)).trans_lt ht
theorem Live.inv(h:Live V x):x⁻¹∈V:=by
 by_contra hh
 exact h (V.mem_nonunits_iff_or.mpr (.inr hh))
theorem Live.ne(h:Live V x):x≠0:=fun hx=>h (hx.symm ▸ V.nonunits.zero_mem)
theorem Live.mul(h:Live V x)(h':Live V y):Live V (x*y):=by
 intro hh
 rcases V.mem_nonunits_iff_or.mp hh with h₀|h₀
 · exact mul_ne_zero h.ne h'.ne h₀
 rw[mul_inv] at h₀
 exact h₀ (mul_mem h.inv h'.inv)
theorem Live.one(V:ValuationSubring K):Live V 1:=by
 rw[Live,V.mem_nonunits_iff,map_one]
 exact lt_irrefl _
theorem Live.pow(h:Live V x)(n:ℕ):Live V (x^n):=by
 induction n with
 | zero=>rw[pow_zero];exact .one _
 | succ n ih=>rw[pow_succ];exact ih.mul h
theorem Live.of_mul(h:Live V (x*y))(hy:y∈V):Live V x:=
 fun hx=>h (((Multiple.base _ x).right hy).vanish hx)
theorem Live.cancel(h:Live V x)(hy:Multiple V t (x*y)):Multiple V t y:=by
 simpa only[←mul_assoc,inv_mul_cancel₀ h.ne,one_mul] using hy.left h.inv
theorem Live.sub(h:Live V x)(hy:y∈V.nonunits):Live V (x-y):=by
 intro h'
 apply h
 simpa using add_mem h' hy
theorem Near.live(h:Near V t x y)(ht:t∈V.nonunits)(hy:Live V y):Live V x:=by
 intro hx
 apply hy
 have hh:=Multiple.vanish h ht
 simpa only[sub_sub_cancel] using sub_mem hx hh
end
section
variable{t x y z:K}
/- IrisGaussSimple -/
section
theorem Within.value(hf:Within V f)(hx:x∈V):f.eval x∈V:=by
 rw[eval_eq_sum_range]
 exact sum_mem fun n _=>mul_mem (hf _) (pow_mem hx _)
theorem Within.diff(hf:Within V f):Within V (derivative f):=by
 intro i
 rw[coeff_derivative]
 exact mul_mem (hf _) (add_mem (natCast_mem _ _) V.one_mem)
theorem Normal.simple(h:Normal V u a)
  (hf:Within V (linear u a*f))(hx:x∈V)
  (he:Multiple V t ((linear u a*f).eval x))
  (hu:Live V ((derivative (linear u a*f)).eval x))
  (hn:(linear u a).eval x∈V.nonunits):
  Near V t u x:=by
 have hf':=h.cancel hf
 rw[derivative_mul,eval_add,eval_mul,eval_mul] at hu
 have h₁:=hu.sub (((Multiple.base _ _).right (hf'.diff.value hx)).vanish hn)
 rw[add_sub_cancel_right,linear_eq,derivative_C_mul,derivative_X_sub_C,mul_one,eval_C] at h₁
 rw[eval_mul,linear_eq,eval_mul,eval_C,eval_sub,eval_X,eval_C,
  mul_right_comm] at he
 have hh:=h₁.cancel he
 have hz:=(Multiple.zero V t).minus hh
 rw[zero_sub,neg_sub] at hz
 exact hz
open Finset
variable{ι:Type}{s:Finset ι}{p q:ι→K}
theorem product_cancel(h:∀i∈s,Normal V (p i) (q i))
  (hf:Within V ((∏i∈s,linear (p i) (q i))*f)):Within V f:=by
 induction s using Finset.induction_on with
 | empty=>simpa using hf
 | insert i s hi ih=>
  rw[prod_insert hi,mul_assoc] at hf
  exact ih (fun j hj=>h j (mem_insert_of_mem hj))
   ((h i (mem_insert_self ..)).cancel hf)
theorem Live.prod(h:∀i∈s,Live V (p i)):Live V (∏i∈s,p i):=by
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty];exact .one _
 | insert i s hi ih=>
  rw[prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih (fun j hj=>h j (mem_insert_of_mem hj)))
end
section
variable{ι:Type}{s:Finset ι}{p q:ι→K}
/- IrisGaussBranch -/
section
theorem Within.mul(hf:Within V f)(hg:Within V g):Within V (f*g):=by
 intro n
 rw[coeff_mul]
 exact sum_mem fun _ _=>mul_mem (hf _) (hg _)
theorem Within.linear(h:Normal V u a):Within V (linear u a):=by
 intro n
 cases n with
 | zero=>
  rw[←mul_one (Iris71.Gauss.linear u a),linear_zero,show(1:K[X]).coeff 0=1 by simp,mul_one]
  exact neg_mem h.slot
 | succ n=>
  rw[←mul_one (Iris71.Gauss.linear u a),linear_coeff,show(1:K[X]).coeff (n+1)=0 by simp[coeff_one],mul_zero,sub_zero]
  apply mul_mem h.scale
  simp only[coeff_one]
  split<;>first | exact V.zero_mem | exact V.one_mem
theorem Within.product(h:∀i∈s,Within V (Iris71.Gauss.linear (p i) (q i))):
  Within V (∏i∈s,Iris71.Gauss.linear (p i) (q i)):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty]
  intro n
  simp only[coeff_one]
  split<;>first | exact V.zero_mem | exact V.one_mem
 | insert i s hi ih=>
  rw[prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem simple_root(h:∀i∈s,Normal V (p i) (q i))
  (hf:Within V f)(hc:f=(∏i∈s,Iris71.Gauss.linear (p i) (q i))*C b)
  (hx:x∈V)(ht:t∈V.nonunits)
  (he:Multiple V t (f.eval x))(hu:Live V ((derivative f).eval x)):
  ∃i∈s,Near V t (p i) x:=by
 obtain rfl:=hc
 have hm:=Within.product (fun i hi=>Within.linear (h i hi))
 have hb:Live V b:=by
  have hu':=hu
  rw[derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C,mul_comm] at hu'
  exact hu'.of_mul (hm.diff.value hx)
 have hi:∃i∈s,(linear (p i) (q i)).eval x∈V.nonunits:=by
  by_contra! hn
  rw[eval_mul,eval_C,eval_prod] at he
  exact((Live.prod hn).mul hb) (he.vanish ht)
 obtain⟨i,hi,hi'⟩:=hi
 rw[←mul_prod_erase s (fun i=>linear (p i) (q i)) hi,mul_assoc] at hf he hu
 exact⟨i,hi,(h i hi).simple hf hx he hu hi'⟩
end
section
variable{c:K}{H:ι→K}
/- IrisGaussProject -/
section
theorem product_normal(h:∀i∈s,Normal V (p i) (q i))
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i))):
  f=(∏i∈s,linear (p i) (q i))*C (b / ∏i∈s,q i):=by
 have hq:(∏i∈s,q i)≠0:=prod_ne_zero_iff.mpr (fun i hi=>(h i hi).nonzero)
 simp only[linear_eq,prod_mul_distrib,←map_prod]
 rw[mul_right_comm,←C_mul,mul_div_cancel₀ _ hq]
 exact hf
theorem Normal.scalar(h:∀i∈s,Normal V (p i) (q i))
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))(hw:Within V f):
  b/(∏i∈s,q i)∈V:=by
 rw[product_normal h hf] at hw
 simpa using product_cancel h hw 0
theorem normalized_total(h:∀i∈s,Normal V (p i) (q i)):
  b^m*(∏i∈s,H i) =
   (b / ∏i∈s,q i)^m*(∏i∈s,q i^m*H i):=by
 have hq:(∏i∈s,q i)≠0:=prod_ne_zero_iff.mpr (fun i hi=>(h i hi).nonzero)
 rw[prod_mul_distrib,prod_pow,←mul_assoc,←mul_pow,div_mul_cancel₀ _ hq]
theorem norm_integral(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hh:∀i∈s, ∀a,Normal V (p i) a→a^m*H i∈V):
  b^m*(∏i∈s,H i)∈V:=by
 choose q hq using fun i=>normal_exists V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 rw[normalized_total h]
 exact mul_mem (pow_mem (Normal.scalar h hf hw) _)
  (prod_mem fun i hi=>hh i hi _ (h i hi))
theorem norm_order(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hh:∀i∈s, ∀a,Normal V (p i) a→a^m*H i∈V)
  (hx:x∈V)(ht:t∈V.nonunits)
  (he:Multiple V t (f.eval x))(hu:Live V ((derivative f).eval x))
  (h₀:∀i∈s,Near V t (p i) x→Multiple V (t^n) (H i)):
  Multiple V (t^n) (b^m*(∏i∈s,H i)):=by
 choose q hq using fun i=>normal_exists V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 obtain⟨i,hi,hp⟩:=simple_root h hw (product_normal h hf) hx ht he hu
 rw[normalized_total h,←mul_prod_erase s (fun i=>q i^m*H i) hi]
 exact((((h₀ i hi hp).left (pow_mem (h i hi).scale _)).right
  (prod_mem fun j hj=>hh j (mem_of_mem_erase hj) _ (hq j))).left
  (pow_mem (Normal.scalar h hf hw) _))
end
/- IrisGaussScale -/
section
theorem line_scale(ha:a≠0)(hn:s.card≤n)
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i))):
  C (c*a^n)*shrink a f =
   C (c*a^(n-s.card)*b) * ∏i∈s,(Polynomial.X-C (a*p i)):=by
 rw[hf,map_mul (shrink a),shrink_C,_root_.map_prod]
 simp only[shrink_linear ha,prod_mul_distrib,prod_const]
 rw[←C_pow,←mul_assoc,←mul_assoc,←C_mul,←C_mul]
 congr 2
 rw[inv_pow,←div_eq_mul_inv]
 apply(div_eq_iff (pow_ne_zero _ ha)).mpr
 conv=>lhs;rw[←Nat.sub_add_cancel hn,pow_add]
 ring
theorem norm_bound(ha:a≠0)(hn:s.card≤n)
  (hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V (C (c*a^n)*shrink a f))
  (hh:∀i∈s, ∀q,Normal V (a*p i) q→w*q^m*H i∈V):
  (c*a^(n-s.card))^m*w^s.card*(b^m * ∏i∈s,H i)∈V:=by
 have h₁:=norm_integral (m:=m) (H:=fun i=>w*H i)
  (line_scale ha hn hf) hw (fun i hi q hq=>by
   rw[←mul_assoc,mul_comm _ w];exact hh i hi q hq)
 rw[prod_mul_distrib,prod_const] at h₁
 convert h₁ using 1
 rw[mul_pow (c*_)]
 ring
end
end
end
end
end
/- IrisGaussIntegral -/
section
variable{A K L:Type} [CommRing A][Field K][Field L][Algebra A L]
variable[Algebra A K][Algebra K L][IsScalarTower A K L]
theorem integral_test{x:L}(h:∀V:ValuationSubring L,(∀a:A,algebraMap A L a∈V) →
  x∈V):IsIntegral A x:=by
 let S:=(⊥ : Subalgebra A L)
 have hx:x∈ ⨅ V:{V:ValuationSubring L // (S.toSubring:Set L)⊆V.toSubring},
   V.1.toSubring:=by
  apply Subring.mem_iInf.mpr
  intro V
  exact h V.1 (fun a=>V.2 (S.algebraMap_mem a))
 rw[iInf_valuationSubring_superset,Subring.closure_eq] at hx
 have hx':IsIntegral S x:=(mem_integralClosure_iff S L).mp hx
 exact isIntegral_trans _ hx'
theorem fraction_test[IsFractionRing A K][IsIntegrallyClosed A]
  {x:K}(h:∀V:ValuationSubring L,(∀a:A,algebraMap A L a∈V) →
   algebraMap K L x∈V):∃a,algebraMap A K a=x:=
 IsIntegrallyClosed.algebraMap_eq_of_integral
  ((isIntegral_algebraMap_iff (B:=L)).mp (integral_test h))
end
end
section
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable{σ k:Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable{f:MvPolynomial σ k}{g:Polynomial (MvPolynomial σ k)}{i m n:ℕ}
/- IrisGaussTag -/
section
variable{w:(σ →₀ ℕ)→ℕ}{d:σ →₀ ℕ}
def tag(w:(σ →₀ ℕ)→ℕ)(f:R₀):R₁:=
 ∑d∈f.support,Polynomial.C (monomial d (f.coeff d))*Polynomial.X^(w d)
theorem slot_sum{ι:Type}(s:Finset ι)(p:ι→R₁)(n:ℕ):
  (∑i∈s,p i).coeff n= ∑i∈s,(p i).coeff n:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>rw[sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem read_tag(w:(σ →₀ ℕ)→ℕ)(f:R₀)(hd:d∈f.support):
  ((tag w f).coeff (w d)).coeff d=f.coeff d:=by
 rw[tag,slot_sum,coeff_sum,sum_eq_single_of_mem d hd]
 · rw[Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
 intro x _ hx
 rw[Polynomial.coeff_C_mul_X_pow]
 split
 · rw[coeff_monomial,ite_eq_right hx]
 rfl
theorem tag_ne(hf:f≠0)(w:(σ →₀ ℕ)→ℕ):tag w f≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hf
 intro h
 apply mem_support_iff.mp hd
 rw[←read_tag w _ hd,h,Polynomial.coeff_zero];rfl
theorem tag_lower(hh:Polynomial.X^m*g=tag w f):
  ∀d∈f.support,m≤w d:=by
 intro d hd
 by_contra hn
 apply mem_support_iff.mp hd
 rw[←read_tag w _ hd,←hh,Polynomial.coeff_X_pow_mul',ite_eq_right hn];rfl
abbrev anchor(σ k:Type) [Field k]:MvPolynomial σ k →ₐ[k]
  FractionRing (Polynomial (MvPolynomial σ k)):=
 IsScalarTower.toAlgHom k (MvPolynomial σ k) _
abbrev slot(σ k:Type) [Field k]:FractionRing (Polynomial (MvPolynomial σ k)):=
 algebraMap (Polynomial (MvPolynomial σ k)) _ Polynomial.X
theorem anchor_value(f:R₀):
  anchor σ k f=algebraMap R₁ K₁ (Polynomial.C f):=
 IsScalarTower.algebraMap_apply R₀ R₁ K₁ f
theorem slot_ne(σ k:Type)[Field k]:slot σ k≠0:=
 (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
theorem tag_image(w:(σ →₀ ℕ)→ℕ)(f:R₀):
  algebraMap R₁ K₁ (tag w f) =
   ∑d∈f.support,anchor σ k (monomial d (f.coeff d))*(slot σ k)^(w d):=by
 simp only[tag,map_sum,map_mul,map_pow,anchor_value,slot]
end
/- IrisGaussTouch -/
section
abbrev singleton(j:σ) (n:ℕ):σ →₀ ℕ:=Finsupp.single j n
def paint(w:(σ →₀ ℕ) →+ ℕ)(s:K₁):R₀ →ₐ[k] K₁:=
 aeval (fun j=>anchor σ k (MvPolynomial.X j)*s^(w (singleton j 1)))
variable{w:(σ →₀ ℕ) →+ ℕ}
theorem paint_mono(w:(σ →₀ ℕ) →+ ℕ)(s:K₁)(d:σ →₀ ℕ)(c:k):
  paint w s (monomial d c)=anchor σ k (monomial d c)*s^(w d):=by
 induction d using Finsupp.induction with
 | zero=>
  rw[map_zero,pow_zero,mul_one,monomial_zero']
  exact((paint w s).commutes c).trans ((anchor σ k).commutes c).symm
 | single_add j n d _ _ ih=>
  have he:w (Finsupp.single j n)=w (singleton j 1)*n:=by
   have hl:Finsupp.single j n=n•singleton j 1:=by
    ext x;by_cases h:x=j
    · subst x;simp[singleton]
    simp[singleton,h]
   rw[hl,map_nsmul,smul_eq_mul,mul_comm]
  rw[add_comm (Finsupp.single j n),monomial_add_single,map_add,he,
   map_mul,map_pow,ih,map_mul,map_pow,paint,aeval_X,pow_add,pow_mul,mul_pow]
  ring
theorem paint_eq(f:R₀)(w:(σ →₀ ℕ) →+ ℕ):
  paint w (slot σ k) f=algebraMap R₁ K₁ (tag w f):=by
 rw[tag_image]
 conv=>lhs;rw[as_sum f,map_sum]
 exact sum_congr rfl (fun i _=>paint_mono ..)
theorem paint_reverse(h:∀d∈f.support,w d≤n):
  slot σ k^n*paint w (slot σ k)⁻¹ f =
   algebraMap R₁ K₁ (tag (fun d=>n-w d) f):=by
 rw[tag_image]
 conv=>lhs;rw[as_sum f,map_sum,mul_sum]
 apply sum_congr rfl
 intro d hd
 rw[paint_mono,mul_left_comm,inv_pow,←pow_sub₀ (slot σ k) (slot_ne σ k) (h d hd)]
theorem paint_injective(w:(σ →₀ ℕ) →+ ℕ):
  Function.Injective (paint w (slot σ k)):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 by_contra h
 rw[paint_eq] at hf
 exact((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (tag_ne h w)) hf
theorem paint_reverse_injective(w:(σ →₀ ℕ) →+ ℕ):
  Function.Injective (paint w (slot σ k)⁻¹):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 by_contra h
 have hs:=paint_reverse (f:=f) (w:=w) (n:=f.support.sup w)
  (fun _ hd=>le_sup hd)
 rw[hf,mul_zero] at hs
 exact((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (tag_ne h _)) hs.symm
end
/- IrisGaussCharts -/
section
def mark(i:σ):(σ →₀ ℕ) →+ ℕ where
 toFun d:=d i
 map_zero':=rfl
 map_add' _ _:=rfl
def infinity(k:Type)[Field k](i:σ):MvPolynomial σ k →ₐ[k] FractionRing (Polynomial (MvPolynomial σ k)):=
 paint (mark i) (slot σ k)⁻¹
def germ(x:σ→k):R₀ →ₐ[k] K₁:=
 (paint Finsupp.degree (slot σ k)).comp (around x)
theorem infinity_X(i j:σ):
  infinity k i (MvPolynomial.X j) =
   anchor σ k (MvPolynomial.X j)*(if i=j then (slot σ k)⁻¹ else 1):=by
 rw[infinity,paint,aeval_X]
 simp[mark,singleton,Finsupp.single_apply,eq_comm]
theorem germ_X(x:σ→k)(i:σ):
  germ x (MvPolynomial.X i)=algebraMap k K₁ (x i)+anchor σ k (MvPolynomial.X i)*slot σ k:=by
 simp[germ,around,paint,singleton,add_comm]
theorem infinity_injective(k:Type)[Field k](i:σ):
  Function.Injective (infinity k i):=paint_reverse_injective _
theorem germ_injective(x:σ→k):Function.Injective (germ x):=
 (paint_injective Finsupp.degree).comp (around_injective x)
theorem germ_lower{x:σ→k}(h:algebraMap R₁ K₁ g=germ x f/slot σ k^n):
  f∈thick x n:=by
 have he:Polynomial.X^n*g=tag Finsupp.degree (around x f):=by
  apply IsFractionRing.injective R₁ K₁
  rw[map_mul,map_pow,h,←paint_eq]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (slot_ne σ k))
 change around x f∈idealOfVars σ k^n
 exact(mem_pow_idealOfVars_iff ..).mpr (tag_lower he)
theorem infinity_upper{i:σ}(h:algebraMap R₁ K₁ g=slot σ k^n*infinity k i f):
  degreeOf i f≤n:=by
 let m:=degreeOf i f+n
 have hu:∀d∈f.support,mark i d≤ m:=fun _ hd=>
  (degreeOf_le_iff.mp le_rfl _ hd).trans (Nat.le_add_right ..)
 have he:Polynomial.X^(degreeOf i f)*g=tag (fun d=>m-mark i d) f:=by
  apply IsFractionRing.injective R₁ K₁
  rw[map_mul,map_pow,h,←paint_reverse hu,←mul_assoc]
  exact congrArg (· * infinity k i f) (pow_add (slot σ k) _ _).symm
 apply degreeOf_le_iff.mpr
 intro d hd
 have hh:degreeOf i f≤degreeOf i f+n-d i:=tag_lower he d hd
 have h₁:=degreeOf_le_iff.mp (le_refl (degreeOf i f)) d hd
 omega
end
/- IrisGaussLift -/
section
theorem descend_aux(k A K B:Type)[Field B][IsAlgClosed B][Field k][CommRing A][Field K][Algebra K B][IsIntegrallyClosed A]
  [Algebra k A][Algebra k K][Algebra A K][IsFractionRing A K][IsScalarTower k A K]
  (x:K)(h:∀(L:Type)[Field L][Algebra k L][IsAlgClosed L]
   (φ:K →ₐ[k] L)(V:ValuationSubring L),(∀a:A,φ (algebraMap A K a)∈V) →
    φ x∈V):∃a,algebraMap A K a=x:=by
 let L:=B
 let:Algebra A L:=((algebraMap K L).comp (algebraMap A K)).toAlgebra
 let:IsScalarTower A K L:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
 let:Algebra k L:=((algebraMap K L).comp (algebraMap k K)).toAlgebra
 let:IsScalarTower k K L:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
 apply fraction_test (L:=L)
 exact h L (IsScalarTower.toAlgHom k K L)
theorem descend(k A K:Type)[Field k][CommRing A][Field K][IsIntegrallyClosed A]
  [Algebra k A][Algebra k K][Algebra A K][IsFractionRing A K][IsScalarTower k A K]
  (x:K)(h:∀(L:Type)[Field L][Algebra k L][IsAlgClosed L]
   (φ:K →ₐ[k] L)(V:ValuationSubring L),(∀a:A,φ (algebraMap A K a)∈V) →
    φ x∈V):∃a,algebraMap A K a=x:=by
 exact descend_aux k A K (AlgebraicClosure K) x h
abbrev Ground(σ k:Type) [Field k]:=FractionRing (MvPolynomial σ k)
abbrev unitMap(σ k:Type) [Field k]:=
 IsScalarTower.toAlgHom k (MvPolynomial σ k) (Ground σ k)
theorem unit_value(f:R₀):unitMap σ k f=algebraMap R₀ (Ground σ k) f:=rfl
theorem transfer{L:Type} [Field L][Algebra k L](φ:K₁ →ₐ[k] L)
  {ψ:R₀ →ₐ[k] K₁}(hψ:Function.Injective ψ):
  ∃χ:Ground σ k →ₐ[k] L, ∀f:R₀,χ (unitMap σ k f)=φ (ψ f):=by
 let w:Ground σ k →ₐ[k] K₁:=IsFractionRing.liftAlgHom hψ
 refine⟨φ.comp w,fun f=> ?_⟩
 rw[AlgHom.comp_apply,unit_value]
 unfold w
 rw[IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
 rfl
theorem within_base{L:Type} [Field L][Algebra k L]{φ:K₁ →ₐ[k] L}
  {V:ValuationSubring L}(h:∀a:R₁,φ (algebraMap R₁ K₁ a)∈V):
  (∀c:k,algebraMap k L c∈V)∧φ (slot σ k)∈V ∧
   (∀f:R₀,φ (anchor σ k f)∈V):=by
 refine⟨fun c=> ?_,h _,fun f=> ?_⟩
 · rw[←φ.commutes,IsScalarTower.algebraMap_apply k R₁ K₁]
   exact h _
 rw[anchor_value]
 exact h _
end
section
variable{L:Type} [Field L][Algebra k L]{V:ValuationSubring L}
variable[Fintype σ]{x:Ground σ k}{d:σ→ℕ}
/- IrisGaussMeasure -/
section
def coord(χ:Ground σ k →ₐ[k] L)(i:σ):=χ (unitMap σ k (MvPolynomial.X i))
def Bound(x:Ground σ k)(d:σ→ℕ):Prop:=
 ∀(L:Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ:Ground σ k →ₐ[k] L)
  (V:ValuationSubring L),(∀c:k,algebraMap k L c∈V) →
  ∀a:σ→ L,(∀i,a i≠0)→(∀i,a i∈V)→(∀i,a i*coord χ i∈V) →
   (∏i,a i^(d i))*χ x∈V
def Order(x:Ground σ k)(z:σ→k)(m:ℕ):Prop:=
 ∀(L:Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ:Ground σ k →ₐ[k] L)
  (V:ValuationSubring L),(∀c:k,algebraMap k L c∈V) →
  ∀t∈V.nonunits,(∀i,Near V t (coord χ i) (algebraMap k L (z i))) →
   Multiple V (t^m) (χ x)
theorem Bound.polynomial(h:Bound x d):∃f,unitMap σ k f=x:=by
 apply descend k R₀ (Ground σ k)
 intro L _ _ _ χ V hv
 have hc (c:k):algebraMap k L c∈V:=by
  rw[←χ.commutes,IsScalarTower.algebraMap_apply k R₀ (Ground σ k)]
  exact hv _
 have hm:=h L χ V hc (fun _=>1) (fun _=>one_ne_zero) (fun _=>V.one_mem)
  (fun i=>by rw[one_mul];exact hv _)
 simpa using hm
theorem Bound.degree(h:Bound x d)(hf:unitMap σ k f=x)(i:σ):
  degreeOf i f≤d i:=by
 suffices ∃g:R₁,algebraMap R₁ K₁ g=slot σ k^(d i)*infinity k i f by
  obtain⟨g,hg⟩:=this
  exact infinity_upper hg
 apply descend k R₁ K₁
 intro L _ _ _ φ V hv
 obtain⟨hc,ht,ha⟩:=within_base hv
 obtain⟨χ,hχ⟩:=transfer φ (infinity_injective k i)
 let t:=φ (slot σ k)
 have ht':t≠0:=(map_ne_zero_iff _ φ.injective).mpr (slot_ne σ k)
 let a:σ→ L:=fun j=>if i=j then t else 1
 have h₁:∀j,a j≠0:=fun j=>by unfold a;split<;>first | exact ht' | exact one_ne_zero
 have h₂:∀j,a j∈V:=fun j=>by
  unfold a;split
  · exact ht
  exact V.one_mem
 have h₃ (j:σ):a j*coord χ j∈V:=by
  rw[coord,hχ,infinity_X,map_mul]
  unfold a
  by_cases hj:i=j
  · rw[ite_eq_left hj,ite_eq_left hj,map_inv₀,mul_left_comm,mul_inv_cancel₀ ht',mul_one]
    exact ha _
  rw[ite_eq_right hj,ite_eq_right hj,map_one,one_mul,mul_one]
  exact ha _
 have h₄:(∏j,a j^d j)=t^(d i):=by
  rw[prod_eq_single i]
  · simp[a]
  · intro j _ hj
    simp[a,Ne.symm hj]
  simp
 have hh:=h L χ V hc a h₁ h₂ h₃
 rw[h₄,←hf,hχ] at hh
 rw[map_mul,map_pow]
 exact hh
end
/- IrisGaussOrder -/
section
theorem Order.thick{z:σ→k}(h:Order x z m)(hf:unitMap σ k f=x):
  f∈Koala73.Geometry.thick z m:=by
 suffices ∃g:R₁,algebraMap R₁ K₁ g=germ z f/slot σ k^m by
  obtain⟨g,hg⟩:=this
  exact germ_lower hg
 apply descend k R₁ K₁
 intro L _ _ _ φ V hv
 obtain⟨hc,ht,ha⟩:=within_base hv
 obtain⟨χ,hχ⟩:=transfer φ (germ_injective z)
 let t:=φ (slot σ k)
 have ht':t≠0:=(map_ne_zero_iff _ φ.injective).mpr (slot_ne σ k)
 rw[map_div₀,map_pow]
 by_cases he:t∈V.nonunits
 · have h₁ (j:σ):Near V t (coord χ j) (algebraMap k L (z j)):=by
    rw[Near,coord,hχ,germ_X,map_add,map_mul,φ.commutes,add_sub_cancel_left]
    exact(Multiple.base _ _).left (ha _)
   obtain⟨a,ha',h₂⟩:=h L χ V hc t he h₁
   rw[←hf,hχ] at h₂
   rw[h₂,mul_div_cancel_left₀ _ (pow_ne_zero m ht')]
   exact ha'
 have hx:φ (germ z f)∈V:=by
  rw[germ,AlgHom.comp_apply,paint_eq]
  exact hv _
 rw[div_eq_mul_inv,←inv_pow]
 exact mul_mem hx (pow_mem (Live.inv he) _)
theorem Bound.eliminate(h:Bound x d)(hx:x≠0):
  ∃f:R₀,f≠0∧(∀i,degreeOf i f≤d i) ∧
   ∀z m,Order x z m→f∈thick z m:=by
 obtain⟨f,hf⟩:=h.polynomial
 exact⟨f,fun h₀=>hx (by rw[←hf,h₀,map_zero]),h.degree hf,
  fun _ _ hu=>hu.thick hf⟩
end
end
end
section
open Polynomial Finset
open scoped Polynomial Classical
/- IrisGaussNorm -/
section
variable{F K L:Type} [Field F][Field K][Field L]
variable{f g:K[X]}{x:AdjoinRoot f}{n:ℕ}
omit [Field L] in
theorem list_packet{s:Multiset L}(h:s.card=n):
  ∃p:Fin n→ L,s= ↑(List.ofFn p):=by
 subst n
 induction s using Quotient.inductionOn with | _ l
 exact⟨l.get,by rw[List.ofFn_get];rfl⟩
omit [Field L] in
theorem prod_list{R:Type} [CommMonoid R](p:Fin n→ L)(g:L→R):
  (Multiset.map g ↑(List.ofFn p)).prod= ∏i,g (p i):=by
 rw[Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
 rfl
def representative(f:K[X])(x:AdjoinRoot f):K[X]:=
 (AdjoinRoot.mk_surjective x).choose
theorem mk_rep(x:AdjoinRoot f):AdjoinRoot.mk f (representative f x)=x:=
 (AdjoinRoot.mk_surjective x).choose_spec
def normOf(f:K[X])(x:AdjoinRoot f):=
 f.resultant (representative f x)/f.leadingCoeff^(representative f x).natDegree
theorem normOf_ne(hf:Irreducible f)(hx:x≠0):normOf f x≠0:=by
 have hg:¬ f∣representative f x:=fun h=>hx ((mk_rep _).symm.trans
  (AdjoinRoot.mk_eq_zero.mpr h))
 exact div_ne_zero (resultant_ne_zero _ _ ((hf.isCoprime_or_dvd _).resolve_right hg))
  (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))
variable[Algebra F K][Algebra F L][IsAlgClosed L]
theorem normOf_factor(hf:f≠0)(χ:K →ₐ[F] L):
  ∃τ:Fin f.natDegree→(AdjoinRoot f →ₐ[F] L),
   (∀i c,τ i (AdjoinRoot.of f c)=χ c) ∧
   f.map χ.toRingHom=C (χ f.leadingCoeff) *
    ∏i,(Polynomial.X-C (τ i (AdjoinRoot.root f))) ∧
   ∀x:AdjoinRoot f,χ (normOf f x)= ∏i,τ i x:=by
 let u:=χ.toRingHom
 have hi:Function.Injective u:=χ.injective
 have hs:=IsAlgClosed.splits (f.map u)
 have hl:=hs.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective hi _)
 obtain⟨p,hp⟩:=list_packet hl
 have he (i:Fin f.natDegree):eval₂ u (p i) f=0:=by
  rw[eval₂_eq_eval_map]
  apply(mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf)).mp
  rw[hp,Multiset.mem_coe]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩
 let τ (i:Fin f.natDegree):=AdjoinRoot.liftAlgHom f χ (p i) (he i)
 refine⟨τ,fun i c=>AdjoinRoot.liftAlgHom_of ..,?_,?_⟩
 · have hh:=hs.eq_prod_roots
   rw[leadingCoeff_map_of_injective hi,hp,prod_list] at hh
   simp only[τ,AdjoinRoot.liftAlgHom_root]
   exact hh
 intro x
 let g:=representative f x
 have h₁:u (f.resultant g)=u f.leadingCoeff^g.natDegree *
   ∏i,(g.map u).eval (p i):=by
  have hq:=resultant_eq_prod_eval (f.map u) (g.map u) g.natDegree natDegree_map_le hs
  rw[natDegree_map_eq_of_injective hi f,resultant_map_map,hp,prod_list,
   leadingCoeff_map_of_injective hi] at hq
  exact hq
 change u (f.resultant g/f.leadingCoeff^g.natDegree)=_
 rw[map_div₀,h₁,map_pow,mul_div_cancel_left₀ _
  (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr (leadingCoeff_ne_zero.mpr hf)))]
 apply prod_congr rfl
 intro i hi
 conv=>rhs;rw[←mk_rep x]
 exact(AdjoinRoot.liftAlgHom_mk f χ (p i) (he i) g).trans
  (eval₂_eq_eval_map u) |>.symm
end
section
variable{k L:Type} [Field k][Field L][Algebra k L]
local notation "R₀" => MvPolynomial (Fin 3) k
local notation "K₀" => Ground (Fin 3) k
variable{f:Polynomial (Ground (Fin 3) k)}{r:AdjoinRoot f}
variable{x y a b D A B m n:ℕ}
/- IrisGaussBounds -/
section
def cost(α:Fin 3→ L)(a b x:ℕ):=α 1^a*α 2^b*α 0^x
structure Scale(χ:K₀ →ₐ[k] L) (V:ValuationSubring L) (α:Fin 3→ L):Prop where
 base:∀c:k,algebraMap k L c∈V
 nonzero:∀i,α i≠0
 member:∀i,α i∈V
 position:∀i,α i*coord χ i∈V
def PlaneCap(f:Polynomial K₀)(a b x:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(α:Fin 3→ L),Scale χ V α →
  Within V (C (cost α a b x)*shrink (α 0) (f.map χ.toRingHom))
def RootCap(f:Polynomial K₀)(r:AdjoinRoot f)(A B D m:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(α:Fin 3→ L),Scale χ V α →
  ∀τ:AdjoinRoot f →ₐ[k] L,(∀c,τ (AdjoinRoot.of f c)=χ c) →
  ∀q,Normal V (α 0*τ (AdjoinRoot.root f)) q→cost α A B D*q^m*τ r∈V
def sweep(f:Polynomial K₀)(r:AdjoinRoot f)(m:ℕ):=
 f.leadingCoeff^m*normOf f r
theorem sweep_ne(m:ℕ)(hf:Irreducible f)(hr:r≠0):
  sweep f r m≠0:=
 mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero)) (normOf_ne hf hr)
def widths(x y a b D m A B:ℕ):Fin 3→ℕ:=
 ![y*D+(x-y)*m,y*A+a*m,y*B+b*m]
theorem widths_cost(α:Fin 3→ L):
  (∏i,α i^(widths x y a b D m A B i)) =
   cost α a b (x-y)^m*cost α A B D^y:=by
 simp[Fin.prod_univ_three,widths,cost,pow_add,mul_pow]
 simp only[←pow_mul]
 ring
theorem sweep_bound(hf:f≠0)(hy:f.natDegree=y)(hx:y≤x)
  (hp:PlaneCap f a b x)(hr:RootCap f r A B D m):
  Bound (sweep f r m) (widths x y a b D m A B):=by
 intro L _ _ _ χ V hc α h₁ h₂ h₃
 have h:Scale χ V α:=⟨hc,h₁,h₂,h₃⟩
 obtain⟨τ,ht,he,hn⟩:=normOf_factor hf χ
 have hy': #(univ:Finset (Fin f.natDegree))=y:=by simp[hy]
 have hh:=norm_bound (a:=α 0) (h₁ 0) (hy'.le.trans hx)
  (m:=m) (w:=cost α A B D) (H:=fun i=>τ i r)
  (c:=α 1^a*α 2^b) he (hp L χ V α h)
  (fun i _ q hq=>hr L χ V α h _ (ht i) q hq)
 rw[hy'] at hh
 rw[widths_cost,sweep,map_mul,map_pow,hn]
 exact hh
end
/- IrisGaussVisit -/
section
variable{z:Fin 3→k}{χ:K₀ →ₐ[k] L}{V:ValuationSubring L}{t:L}
structure Chart(χ:K₀ →ₐ[k] L) (V:ValuationSubring L) (t:L) (z:Fin 3→k):
  Prop where
 base:∀c:k,algebraMap k L c∈V
 positive:t∈V.nonunits
 near:∀i,Near V t (coord χ i) (algebraMap k L (z i))
theorem Near.bound{x y:L}(hx:Near V t x y)(ht:t∈V.nonunits)(hy:y∈V):
  x∈V:=by
 simpa only[sub_add_cancel] using add_mem (Multiple.bound hx (V.nonunits_le ht)) hy
theorem shrink_one(g:L[X]):shrink 1 g=g:=by
 ext n
 simp only[shrink_coeff,inv_one,one_pow,mul_one]
theorem cost_one(a b x:ℕ):cost (1:Fin 3→ L) a b x=1:=by simp[cost]
def Visit(f:K₀[X])(r:AdjoinRoot f)(z:Fin 3→k)(u:k)(n:ℕ):=
 ∀(L:Type) [Field L] [Algebra k L] (χ:K₀ →ₐ[k] L)
  (V:ValuationSubring L)(t:L),Chart χ V t z →
  Multiple V t ((f.map χ.toRingHom).eval (algebraMap k L u)) ∧
  Live V ((derivative (f.map χ.toRingHom)).eval (algebraMap k L u)) ∧
  ∀τ:AdjoinRoot f →ₐ[k] L,(∀c,τ (AdjoinRoot.of f c)=χ c) →
   Near V t (τ (AdjoinRoot.root f)) (algebraMap k L u)→Multiple V (t^n) (τ r)
theorem sweep_order{u:k}(hf:f≠0)(hp:PlaneCap f a b x)
  (hr:RootCap f r A B D m)(hv:Visit f r z u n):
  Order (sweep f r m) z n:=by
 intro L _ _ _ χ V hc t ht hz
 have h:Chart χ V t z:=⟨hc,ht,hz⟩
 obtain⟨τ,hτ,he,hn⟩:=normOf_factor hf χ
 have hs:Scale χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.near i).bound ht (hc _)
 have hw:=hp L χ V 1 hs
 rw[cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hw
 have h₁ (i:Fin f.natDegree) (_:i∈univ) (q:L)
   (hq:Normal V (τ i (AdjoinRoot.root f)) q):
   q^m*τ i r∈V:=by
  have hh:=hr L χ V 1 hs _ (hτ i) q
   (by rw[Pi.one_apply,one_mul];exact hq)
  rwa[cost_one,one_mul] at hh
 obtain⟨h₀,hu,h₂⟩:=hv L χ V t h
 rw[sweep,map_mul,map_pow,hn]
 exact norm_order he hw h₁ (hc u) ht h₀ hu (fun i _=>h₂ _ (hτ i))
end
end
end
end Iris71.Gauss
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
section
open Atlas71 Atlas71.Multi Gauss
open MvPolynomial (degreeOf)
open scoped Polynomial Classical
section
variable{k:Type} [Field k]
abbrev Pair(k:Type) [Field k]:=MvPolynomial (Fin 2) k
def insertV(k:Type)[Field k]:Polynomial k →ₐ[k] Pair k:=
 Polynomial.aeval (MvPolynomial.X 0)
def takeV(k:Type)[Field k]:Pair k →ₐ[k] Polynomial k:=
 MvPolynomial.aeval ![Polynomial.X,0]
theorem take_insert(f:Polynomial k):takeV k (insertV k f)=f:=by
 have e:(takeV k).comp (insertV k)=AlgHom.id k _:=by
  ext
  simp only[AlgHom.comp_apply,AlgHom.id_apply,insertV,Polynomial.aeval_X,
   takeV,MvPolynomial.aeval_X];rfl
 exact DFunLike.congr_fun e f
theorem insert_take{F:Pair k}(hw:degreeOf 1 F=0):insertV k (takeV k F)=F:=by
 let g:=(insertV k).comp (takeV k)
 let i:=AlgHom.id k (Pair k)
 apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(g.commutes c).trans (i.commutes c).symm
 intro j hj _
 change insertV k (takeV k (MvPolynomial.X j))=MvPolynomial.X j
 rw[takeV,MvPolynomial.aeval_X]
 fin_cases j
 · exact Polynomial.aeval_X (R:=k) _
 exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem insert_degree(f:Polynomial k):degreeOf 0 (insertV k f)=f.natDegree:=by
 have e:MvPolynomial.finSuccEquiv k 1 (insertV k f) =
   f.map (MvPolynomial.C (σ:=Fin 1)):=by
  induction f using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,hp,hq,Polynomial.map_add]
  | monomial n a=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insertV,
    Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
    AlgEquiv.commutes,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
   rfl
 rw[←MvPolynomial.natDegree_finSuccEquiv,e,
  Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
theorem take_prime{F:Pair k}(hw:degreeOf 1 F=0)
  (hp:Prime F):Prime (takeV k F):=by
 constructor
 · intro hh
   exact hp.ne_zero ((insert_take hw).symm.trans (by rw[hh,map_zero]))
 constructor
 · intro hh
   exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertV k))
 intro a b hab
 have ht:=map_dvd (insertV k) hab
 rw[map_mul,insert_take hw] at ht
 rcases hp.dvd_or_dvd ht with h|h
 · left
   have he:=map_dvd (takeV k) h
   rwa[take_insert] at he
 right
 have he:=map_dvd (takeV k) h
 rwa[take_insert] at he
end
def fieldSlots:(Fin 2 ⊕ Fin 3) ≃ Fin 5:=
 (finSumFinEquiv.trans (Equiv.swap 0 2)).trans (Equiv.swap 1 2)
abbrev Scalar:=Ground (Fin 3) Ω
def plane:R →ₐ[Ω] Polynomial Scalar:=
 ((takeV Scalar).restrictScalars Ω).comp (generic fieldSlots Ω)
variable{F G:R}
theorem field_degree(i:Fin 2)(F:R):
  degreeOf i (generic fieldSlots Ω F)=degreeOf (fieldSlots (.inl i)) F:=by
 rw[MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup]
 exact wt_generic fieldSlots (fun m=>m i) F
theorem field_free(h:degreeOf 2 F=0):
  degreeOf 1 (generic fieldSlots Ω F)=0:=by rw[field_degree];exact h
theorem plane_degree(h:degreeOf 2 F=0):(plane F).natDegree=planeY F:=by
 change (takeV Scalar (generic fieldSlots Ω F)).natDegree=_
 rw[←insert_degree,insert_take (field_free h),field_degree]
 rfl
theorem plane_proper(hw:degreeOf 2 F=0)(hy:0<planeY F):
  Ideal.span {generic fieldSlots Ω F}≠ ⊤ := by
 intro hh
 have hu:=(Ideal.span_singleton_eq_top.mp hh).map (takeV Scalar)
 exact(Nat.ne_of_gt hy) ((plane_degree hw).symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
theorem plane_prime(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F):
  Prime (plane F):=by
 have ht:=(incident_prime fieldSlots hp (plane_proper hw hy)
  (Ideal.mem_span_singleton_self _)).1
 have hn:=(map_ne_zero_iff _ (generic_injective fieldSlots Ω)).mpr hp.ne_zero
 exact take_prime (field_free hw) ((Ideal.span_singleton_prime hn).mp ht)
theorem plane_dvd(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (hg:degreeOf 2 G=0)(he:plane F∣plane G):F∣G:=by
 apply incident_dvd fieldSlots hp (plane_proper hw hy) (Ideal.mem_span_singleton_self _)
 have hh:=map_dvd (insertV Scalar) he
 change insertV Scalar (takeV Scalar (generic fieldSlots Ω F))∣insertV Scalar (takeV Scalar (generic fieldSlots Ω G)) at hh
 rwa[insert_take (field_free hw),insert_take (field_free hg)] at hh
end
/- IrisRadialUnpack -/
section
open MvPolynomial Finset Gauss
open scoped Classical
variable{i:Fin 5}{F:R}{n:ℕ}{d:Fin 5 →₀ ℕ}
def unpack(i:Fin 5):R →ₐ[Ω] Polynomial R:=
 aeval (fun j=>if j=i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem unpack_free(hw:degreeOf i F=0):unpack i F=Polynomial.C F:=by
 apply MvPolynomial.hom_congr_vars (f₁:=(unpack i).toRingHom)
  (f₂:=(Polynomial.C:R →+* Polynomial R)) (p₁:=F) _ _ rfl
 · ext c:1
   exact(unpack i).commutes c
 intro j hj _
 have h:j≠i:=by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
 change unpack i (MvPolynomial.X j)=Polynomial.C (MvPolynomial.X j)
 rw[unpack,aeval_X,ite_eq_right h]
theorem unpack_at(i:Fin 5)(F:R):
  (unpack i F).eval (MvPolynomial.X i)=F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[unpack_free (degreeOf_C _ _),Polynomial.eval_C]
 | add f g hf hg=>rw[map_add,Polynomial.eval_add,hf,hg]
 | mul_X f j hf=>
  rw[map_mul,Polynomial.eval_mul,hf,unpack,aeval_X]
  split
  · subst j;rw[Polynomial.eval_X]
  rw[Polynomial.eval_C]
theorem unpack_mono(i:Fin 5)(d:Fin 5 →₀ ℕ)(c:Ω):
  unpack i (monomial d c) =
   Polynomial.C (monomial (d.erase i) c)*Polynomial.X^(d i):=by
 by_cases h:c=0
 · rw[h,map_zero,map_zero,map_zero,map_zero,zero_mul]
 have he:d=d.erase i+Finsupp.single i (d i):=by
  ext j;by_cases hj:j=i
  · subst j;simp
  simp[Finsupp.erase_ne hj,hj]
 have hw:degreeOf i (monomial (d.erase i) c)=0:=by
  rw[degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
 conv_lhs=>rw[he,monomial_add_single,map_mul,unpack_free hw,map_pow,unpack,aeval_X,ite_eq_left rfl]
theorem unpack_support(h:d∈((unpack i F).coeff n).support):
  ∃e∈F.support,e i=n∧d=e.erase i:=by
 by_contra! hc
 apply mem_support_iff.mp h
 conv_lhs=>rw[as_sum F,map_sum,slot_sum,coeff_sum]
 refine sum_eq_zero (fun e he=> ?_)
 rw[unpack_mono,Polynomial.coeff_C_mul_X_pow]
 split
 next h=>
  rw[coeff_monomial,ite_eq_right]
  exact(hc e he h.symm).symm
 rfl
theorem unpack_clean(i:Fin 5)(F:R)(n:ℕ):
  degreeOf i ((unpack i F).coeff n)=0:=by
 rw[degreeOf_eq_sup]
 apply Nat.eq_zero_of_le_zero
 apply Finset.sup_le
 intro d hd
 obtain⟨e,_,_,rfl⟩:=unpack_support hd
 exact Finsupp.erase_same.le
theorem unpack_degree(i:Fin 5)(F:R):(unpack i F).natDegree≤degreeOf i F:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 by_contra hc
 obtain⟨d,hd⟩:=support_nonempty.mpr hc
 obtain⟨e,he,rfl,_⟩:=unpack_support hd
 exact hn.not_ge (monomial_le_degreeOf i he)
end
/- IrisRadialQuotient -/
section
open Atlas71.Multi Gauss
open MvPolynomial (aeval degreeOf)
open scoped Classical Polynomial
variable{F G:R}
abbrev Root(F:R):=AdjoinRoot (plane F)
def residue(F:R):R →+* Root F:=
 (AdjoinRoot.mk (plane F)).comp plane.toRingHom
def vertical(F:R):R →+* Polynomial (Root F):=
 (Polynomial.mapRingHom (residue F)).comp (unpack 2).toRingHom
theorem residue_dvd(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (hg:degreeOf 2 G=0)(he:residue F G=0):F∣G:=
 plane_dvd hp hw hy hg (AdjoinRoot.mk_eq_zero.mp he)
theorem vertical_free(F:R)(hw:degreeOf 2 G=0):
  vertical F G=Polynomial.C (residue F G):=by
 change (unpack 2 G).map _=_
 rw[unpack_free hw,Polynomial.map_C]
theorem vertical_coeff(F G:R)(i:ℕ):
  (vertical F G).coeff i=residue F ((unpack 2 G).coeff i):=by
 change ((unpack 2 G).map _).coeff i=_
 rw[Polynomial.coeff_map]
theorem vertical_dvd(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (he:vertical F G=0):F∣G:=by
 have hd:Polynomial.C F∣unpack 2 G:=by
  apply(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply residue_dvd hp hw hy (unpack_clean ..)
  rw[←vertical_coeff,he,Polynomial.coeff_zero]
 have hv:=Polynomial.eval_dvd (x:=MvPolynomial.X 2) hd
 rwa[Polynomial.eval_C,unpack_at] at hv
def initial(i:Fin 3):Scalar:=unitMap (Fin 3) Ω (MvPolynomial.X i)
theorem plane_main(i:Fin 2):plane (MvPolynomial.X (fieldSlots (.inl i))) =
  (![Polynomial.X,0]:Fin 2→ Polynomial Scalar) i:=by
 change takeV Scalar (generic fieldSlots Ω (MvPolynomial.X (fieldSlots (.inl i))))=_
 rw[generic_left,takeV,MvPolynomial.aeval_X]
theorem plane_aux(i:Fin 3):plane (MvPolynomial.X (fieldSlots (.inr i))) =
  Polynomial.C (initial i):=by
 change takeV Scalar (generic fieldSlots Ω (seedPoly fieldSlots Ω i))=_
 rw[generic_right,AlgHom.commutes];rfl
theorem plane_X(i:Fin 5):plane (MvPolynomial.X i) =
  ![Polynomial.C (initial 0),Polynomial.X,0,Polynomial.C (initial 1),Polynomial.C (initial 2)] i:=by
 fin_cases i
 · exact plane_aux 0
 · exact plane_main 0
 · exact plane_main 1
 · exact plane_aux 1
 exact plane_aux 2
variable{L:Type} [Field L][Algebra Ω L]
def row(χ:Scalar →ₐ[Ω] L)(u w:L):Fin 5→ L:=
 ![Gauss.coord χ 0,u,w,Gauss.coord χ 1,Gauss.coord χ 2]
theorem plane_eval(χ:Scalar →ₐ[Ω] L)(u:L)(G:R):
  ((plane G).map χ.toRingHom).eval u=aeval (row χ u 0) G:=by
 induction G using MvPolynomial.induction_on with
 | C c=>
  rw[MvPolynomial.aeval_C]
  change ((plane (algebraMap Ω R c)).map _).eval _=_
  rw[plane.commutes]
  change ((Polynomial.C (algebraMap Ω Scalar c)).map _).eval _=_
  rw[Polynomial.map_C,Polynomial.eval_C];exact χ.commutes c
 | add f g hf hg=>rw[map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg,map_add]
 | mul_X f i hf=>
  rw[map_mul,Polynomial.map_mul,Polynomial.eval_mul,hf,map_mul,MvPolynomial.aeval_X,plane_X]
  fin_cases i<;>simp[row,initial,Gauss.coord]
theorem residue_eval(χ:Scalar →ₐ[Ω] L)(τ:Root F →ₐ[Ω] L)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)(G:R):
  τ (residue F G)=aeval (row χ (τ (AdjoinRoot.root (plane F))) 0) G:=by
 rw[←plane_eval]
 change τ (AdjoinRoot.mk (plane F) (plane G))=_
 generalize plane G=f
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
   Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  congr 1;exact ht c
end
/- IrisRadialScale -/
section
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable{F:R}{d w a b i:ℕ}
def Dims(F:R)(d w a b:ℕ):Prop:=
 ∀e∈F.support,e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a∧e 4≤b
theorem dims_plane(hw:degreeOf 2 F=0):
  Dims F (planeX F) (planeY F) (planeA F) (planeB F):=by
 intro e he
 have h:e 2=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le e he)
 refine⟨Finset.le_sup (f:=jetF slots) he,?_,monomial_le_degreeOf 3 he,monomial_le_degreeOf 4 he⟩
 rw[h,mul_zero,add_zero]
 exact monomial_le_degreeOf 1 he
theorem dims_raw{H:Flow.Raw}(hf:Flow.Fits H d w a b):
  Dims (Flow.includeRaw H) d w a b:=by
 intro e he
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hf e (by rwa[Flow.raw_support] at he)
 exact⟨by omega,by omega,h₄,h₅⟩
theorem Dims.bound(h:Dims F d w a b):degreeOf 2 F≤w/2:=by
 rw[degreeOf_le_iff]
 intro e he
 have:=(h e he).2.1
 omega
theorem Dims.unpackV(h:Dims F d w a b):
  Dims ((unpack 1 F).coeff i) (d-i) (w-i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=unpack_support he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠1),
  Finsupp.erase_ne (by decide:(2:Fin 5)≠1),Finsupp.erase_ne (by decide:(3:Fin 5)≠1),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠1)]
 exact⟨by omega,by omega,h₃,h₄⟩
theorem Dims.unpackW(h:Dims F d w a b):
  Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=unpack_support he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(1:Fin 5)≠2),Finsupp.erase_ne (by decide:(3:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠2)]
 exact⟨by omega,by omega,h₃,h₄⟩
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{α:Fin 3→ L}{q v:L}
theorem Dims.scale(h:Dims F d w a b)(hc:Scale χ V α)
  (hq:q∈V)(hv:q*(α 0*v)∈V):
  Gauss.cost α a b d*q^w*aeval (row χ v 0) F∈V:=by
 rw[as_sum F,map_sum,Finset.mul_sum]
 apply V.sum_mem
 intro e he
 obtain⟨h₀,h₁,h₂,h₃⟩:=h e he
 obtain⟨d',hd⟩:=Nat.exists_eq_add_of_le (by omega:e 0+e 1≤d)
 obtain⟨w',hw⟩:=Nat.exists_eq_add_of_le (by omega:e 1≤w)
 obtain⟨a',ha⟩:=Nat.exists_eq_add_of_le h₂
 obtain⟨b',hb⟩:=Nat.exists_eq_add_of_le h₃
 have hh:algebraMap Ω L (F.coeff e) *
   ((α 0*Gauss.coord χ 0)^e 0*(q*(α 0*v))^e 1*(0:L)^e 2 *
    (α 1*Gauss.coord χ 1)^e 3*(α 2*Gauss.coord χ 2)^e 4) *
   (α 0^d'*q^w'*α 1^a'*α 2^b')∈V:=by
  exact mul_mem (mul_mem (hc.base _) (mul_mem (mul_mem (mul_mem
   (mul_mem (pow_mem (hc.position 0) _) (pow_mem hv _)) (pow_mem V.zero_mem _))
   (pow_mem (hc.position 1) _)) (pow_mem (hc.position 2) _)))
   (mul_mem (mul_mem (mul_mem (pow_mem (hc.member _) _) (pow_mem hq _))
    (pow_mem (hc.member _) _)) (pow_mem (hc.member _) _))
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_five]
 change Gauss.cost α a b d*q^w*(algebraMap Ω L (F.coeff e) *
  (Gauss.coord χ 0^e 0*v^e 1*(0:L)^e 2*Gauss.coord χ 1^e 3*Gauss.coord χ 2^e 4))∈V
 convert hh using 1
 simp only[Gauss.cost,hd,hw,ha,hb,pow_add,mul_pow]
 ring
end
section
open Atlas71.Multi Gauss
/- IrisRadialCaps -/
section
open MvPolynomial (aeval degreeOf)
open Polynomial (C)
open scoped Classical
variable{F Q:R}{d w a b i:ℕ}
variable{L:Type} [Field L]
theorem rescale_cost{α:Fin 3→ L}{q:L}(hα:α 0≠0)(hq:q≠0)
  (hi:i≤d)(hj:2*i≤w):
  Gauss.cost α a b d*q^w*(α 0*q^2)⁻¹^i =
   Gauss.cost α a b (d-i)*q^(w-2*i):=by
 simp only[Gauss.cost,pow_sub₀ _ hα hi,pow_sub₀ _ hq hj,
  pow_mul,mul_inv,mul_pow,inv_pow]
 ring
variable[Algebra Ω L]{χ:Scalar →ₐ[Ω] L}{V:ValuationSubring L}
variable{α:Fin 3→ L}{q:L}{τ:Root F →ₐ[Ω] L}
theorem plane_unpack(χ:Scalar →ₐ[Ω] L)(F:R):(plane F).map χ.toRingHom =
  (unpack 1 F).map (aeval (row χ 0 0)).toRingHom:=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[unpack_free (MvPolynomial.degreeOf_C _ _),Polynomial.map_C]
  change (plane (algebraMap Ω R c)).map _=C (aeval _ (algebraMap Ω R c))
  rw[plane.commutes,AlgHom.commutes]
  change (C (algebraMap Ω Scalar c)).map _=_
  rw[Polynomial.map_C];exact congrArg C (χ.commutes c)
 | add f g hf hg=>rw[map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,plane_X,
   unpack,MvPolynomial.aeval_X]
  congr 1
  fin_cases i<;>simp[row,initial,Gauss.coord]
theorem plane_cap(hw:degreeOf 2 F=0):
  PlaneCap (plane F) (planeA F) (planeB F) (planeX F):=by
 intro L _ _ χ V α hc i
 rw[Polynomial.coeff_C_mul,shrink_coeff,plane_unpack,Polynomial.coeff_map]
 by_cases hi:i≤planeX F
 · have h:=((dims_plane hw).unpackV (i:=i)).scale hc V.one_mem
    (v:=0) (by rw[mul_zero,mul_zero];exact V.zero_mem)
   rw[one_pow,mul_one,Gauss.cost,pow_sub₀ _ (hc.nonzero 0) hi] at h
   rw[Gauss.cost,inv_pow]
   change _*(aeval (row χ 0 0) _*_)∈V
   rw[mul_comm (aeval (row χ 0 0) _),←mul_assoc,mul_assoc (_*_) (α 0^_)]
   exact h
 have hh:degreeOf 1 F≤planeX F:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(dims_plane hw e he).1
  omega
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt
  (((unpack_degree 1 F).trans hh).trans_lt (lt_of_not_ge hi)),map_zero,zero_mul,mul_zero]
 exact V.zero_mem
theorem Dims.atRoot(h:Dims Q d w a b)(hc:Scale χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  Gauss.cost α a b d*q^w*τ (residue F Q)∈V:=by
 rw[residue_eval χ τ ht]
 exact h.scale hc hq.scale hq.slot
theorem Dims.scale_vertical(h:Dims Q d w a b)(hc:Scale χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  Within V (C (Gauss.cost α a b d*q^w) *
   shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)):=by
 intro i
 rw[Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
 by_cases he:(unpack 2 Q).coeff i=0
 · rw[he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
 obtain⟨e,he'⟩:=MvPolynomial.support_nonempty.mpr he
 obtain⟨g,hg,hgi,_⟩:=unpack_support he'
 obtain⟨h₀,h₁,_⟩:=h g hg
 rw[mul_comm (τ.toRingHom _),←mul_assoc,
  rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
 exact(h.unpackW (i:=i)).atRoot hc ht hq
end
/- IrisRadialTrim -/
section
open Polynomial (C)
open scoped Classical
variable{F Q D N:R}{d w A B x y a b j r:ℕ}
variable{L:Type} [Field L]
theorem scale_shift{α:Fin 3→ L}{q z u:L}
  (hx:0<x)(hy:0<y)(a b:ℕ):
  (Gauss.cost α a b (x-1)*q^(y-1)*z)*((α 0*q^2)*u) =
  Gauss.cost α a b x*q^(y+1)*(z*u):=by
 have h₀:α 0^x=α 0^(x-1)*α 0:=by rw[←pow_succ,Nat.sub_add_cancel hx]
 have h₁:q^(y+1)=q^(y-1)*q^2:=by rw[←pow_add,show y-1+2=y+1 by omega]
 rw[Gauss.cost,Gauss.cost,h₀,h₁]
 ring
theorem scale_balance(α:Fin 3→ L)(q z u:L)(A B d w a b x y r:ℕ):
  (Gauss.cost α a b x*q^y*z)^r*(Gauss.cost α A B d*q^w*u) =
  Gauss.cost α (A+a*r) (B+b*r) (d+x*r)*q^(w+y*r)*(z^r*u):=by
 simp only[Gauss.cost,pow_add,pow_mul,mul_pow]
 ring
structure Balance(F N D:R) (x y a b:ℕ) (G:Root F):Prop where
 positive:0<y
 ordered:y≤x
 top:Dims N x (y+1) a b
 bottom:Dims D (x-1) (y-1) a b
 equation:residue F D*G= -residue F N
variable{G:Root F}{Q':Polynomial (Root F)}
theorem Balance.cap(p:Balance F N D x y a b G)(h:Dims Q d w A B)
  (hf:vertical F Q=(Polynomial.X-C G)^j*Q')(hi:j≤d)(hj:2*j≤w)
  (hn:Q'.natDegree≤j+r):
  RootCap (plane F) (residue F D^r*Q'.eval G)
   (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r):=by
 intro L _ _ χ V α hc τ ht q hq
 have hb:=p.bottom.atRoot hc ht hq
 have hb':(Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
   ((α 0*q^2)*τ G)∈V:=by
  rw[scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
   map_neg,mul_neg]
  exact neg_mem (p.top.atRoot hc ht hq)
 have he:=h.scale_vertical hc ht hq
 rw[hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
  Polynomial.map_X,Polynomial.map_C] at he
 have hu:=shrink_trim (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
  he (Polynomial.natDegree_map_le.trans hn) hb hb'
 rw[rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
  Polynomial.eval_map_apply,scale_balance] at hu
 rw[map_mul,map_pow]
 exact hu
end
end
end Iris71.Geo.Radial
/- IrisRadialNear -/
section
namespace Iris71.Gauss
open Koala73.Geometry MvPolynomial
open scoped Classical
variable{σ k L:Type} [Field k][Field L][Algebra k L]
variable{V:ValuationSubring L}{a b c d t:L}
theorem Near.add(ha:Near V t a b)(hc:Near V t c d):Near V t (a+c) (b+d):=by
 unfold Near
 rw[add_sub_add_comm]
 exact Multiple.sum ha hc
theorem Near.mul(ha:Near V t a b)(hc:Near V t c d)(hb:b∈V)(h:c∈V):
  Near V t (a*c) (b*d):=by
 unfold Near
 rw[show a*c-b*d=(a-b)*c+b*(c-d) by ring]
 exact(Multiple.right ha h).sum (Multiple.left hc hb)
theorem live_base(h:∀c:k,algebraMap k L c∈V){x:k}(hx:x≠0):
  Live V (algebraMap k L x):=by
 intro he
 rcases V.mem_nonunits_iff_or.mp he with he|he
 · exact hx ((map_eq_zero_iff _ (algebraMap k L).injective).mp he)
 exact he (by rw[←map_inv₀];exact h _)
structure Approx(V:ValuationSubring L) (t:L) (x:σ→ L) (z:σ→k):Prop where
 base:∀c:k,algebraMap k L c∈V
 positive:t∈V.nonunits
 near:∀i,Near V t (x i) (algebraMap k L (z i))
variable{x:σ→ L}{z:σ→k}{F:MvPolynomial σ k}{n:ℕ}
theorem Approx.eval(h:Approx V t x z)(F:MvPolynomial σ k):
  Near V t (aeval x F) (algebraMap k L (aeval z F)):=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[aeval_C,aeval_C,Algebra.algebraMap_self_apply,Near,sub_self]
  exact Multiple.zero _ _
 | add f g hf hg=>rw[map_add,map_add,map_add];exact hf.add hg
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,aeval_X,aeval_X]
  exact hf.mul (h.near i) (h.base _) ((h.near i).bound h.positive (h.base _))
theorem Approx.live(h:Approx V t x z)(hf:aeval z F≠0):Live V (aeval x F):=
 (h.eval F).live h.positive (live_base h.base hf)
theorem Approx.low(h:Approx V t x z)(hf:aeval z F=0):Multiple V t (aeval x F):=by
 have h':=h.eval F
 rwa[Near,hf,map_zero,sub_zero] at h'
theorem Approx.order(h:Approx V t x z)(hf:F∈thick z n):
  Multiple V (t^n) (aeval x F):=by
 induction n generalizing F with
 | zero=>
  rw[pow_zero]
  exact⟨_,(h.eval F).bound h.positive (h.base _),(one_mul _).symm⟩
 | succ n ih=>
  rw[thick_eq_pow,pow_succ,←thick_eq_pow] at hf
  rw[pow_succ]
  refine Submodule.mul_induction_on (C:=fun f=>Multiple V (t^n*t) (aeval x f)) hf
   (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
  · rw[map_mul];exact(ih ha).times (h.low (thick_one.mp hb))
  rw[map_add];exact ha.sum hb
end Iris71.Gauss
end
/- IrisRadialBranch -/
section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable{F Q:R}{z:Fin 5→Ω}
theorem plane_deriv(F:R):plane (pderiv 1 F)=(plane F).derivative:=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw[pderiv_C,map_zero]
  change 0=(plane (algebraMap Ω R c)).derivative
  rw[plane.commutes]
  exact Polynomial.derivative_C.symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
   map_mul,Polynomial.derivative_mul]
  have hh:plane (pderiv 1 (MvPolynomial.X i))=(plane (MvPolynomial.X i)).derivative:=by
   fin_cases i<;>simp[pderiv_X,plane_X]
  rw[hh];ring
theorem deriv_free(hw:degreeOf 2 F=0)(i:Fin 5):degreeOf 2 (pderiv i F)=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro e he
 have h:=degreeOf_le_iff.mp hw.le _ (support_partial he)
 simp only[Finsupp.add_apply] at h
 omega
def basePoint(z:Fin 5→Ω):Fin 3→Ω:= ![z 0,z 3,z 4]
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{t u w w':L}
theorem row_free(χ:Scalar →ₐ[Ω] L)(u w w':L)(hw:degreeOf 2 F=0):
  aeval (row χ u w) F=aeval (row χ u w') F:=by
 let f:=aeval (R:=Ω) (row χ u w)
 let g:=aeval (R:=Ω) (row χ u w')
 apply MvPolynomial.hom_congr_vars (f₁:=f.toRingHom) (f₂:=g.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(f.commutes c).trans (g.commutes c).symm
 intro i hi _
 change aeval (R:=Ω) (row χ u w) (MvPolynomial.X i) =
  aeval (R:=Ω) (row χ u w') (MvPolynomial.X i)
 rw[aeval_X,aeval_X]
 fin_cases i<;>first | rfl | exact(mem_vars_iff_degreeOf_ne_zero.mp hi hw).elim
theorem approx_row(h:Chart χ V t (basePoint z))
  (hu:Near V t u (algebraMap Ω L (z 1)))(hw:Near V t w (algebraMap Ω L (z 2))):
  Approx V t (row χ u w) z:=by
 refine⟨h.base,h.positive,?_⟩
 intro i
 fin_cases i
 · exact h.near 0
 · exact hu
 · exact hw
 · exact h.near 1
 exact h.near 2
theorem plane_visit(hw:degreeOf 2 F=0)(hz:aeval z F=0)
  (hd:aeval z (pderiv 1 F)≠0)(h:Chart χ V t (basePoint z)):
  Multiple V t ((Polynomial.map χ.toRingHom (plane F)).eval (algebraMap Ω L (z 1))) ∧
  Live V ((Polynomial.map χ.toRingHom (plane F)).derivative.eval (algebraMap Ω L (z 1))):=by
 have hp:=approx_row (u:=algebraMap Ω L (z 1)) (w:=algebraMap Ω L (z 2)) h
  (by rw[Near,sub_self];exact .zero _ _) (by rw[Near,sub_self];exact .zero _ _)
 rw[plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) hw,Polynomial.derivative_map,←plane_deriv,
  plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) (deriv_free hw 1)]
 exact⟨hp.low hz,hp.live hd⟩
end Iris71.Geo.Radial
end
namespace Iris71.Gauss
/- IrisRadialShift -/
section
open Polynomial Finset
open scoped Classical Polynomial
variable{R S:Type} [CommRing R][CommRing S]{D N:R}
variable{P:Polynomial R}{k:ℕ}
def shift(k:ℕ)(D N:R)(P:Polynomial R):=
 ∑i∈range (k+1),C (P.coeff i*D^(k-i))*(Polynomial.X-C N)^i
theorem shift_comp(D N:R)(h:P.natDegree≤k):
  (shift k D N P).comp (C D*Polynomial.X+C N)=C (D^k)*P:=by
 rw[shift,Polynomial.sum_comp]
 conv_rhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw[mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
  mul_pow,←C_pow,←mul_assoc,←C_mul,mul_assoc,←pow_add,
  Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm (P.coeff i),
  map_mul,mul_assoc]
theorem shift_eval(D N u:R)(h:P.natDegree≤k):
  (shift k D N P).eval (D*u+N)=D^k*P.eval u:=by
 have hh:=congrArg (Polynomial.eval u) (shift_comp D N h)
 rwa[eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_mul,eval_C] at hh
theorem shift_map(f:R →+* S)(D N:R)(k:ℕ)(P:Polynomial R):
  (shift k D N P).map f=shift k (f D) (f N) (P.map f):=by
 simp only[shift,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_sub,Polynomial.map_X,coeff_map,_root_.map_mul,_root_.map_pow]
variable{K:Type} [Field K]{b u d:K}{f g:Polynomial K}{j:ℕ}
theorem shift_factor(hd:d≠0)(hu:d*u= -b)(hf:f=(Polynomial.X-C u)^j*g)
  (hk:f.natDegree≤k):
  shift k d b f =
   Polynomial.X^j*(C (d^k*d⁻¹^j)*g.comp (C d⁻¹*Polynomial.X+C u)):=by
 let t:Polynomial K:=C d⁻¹*Polynomial.X+C u
 have ht:(C d*Polynomial.X+C b).comp t=Polynomial.X:=by
  rw[add_comp,mul_comp,C_comp,X_comp,C_comp]
  unfold t
  rw[mul_add,←mul_assoc,←C_mul,mul_inv_cancel₀ hd,map_one,one_mul,←C_mul,
   hu,map_neg,add_assoc,neg_add_cancel,add_zero]
 have hs:=congrArg (fun P:Polynomial K=>P.comp t) (shift_comp d b hk)
 simp only[comp_assoc,ht,comp_X] at hs
 rw[hs,hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
 unfold t
 rw[add_sub_cancel_right,mul_pow,←C_pow,map_mul]
 ring
end
/- IrisRadialDerive -/
section
open Finset
open scoped Classical
variable{k A L:Type} [CommRing k][CommRing A][CommRing L][Algebra k A]
variable{δ:Derivation k A A}{F J a:A}{j i:ℕ}{φ:A →+* L}
def repeatD(δ:Derivation k A A):ℕ→(A →ₗ[k] A)
 | 0=>LinearMap.id
 | j+1=>(repeatD δ j).comp δ.toLinearMap
theorem repeatD_succ(δ:Derivation k A A)(j:ℕ)(a:A):
  repeatD δ (j+1) a=repeatD δ j (δ a):=by rfl
theorem repeatD_dvd(h:δ F=0)(ha:F∣a)(j:ℕ):F∣repeatD δ j a:=by
 induction j generalizing a with
 | zero=>exact ha
 | succ j ih=>
  rw[repeatD_succ]
  apply ih
  obtain⟨b,rfl⟩:=ha
  rw[Derivation.leibniz,h,smul_eq_mul,smul_zero,add_zero]
  exact dvd_mul_right _ _
theorem repeatD_equal(δ:Derivation k A A)(h:φ J=0)(a:A)(j:ℕ):
  φ (repeatD δ j (a*J^j))=φ a*(j.factorial:L)*(φ (δ J))^j:=by
 induction j generalizing a with
 | zero=>simp[repeatD]
 | succ j ih=>
  have e:δ (a*J^(j+1))=(a*((j+1:ℕ):A)*δ J+J*δ a)*J^j:=by
   rw[Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,nsmul_eq_mul,pow_succ]
   ring
  rw[repeatD_succ,e,ih,map_add,map_mul,map_mul,map_mul,map_natCast,h,zero_mul,
   add_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring
theorem repeatD_high(δ:Derivation k A A)(h:φ J=0)(a:A)(hl:j< i):
  φ (repeatD δ j (a*J^i))=0:=by
 rw[show a*J^i=a*J^(i-j)*J^j by rw[mul_assoc,←pow_add,Nat.sub_add_cancel hl.le],
  repeatD_equal δ h,map_mul,map_pow,h,zero_pow (by omega:i-j≠0),mul_zero,zero_mul,zero_mul]
theorem repeatD_shift(h:φ J=0)(hf:φ F=0)(hd:δ F=0)
  {P:Polynomial A}(hl:∀i<j,F∣P.coeff i):
  φ (repeatD δ j (P.eval J))=φ (P.coeff j)*(j.factorial:L)*(φ (δ J))^j:=by
 rw[Polynomial.eval_eq_sum_range' (by omega:P.natDegree<P.natDegree+j+1),
  map_sum,map_sum,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
 · exact repeatD_equal δ h _ _
 intro i _ hi
 rcases lt_or_gt_of_ne hi with hm|hm
 · have hh:=map_dvd φ (repeatD_dvd hd (dvd_mul_of_dvd_left (hl i hm) (J^i)) j)
   rwa[hf,zero_dvd_iff] at hh
 exact repeatD_high δ h _ hm
end
end Iris71.Gauss
namespace Iris71.Geo.Radial
section
open Gauss MvPolynomial
open scoped Classical
/- IrisRadialTangent -/
section
variable{D N F Q J:R}{k i j:ℕ}
theorem shift_lead{K:Type} [Field K]{b u d:K}
  {f g:Polynomial K}(hd:d≠0)(hu:d*u= -b)
  (hf:f=(Polynomial.X-Polynomial.C u)^j*g)
  (hk:f.natDegree≤k)(hj:j≤k):
  (∀i<j,(shift k d b f).coeff i=0) ∧
  (shift k d b f).coeff j=d^(k-j)*g.eval u:=by
 rw[shift_factor hd hu hf hk]
 constructor
 · intro i hi
   rw[Polynomial.coeff_X_pow_mul',ite_eq_right hi.not_ge]
 rw[Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
  Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_zero,
  zero_add,Polynomial.eval_C,inv_pow,←pow_sub₀ _ hd hj]
def eraseW:R →+* R:=(Polynomial.evalRingHom 0).comp (unpack 2).toRingHom
theorem eraseW_free(hw:degreeOf 2 F=0):eraseW F=F:=by
 change (unpack 2 F).eval 0=_
 rw[unpack_free hw,Polynomial.eval_C]
theorem erased(F:R):degreeOf 2 (eraseW F)=0:=by
 change degreeOf 2 ((unpack 2 F).eval 0)=0
 rw[←Polynomial.coeff_zero_eq_eval_zero,unpack_clean]
theorem shift_free(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)
  (k:ℕ)(Q:R)(i:ℕ):degreeOf 2 ((shift k D N (unpack 2 Q)).coeff i)=0:=by
 have hm:(unpack 2 Q).map eraseW=unpack 2 Q:=by
  ext j
  rw[Polynomial.coeff_map,eraseW_free (unpack_clean ..)]
 have he:=erased ((shift k D N (unpack 2 Q)).coeff i)
 rwa[←Polynomial.coeff_map,shift_map,hm,eraseW_free hd,eraseW_free hn] at he
def tangent(F:R):Derivation Ω R R:=
 pderiv 3 F•pderiv 4-pderiv 4 F•pderiv 3
theorem tangent_apply(F Q:R):
  tangent F Q=pderiv 3 F*pderiv 4 Q-pderiv 4 F*pderiv 3 Q:=by
 simp only[tangent,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
theorem tangent_self(F:R):tangent F F=0:=by rw[tangent_apply,mul_comm,sub_self]
def graphPoint(F:R)(u:Root F):R →+* Root F:=
 (Polynomial.evalRingHom u).comp (vertical F)
theorem graph_free(u:Root F)(hw:degreeOf 2 Q=0):graphPoint F u Q=residue F Q:=by
 change (vertical F Q).eval u=_
 rw[vertical_free _ hw,Polynomial.eval_C]
theorem graph_self(u:Root F)(hw:degreeOf 2 F=0):graphPoint F u F=0:=by
 rw[graph_free _ hw]
 exact AdjoinRoot.mk_self
theorem graph_vanish{u:Root F}(hd:degreeOf 2 D=0)(hn:degreeOf 2 N=0)
  (hu:residue F D*u= -residue F N)(he:J=D*MvPolynomial.X 2+N):
  graphPoint F u J=0:=by
 have hw:graphPoint F u (MvPolynomial.X 2)=u:=by
  change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval u=_
  rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
 rw[he,map_add,map_mul,graph_free _ hd,graph_free _ hn,hw,hu,neg_add_cancel]
end
/- IrisRadialLeading -/
section
variable{D N F Q J:R}{k i j:ℕ}{G:Root F}{Q':Polynomial (Root F)}
structure Law(F J N D:R) (G:Root F):Prop where
 prime:Prime F
 free:degreeOf 2 F=0
 shift:J=D*MvPolynomial.X 2+N
 top_free:degreeOf 2 N=0
 bottom_free:degreeOf 2 D=0
 bottom_ne:residue F D≠0
 balance:Balance F N D (planeX F) (planeY F) (planeA F) (planeB F) G
theorem Law.irred(p:Law F J N D G):Irreducible (plane F):=
 (plane_prime p.prime p.free p.balance.positive).irreducible
theorem Law.at_zero(p:Law F J N D G):graphPoint F G J=0:=
 graph_vanish p.bottom_free p.top_free p.balance.equation p.shift
theorem Law.leading(p:Law F J N D G)(hk:degreeOf 2 Q≤k)
  (hf:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')(hj:j≤k):
  graphPoint F G (repeatD (tangent F) j (D^k*Q)) =
  residue F D^(k-j)*Q'.eval G*(j.factorial:Root F)*(graphPoint F G (tangent F J))^j:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 let P:=Gauss.shift k D N (unpack 2 Q)
 have hn:=(unpack_degree 2 Q).trans hk
 have hv:(vertical F Q).natDegree≤k:=Polynomial.natDegree_map_le.trans hn
 have hh:=shift_lead p.bottom_ne p.balance.equation hf hv hj
 have he (i:ℕ):residue F (P.coeff i) =
   (Gauss.shift k (residue F D) (residue F N) (vertical F Q)).coeff i:=by
  rw[←Polynomial.coeff_map]
  unfold P
  rw[shift_map];rfl
 have hl (i:ℕ) (hi:i<j):F∣P.coeff i:=by
  apply residue_dvd p.prime p.free p.balance.positive (shift_free p.bottom_free p.top_free ..)
  rw[he,hh.1 i hi]
 have hp:P.eval J=D^k*Q:=by
  rw[p.shift,shift_eval _ _ _ hn,unpack_at]
 rw[←hp,repeatD_shift p.at_zero (graph_self _ p.free) (tangent_self F) hl,
  graph_free _ (shift_free p.bottom_free p.top_free ..),he,hh.2]
end
/- IrisRadialLift -/
section
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
structure Regular(F J D:R) (z:Fin 5→Ω):Prop where
 first:aeval z F=0
 second:aeval z J=0
 active:aeval z D≠0
 slope:aeval z (pderiv 1 F)≠0
 det:aeval z (tangent F J)≠0
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}
variable{V:ValuationSubring L}{t:L}{τ:Root F →ₐ[Ω] L}
theorem graph_X(G:Root F):graphPoint F G (MvPolynomial.X 2)=G:=by
 change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval G=_
 rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
theorem graph_eval(G:Root F)(ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)(Q:R):
  τ (graphPoint F G Q)=aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) Q:=by
 have he (f:R) (hw:degreeOf 2 f=0):
   τ (graphPoint F G f)=aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) f:=by
  rw[graph_free _ hw,residue_eval χ τ ht,row_free _ _ _ _ hw]
 induction Q using MvPolynomial.induction_on with
 | C c=>exact he _ (degreeOf_C ..)
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,hf]
  by_cases hi:i=2
  · subst i;rw[graph_X,aeval_X];rfl
  rw[he _ (degreeOf_X_of_ne (Ne.symm hi))]
theorem Law.branch(p:Law F J N D G)(hz:Regular F J D z)(h:Chart χ V t (basePoint z))
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hn:Near V t (τ (AdjoinRoot.root (plane F))) (algebraMap Ω L (z 1))):
  Approx V t (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) z:=by
 let u:=τ (AdjoinRoot.root (plane F))
 let w:=algebraMap Ω L (z 2)
 have h':Approx V t (row χ u w) z:=approx_row h hn
  (by rw[show w=algebraMap Ω L (z 2) from rfl,Near,sub_self];exact .zero _ _)
 have hj:=h'.low hz.second
 have he:aeval (row χ u (τ G)) J=0:=(graph_eval G ht J).symm.trans
  (by rw[p.at_zero,map_zero])
 rw[p.shift,map_add,map_mul,aeval_X] at hj he
 rw[row_free _ _ _ w p.bottom_free,row_free _ _ _ w p.top_free] at he
 change aeval (row χ u w) D*τ G+aeval (row χ u w) N=0 at he
 change Multiple V t (aeval (row χ u w) D*w+aeval (row χ u w) N) at hj
 apply approx_row h hn
 apply(h'.live hz.active).cancel
 rw[mul_sub,eq_neg_of_add_eq_zero_left he,show -(aeval (row χ u w) N) -
  aeval (row χ u w) D*w=0-(aeval (row χ u w) D*w+aeval (row χ u w) N) by ring]
 exact(Multiple.zero _ _).minus hj
end
end
/- IrisRadialVisit -/
section
open Gauss MvPolynomial Koala73.Geometry
open scoped Classical
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
variable{Q':Polynomial (Root F)}{j k m:ℕ}
theorem Law.visit(p:Law F J N D G)(hz:Regular F J D z)
  (hk:degreeOf 2 Q≤k)(hf:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')
  (hj:j≤k)(hfact:(j.factorial:Ω)≠0)
  (hw:repeatD (tangent F) j (D^k*Q)∈thick z m)(r:ℕ):
  Visit (plane F) (residue F D^r*Q'.eval G) (basePoint z) (z 1) m:=by
 intro L _ _ χ V t h
 obtain⟨h₁,h₂⟩:=plane_visit p.free hz.first hz.slope h
 refine⟨h₁,h₂,?_⟩
 intro τ ht hn
 have hb:=p.branch hz h ht hn
 have hc:=hb.order hw
 have hd:=hb.live hz.active
 have hd':=(hb.eval D).bound hb.positive (hb.base _)
 have hj':=hb.live hz.det
 rw[←graph_eval G ht,p.leading hk hf hj,map_mul,map_mul,map_mul,map_pow,map_pow,
  map_natCast] at hc
 rw[←graph_eval G ht,graph_free _ p.bottom_free] at hd hd'
 rw[←graph_eval G ht] at hj'
 have hl:Live V (j.factorial:L):=by
  rw[←map_natCast (algebraMap Ω L)];exact live_base h.base hfact
 rw[map_mul,map_pow]
 apply Multiple.left _ (pow_mem hd' _)
 apply((hd.pow (k-j)).mul (hl.mul (hj'.pow j))).cancel
 convert hc using 1
 ring
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
/- IrisRadialLoad -/
section
variable{D F Q J:R}{z:Fin 5→Ω}
variable{i j k m u s n:ℕ}
local notation "ordW" => WOrd (loadWeights u s) z
theorem Regular.lowest(hz:Regular F J D z)(hf:F≠0)(u s:ℕ):
  Atlas71.Multi.lowest (loadWeights u s) (around z F)≤ s:=by
 by_contra! hh
 have h:WOrd (loadWeights u s) z F (s+1):=(WOrd.iff_lowest hf).mpr hh
 have he (a:Fin 5) (ha:loadWeights u s a=s):aeval z (pderiv a F)=0:=
  (h.partial a).vanish (by rw[ha];omega)
 apply hz.det
 rw[tangent_apply,map_sub,map_mul,map_mul,he 3 rfl,he 4 rfl,zero_mul,zero_mul,sub_zero]
theorem Regular.remove(hz:Regular F J D z)(hf:F≠0)(h:ordW (F*Q) n):
  ordW Q (n-s):=by
 by_cases hq:Q=0
 · subst Q;exact WOrd.zero _ _ _
 rw[WOrd.iff_lowest (mul_ne_zero hf hq),map_mul,
  Atlas71.Multi.lowest_mul _ ((map_ne_zero_iff _ (around_injective z)).mpr hf)
   ((map_ne_zero_iff _ (around_injective z)).mpr hq)] at h
 rw[WOrd.iff_lowest hq]
 have:=hz.lowest hf u s
 omega
theorem Regular.remove_pow(hz:Regular F J D z)(hf:F≠0)(h:ordW (F^i*Q) n):
  ordW Q (n-s*i):=by
 induction i generalizing n with
 | zero=>simpa using h
 | succ i ih=>
  rw[pow_succ',mul_assoc] at h
  exact(ih (hz.remove hf h)).lower (by rw[Nat.mul_succ];omega)
theorem order_left(A:R)(h:ordW Q n):ordW (A*Q) n:=
 (WOrd.mul (f:=A) (t:=0) (fun _ _=>Nat.zero_le _) h).lower (by omega)
theorem order_tangent(F:R)(h:ordW Q n):ordW (tangent F Q) (n-s):=by
 rw[tangent_apply,sub_eq_add_neg,←neg_mul]
 exact(order_left _ (h.partial 4)).add (order_left _ (h.partial 3))
theorem order_repeat(F:R)(h:ordW Q n)(j:ℕ):
  ordW (repeatD (tangent F) j Q) (n-s*j):=by
 induction j generalizing n Q with
 | zero=>simpa[repeatD] using h
 | succ j ih=>
  rw[repeatD_succ]
  exact(ih (order_tangent F h)).lower (by rw[Nat.mul_succ];omega)
theorem load_degree(hu:s≤u)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (loadWeights u s) d≤u*Finsupp.degree d:=by
 rw[weight_formula]
 have hh:Finsupp.degree d=headSize d+tailSize d:=by
  simp[Finsupp.degree_eq_sum,Fin.sum_univ_five,headSize,tailSize,add_assoc]
 rw[hh,mul_add]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
theorem load_order(hu:s≤u)(h:ordW Q n)(hm:u*(m-1)<n):
  Q∈thick z m:=by
 rw[in_thick]
 intro d hd
 by_contra he
 have hl:=(h d (mem_support_iff.mpr he)).trans (load_degree hu d)
 exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ (by omega)))
theorem Regular.order(hz:Regular F J D z)(hf:F≠0)(hu:s≤u)
  (h:ordW (F^i*Q) n)(hm:s*(i+j)+u*(m-1)<n)(k:ℕ):
  repeatD (tangent F) j (D^k*Q)∈thick z m:=by
 apply load_order hu (order_repeat F (order_left _ (hz.remove_pow hf h)) j)
 rw[Nat.mul_add] at hm
 omega
end
/- IrisRadialSweep -/
section
variable{D N F Q J:R}{G:Root F}
variable{i j k m n s u A B d w:ℕ}
def amount(w j:ℕ):=w/2-2*j
def limits(x y a b d w A B j:ℕ):=
 widths x y a b (d-j+(x-1)*amount w j) (w-2*j+(y-1)*amount w j)
  (A+a*amount w j) (B+b*amount w j)
theorem factorial_ne(hj:j<p7000):(j.factorial:Ω)≠0:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  exact mul_ne_zero (Flow.nat_ne (Nat.succ_pos _) hj) (ih (Nat.lt_of_succ_lt hj))
theorem normal_coeff{K:Type} [Field K]{f:Polynomial K}{v:K}(hn:f≠0)
  (hk:f.natDegree≤k)(hj:f.rootMultiplicity v=j):
  ∃g:Polynomial K,f=(Polynomial.X-Polynomial.C v)^j*g ∧
   g.eval v≠0∧j+g.natDegree≤k:=by
 subst j
 obtain⟨g,hg,hn'⟩:=f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn v
 refine⟨g,hg,fun h=>hn' (Polynomial.dvd_iff_isRoot.mpr h),?_⟩
 have he:=hn
 rw[hg] at he
 conv at hk=>lhs;rw[hg,Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
  Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 exact hk
theorem Law.sweep(p:Law F J N D G)(h:Dims Q d w A B)(hn:¬F∣Q)
  (hsmall:w/2<p7000)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤limits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j l) ∧
   ∀z,Regular F J D z→ WOrd (loadWeights u s) z (F^i*Q) n →
    f∈thick (basePoint z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hv:vertical F Q≠0:=fun h=>hn (vertical_dvd p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=normal_coeff hv hk hj
 have hr:=p.balance.cap h hq (by omega) (by omega)
  (show q.natDegree≤j+amount w j by unfold amount;omega)
 have hc:=sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ p.irred
  (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
  (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end
end
/- IrisRadialCollapse -/
section
open MvPolynomial Koala73.Geometry Flow
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
variable{p m:ℕ}{f:MvPolynomial (Fin 3) Ω}{z:Fin 5→Ω}
def baseSlots:Fin 3→Fin 5:= ![0,3,4]
theorem base_inj:Function.Injective baseSlots:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
def collapse(p:ℕ):V₃ →ₐ[Ω] V₂:=
 aeval ![MvPolynomial.X 1,MvPolynomial.X 0,MvPolynomial.X 0^p]
theorem collapse_commute(p:ℕ)(f:V₃):
  rename scalarSlots (collapse p f)=put Ω p (rename baseSlots f):=by
 have he:(rename (R:=Ω) scalarSlots).comp (collapse p) =
   (put Ω p).comp (rename baseSlots):=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.comp_apply,collapse,aeval_X,rename_X,put_X]
  fin_cases i<;>simp[baseSlots,scalarSlots]
 exact DFunLike.congr_fun he f
theorem collapse_bounds(hf:f≠0)(ha:degreeOf 1 f<p):
  collapse p f≠0∧degreeOf 0 (collapse p f)≤degreeOf 1 f+p*degreeOf 2 f ∧
   degreeOf 1 (collapse p f)≤degreeOf 0 f:=by
 have h₀:=degreeOf_rename_of_injective (p:=f) base_inj 0
 have h₁:=degreeOf_rename_of_injective (p:=f) base_inj 1
 have h₂:=degreeOf_rename_of_injective (p:=f) base_inj 2
 have hn:=(map_ne_zero_iff _ (rename_injective _ base_inj)).mpr hf
 refine⟨?_,?_,?_⟩
 · intro hh
   exact put_ne hn (h₁.trans_lt ha) ((collapse_commute p f).symm.trans (by rw[hh,map_zero]))
 · rw[←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₁,←h₂]
   exact put_height _ _
 rw[←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₀]
 exact put_degree (by decide:scalarSlots 1<3) _ _
theorem collapse_eval(h:z 4=z 3^p)(f:V₃):
  aeval ![z 3,z 0] (collapse p f)=aeval (basePoint z) f:=by
 have he:(aeval (R:=Ω) ![z 3,z 0]).comp (collapse p)=aeval (basePoint z):=by
  ext i:1
  rw[AlgHom.comp_apply,collapse,aeval_X,aeval_X]
  fin_cases i<;>simp[basePoint,h]
 exact DFunLike.congr_fun he f
theorem collapse_order(h:z 4=z 3^p)(hf:f∈thick (basePoint z) m):
  collapse p f∈thick ![z 3,z 0] m:=by
 have h₁:(thick (basePoint z) 1).map (collapse p)≤thick ![z 3,z 0] 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro g hg
  rw[Ideal.mem_comap,thick_one,collapse_eval h]
  exact thick_one.mp hg
 have h₂:(thick (basePoint z) m).map (collapse p)≤thick ![z 3,z 0] m:=by
  rw[thick_eq_pow,thick_eq_pow ![z 3,z 0],Ideal.map_pow]
  exact Ideal.pow_right_mono (n:=m) h₁
 exact h₂ (Ideal.mem_map_of_mem _ hf)
end
end Iris71.Geo.Radial
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{V:ValuationSubring K}
/- IrisGaussCompar -/
section
variable{a u x y t:K}{g:Polynomial K}{m i:ℕ}
variable{ι:Type}{s:Finset ι}{p q:ι→K}
theorem Near.pow(h:Near V t u x)(hu:u∈V)(hx:x∈V)(i:ℕ):
  Near V t (u^i) (x^i):=by
 induction i with
 | zero=>rw[pow_zero,pow_zero,Near,sub_self];exact .zero _ _
 | succ i ih=>
  rw[pow_succ,pow_succ]
  exact ih.mul h (pow_mem hx _) hu
theorem Near.scale(h:Near V t u x)(ha:a∈V):Near V t (a*u) (a*x):=by
 rw[Near,←mul_sub]
 exact Multiple.left h ha
theorem Near.total(h:∀i∈s,Near V t (p i) (q i)):
  Near V t (∑i∈s,p i) (∑i∈s,q i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty,Near,sub_self];exact .zero _ _
 | insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem Near.product(h:∀i∈s,Near V t (p i) (q i))(hp:∀i∈s,p i∈V)
  (hq:∀i∈s,q i∈V):
  Near V t (∏i∈s,p i) (∏i∈s,q i):=by
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,Near,sub_self];exact .zero _ _
 | insert i s hi ih=>
  rw[prod_insert hi,prod_insert hi]
  have hh:=ih (fun j hj=>h j (mem_insert_of_mem hj))
   (fun j hj=>hp j (mem_insert_of_mem hj)) (fun j hj=>hq j (mem_insert_of_mem hj))
  exact(h i (mem_insert_self ..)).mul hh (hq i (mem_insert_self ..))
   (prod_mem fun j hj=>hp j (mem_insert_of_mem hj))
theorem Normal.compare(h:Normal V u a)(hx:x∈V)(hg:Within V g)
  (hm:g.natDegree≤ m):
  Near V ((linear u a).eval x) (a^m*g.eval u) (a^m*g.eval x):=by
 have hn:Near V ((linear u a).eval x) (a*u) (a*x):=by
  refine⟨-1,neg_mem V.one_mem,?_⟩
  rw[linear,eval_sub,eval_mul,eval_C,eval_X,eval_C];ring
 rw[eval_eq_sum_range (p:=g) u,eval_eq_sum_range (p:=g) x,mul_sum,mul_sum]
 apply Near.total
 intro i hi
 have hl:i≤ m:=(Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hm
 have he (v:K):a^m*(g.coeff i*v^i)=a^(m-i)*g.coeff i*(a*v)^i:=by
  rw[mul_pow]
  conv_lhs=>rw[←Nat.sub_add_cancel hl,pow_add]
  ring
 rw[he,he]
 exact(hn.pow h.slot (mul_mem h.scale hx) i).scale (mul_mem (pow_mem h.scale _) (hg i))
theorem Normal.congruent(h:Normal V u a)(hx:x∈V)(hg:Within V g)
  (hm:g.natDegree≤ m)(he:Multiple V t (g.eval x)):
  ∃c∈V,Near V t (a^m*g.eval u) ((linear u a).eval x*c):=by
 obtain⟨c,hc,hc'⟩:=h.compare hx hg hm
 refine⟨c,hc,?_⟩
 rw[Near,←hc',sub_sub_cancel]
 exact he.left (pow_mem h.scale _)
end
/- IrisGaussMeet -/
section
variable{b x t:K}{f g:Polynomial K}{m:ℕ}
variable{ι:Type}{s:Finset ι}{p:ι→K}
theorem norm_meet(hf:f=C b * ∏i∈s,(Polynomial.X-C (p i)))
  (hw:Within V f)(hg:Within V g)(hd:g.natDegree≤ m)(hm:0< m)
  (hx:x∈V)(he:Multiple V t (f.eval x))(he':Multiple V t (g.eval x)):
  Multiple V t (b^m*(∏i∈s,g.eval (p i))):=by
 choose q hq using fun i=>normal_exists V (p i)
 have h:∀i∈s,Normal V (p i) (q i):=fun i _=>hq i
 choose c hc hn using fun i=>(hq i).congruent hx hg hd he'
 have hp:=Near.product (s:=s) (fun i _=>hn i)
  (fun i _=>(hq i).evaluate hg hd)
  (fun i _=>mul_mem ((Within.linear (hq i)).value hx) (hc i))
 let r:=b / ∏i∈s,q i
 have hr:r∈V:=Normal.scalar h hf hw
 rw[normalized_total (H:=fun i=>g.eval (p i)) h]
 have hl:=hp.scale (pow_mem hr m)
 rw[Near,prod_mul_distrib (f:=fun i=>(linear (p i) (q i)).eval x)] at hl
 rw[product_normal h hf,eval_mul,eval_prod,eval_C] at he
 have he₁:=(he.right (pow_mem hr (m-1))).right (prod_mem (fun i (_:i∈s)=>hc i))
 have e:r^m*((∏i∈s,(linear (p i) (q i)).eval x) * ∏i∈s,c i) =
   (∏i∈s,(linear (p i) (q i)).eval x)*r*r^(m-1) * ∏i∈s,c i:=by
  rw[show r^m=r^(m-1)*r by rw[←pow_succ,Nat.sub_add_cancel hm]]
  ring
 rw[e] at hl
 simpa only[r,sub_add_cancel] using hl.sum he₁
end
end Iris71.Gauss
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialMeet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
section
open MvPolynomial Koala73.Geometry Gauss
open scoped Classical
variable{F E:R}{z:Fin 5→Ω}{m d a b:ℕ}
theorem meet_order(hf:F≠0)(hw:degreeOf 2 F=0)(he:degreeOf 2 E=0)
  (hz:aeval z F=0)(hz':aeval z E=0)
  (hm:0< m)(hE:planeY E≤ m)(hy:0<planeY F):
  Order (sweep (plane F) (residue F E) m) (basePoint z) 1:=by
 intro L _ _ _ χ V hc t ht hn
 have h:Chart χ V t (basePoint z):=⟨hc,ht,hn⟩
 have hs:Scale χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.near i).bound ht (hc _)
 let u:=algebraMap Ω L (z 1)
 let w:=algebraMap Ω L (z 2)
 have hp:Approx V t (row χ u w) z:=approx_row h
  (by rw[show u=_ from rfl];exact(show Near V t u u by rw[Near,sub_self];exact .zero _ _))
  (show Near V t w w by rw[Near,sub_self];exact .zero _ _)
 have hw₀ (Q:R) (hq:degreeOf 2 Q=0):Within V ((plane Q).map χ.toRingHom):=by
  have hh:=plane_cap hq L χ V 1 hs
  rwa[cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hh
 have hm₀ (Q:R) (hq:degreeOf 2 Q=0) (hu:aeval z Q=0):
   Multiple V t (((plane Q).map χ.toRingHom).eval u):=by
  rw[plane_eval,row_free _ _ _ w hq];exact hp.low hu
 have hnz:plane F≠0:=by
  intro he'
  rw[←plane_degree hw,he',Polynomial.natDegree_zero] at hy
  exact Nat.lt_irrefl 0 hy
 obtain⟨τ,hτ,h₁,h₂⟩:=normOf_factor hnz χ
 have h₃ (i:Fin (plane F).natDegree):τ i (residue F E) =
   ((plane E).map χ.toRingHom).eval (τ i (AdjoinRoot.root (plane F))):=
  (residue_eval χ _ (hτ i) E).trans (plane_eval ..).symm
 rw[sweep,map_mul,map_pow,h₂,pow_one]
 simp only[h₃]
 exact norm_meet h₁ (hw₀ F hw) (hw₀ E he) (Polynomial.natDegree_map_le.trans
  ((plane_degree he).le.trans hE)) hm (hc _) (hm₀ F hw hz) (hm₀ E he hz')
theorem meet_polynomial(hp:Prime F)(hw:degreeOf 2 F=0)(hy:0<planeY F)
  (hx:planeY F≤planeX F)(he:degreeOf 2 E=0)(hn:¬F∣E)
  (h:Dims E d m a b)(hm:0< m):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤widths (planeX F) (planeY F) (planeA F) (planeB F) d m a b l) ∧
   ∀z,aeval z F=0→aeval z E=0→f∈thick (basePoint z) 1:=by
 have hi:=(plane_prime hp hw hy).irreducible
 have hr:residue F E≠0:=fun h=>hn (residue_dvd hp hw hy he h)
 have hu:RootCap (plane F) (residue F E) a b d m:=
  fun _ _ _ _ _ _ hc _ ht _ hq=>h.atRoot hc ht hq
 have hc:=sweep_bound hi.ne_zero (plane_degree hw) hx (plane_cap hw) hu
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ hi hr)
 refine⟨f,hf,hd,fun _ hz hz'=>ho _ _ (meet_order hp.ne_zero hw he hz hz' hm ?_ hy)⟩
 exact degreeOf_le_iff.mpr fun e he=>(Nat.le_add_right _ _).trans (h e he).2.1
end
section
open MvPolynomial Flow Ruling
open scoped Classical
/- IrisRadialDet -/
section
variable{P:Ideal R}{F g b:R}{H:Raw}
theorem tangent_swap(h:tangent b g∈P):tangent g b∈P:=by
 rw[tangent_apply] at h ⊢
 rw[mul_comm (pderiv 3 g),mul_comm (pderiv 4 g),←neg_sub]
 exact P.neg_mem h
theorem stable(p:InGraph P F H)(hg:g∈P)(hf:tangent b F∈P)
  (hj:tangent b (includeRaw (move H))∈P):tangent b g∈P:=by
 obtain⟨n,A,B,he⟩:=p.graph.eliminate hg
 have h₀:tangent b (includeRaw H)∈P:=by
  obtain⟨c,_,hc⟩:=p.lift.proportional p.proportional
  rw[hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
   show tangent b (C c)=0 by rw[tangent_apply,pderiv_C,pderiv_C,mul_zero,mul_zero,sub_zero],
   mul_zero,add_zero]
  exact P.mul_mem_left _ hf
 have hm:tangent b (g*includeRaw (Flow.slope H^n))∈P:=by
  rw[he,map_add,Derivation.leibniz,Derivation.leibniz]
  simp only[smul_eq_mul]
  exact P.add_mem (P.add_mem (P.mul_mem_left _ hj) (P.mul_mem_right _ p.graph.law))
   (P.add_mem (P.mul_mem_left _ h₀) (P.mul_mem_right _ p.graph.main))
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_pow] at hm
 have h₁:=(P.add_mem_iff_right (P.mul_mem_right _ hg)).mp hm
 exact(p.graph.prime.mem_or_mem h₁).resolve_left fun h=>
  p.graph.live (p.graph.prime.mem_of_pow_mem n h)
theorem axis_det(h:TwoLight P)(p:InGraph P F H):
  tangent F (includeRaw (move H))∉P:=by
 intro he
 obtain⟨g,hg,b,hb,hne⟩:=h
 apply hne
 rw[←tangent_apply]
 apply stable p hb
 · apply tangent_swap
   exact stable p hg (by rw[tangent_self];exact P.zero_mem) he
 apply tangent_swap
 exact stable p hg (tangent_swap he) (by rw[tangent_self];exact P.zero_mem)
end
/- IrisRadialLaw -/
section
variable{P:Ideal R}{F J N D:R}{H:Raw}{d:ℕ}{z:Fin 5→Ω}
def topH(H:Raw):=includeRaw (drift H)
def botH(H:Raw):=includeRaw (Flow.slope H)
def jetH(H:Raw):=includeRaw (move H)
theorem graph_shift(H:Raw):jetH H=botH H*MvPolynomial.X 2+topH H:=by
 rw[jetH,move,map_add,map_mul,show includeRaw (MvPolynomial.X 2)=MvPolynomial.X 2 from map_X ..,
  add_comm,mul_comm];rfl
theorem graph_bottom(p:InGraph P F H)(hw:degreeOf 2 F=0):
  Dims (botH H) (planeX F-1) (planeY F-1) (planeA F) (planeB F):=by
 have h:=dims_raw (p.lift.fits hw).vertical
 intro e he
 rw[botH,Flow.slope,two_mul,map_add] at he
 exact h e ((Finset.mem_union.mp (support_add he)).elim id id)
theorem active_slope(p:InGraph P F H)(h:aeval z (botH H)≠0):
  aeval z (pderiv 1 F)≠0:=by
 obtain⟨c,_,hc⟩:=p.lift.proportional p.proportional
 have he:botH H=2*pderiv 1 (includeRaw H):=by
  rw[botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
 intro hz
 apply h
 rw[he,hc,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,map_mul,hz,mul_zero,mul_zero]
theorem make_law(q:PlaneLaw P F d)(p:InGraph P F H)(hy:0<planeY F):
  ∃G,Law F (jetH H) (topH H) (botH H) G:=by
 let _:Fact (Irreducible (plane F)):=⟨(plane_prime q.prime q.free hy).irreducible⟩
 have h:=p.lift.fits q.free
 have ht:degreeOf 2 (topH H)=0:=(raw_var ..).trans h.drift.free
 have hb:degreeOf 2 (botH H)=0:=by
  rw[botH,Flow.slope,two_mul,map_add]
  exact freeW_add ((raw_var ..).trans h.vertical.free) ((raw_var ..).trans h.vertical.free)
 have hn:residue F (botH H)≠0:=fun he=>p.graph.live ((q.test _ hb).mpr
  (residue_dvd q.prime q.free hy hb he))
 refine⟨-residue F (topH H)/residue F (botH H),
  q.prime,q.free,graph_shift H,ht,hb,hn,hy,q.xy,?_,graph_bottom p q.free,?_⟩
 · intro e he
   obtain⟨h₁,h₂,h₃⟩:=dims_raw h.drift e he
   exact⟨h₁,h₂.trans (min_le_right ..),h₃⟩
 rw[mul_comm,div_mul_cancel₀ _ hn]
end
end
/- IrisRadialShape -/
section
open MvPolynomial Atlas71.Multi
open scoped Classical
variable{D N J F Q:R}{x y a b d w c e:ℕ}{G:Root F}
theorem Dims.relax(h:Dims F x y a b)(hx:x≤d)(hy:y≤w)
  (ha:a≤c)(hb:b≤e):Dims F d w c e:=by
 intro m hm
 obtain⟨h₁,h₂,h₃,h₄⟩:=h m hm
 exact⟨h₁.trans hx,h₂.trans hy,h₃.trans ha,h₄.trans hb⟩
theorem Dims.sub(h:Dims F x y a b)(g:Dims Q x y a b):Dims (F-Q) x y a b:=by
 intro m hm
 exact(Finset.mem_union.mp (support_sub _ _ _ hm)).elim (h m) (g m)
theorem Dims.mul(h:Dims F x y a b)(g:Dims Q d w c e):
  Dims (F*Q) (x+d) (y+w) (a+c) (b+e):=by
 intro m hm
 obtain⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hm)
 obtain⟨h₁,h₂,h₃,h₄⟩:=h i hi
 obtain⟨g₁,g₂,g₃,g₄⟩:=g j hj
 simp only[Finsupp.add_apply]
 omega
theorem Dims.partial(h:Dims F x y a b)(i:Fin 5):
  Dims (pderiv i F) x y a b:=by
 intro m hm
 have hh:=h _ (support_partial hm)
 simp only[Finsupp.add_apply] at hh
 omega
theorem Dims.det(h:Dims F x y a b)(g:Dims Q d w c e):
  Dims (tangent F Q) (x+d) (y+w) (a+c) (b+e):=by
 rw[tangent_apply]
 exact((h.partial 3).mul (g.partial 4)).sub ((h.partial 4).mul (g.partial 3))
theorem Dims.first(h:Dims F x y a b):degreeOf 3 F≤a:=
 degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.1
theorem Dims.second(h:Dims F x y a b):degreeOf 4 F≤b:=
 degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.2
theorem Law.seed(p:Law F J N D G)(h:tangent F J≠0):
  0<planeA F∧0<planeB F:=by
 have he (i:Fin 5) (hf:degreeOf i F=0) (h₁:degreeOf i D≤degreeOf i F)
   (h₂:degreeOf i N≤degreeOf i F)(hi:i≠2):
   pderiv i F=0∧pderiv i J=0:=by
  have hu (Q:R) (hQ:degreeOf i Q≤degreeOf i F):pderiv i Q=0:=
   pderiv_eq_zero_of_notMem_vars (fun hl=>mem_vars_iff_degreeOf_ne_zero.mp hl
    (Nat.eq_zero_of_le_zero (hQ.trans hf.le)))
  refine⟨hu _ le_rfl,?_⟩
  rw[p.shift,map_add,pderiv_mul,hu _ h₁,hu _ h₂,pderiv_X_of_ne (Ne.symm hi),
   zero_mul,mul_zero,add_zero,add_zero]
 rw[tangent_apply] at h
 constructor
 · by_contra! hz
   obtain⟨h₁,h₂⟩:=he 3 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.first
    p.balance.top.first (by decide)
   rw[h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
 by_contra! hz
 obtain⟨h₁,h₂⟩:=he 4 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.second
  p.balance.top.second (by decide)
 rw[h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
def exceptionEq(F N D:R):=D*tangent F N-N*tangent F D
theorem Law.exception_dims(p:Law F J N D G):
  Dims (exceptionEq F N D) (3*planeX F-1) (3*planeY F) (3*planeA F) (3*planeB F):=by
 have h:=dims_plane p.free
 have hy:=p.balance.positive
 have hx:=p.balance.ordered
 exact((p.balance.bottom.mul (h.det p.balance.top)).relax (by omega) (by omega)
  (by omega) (by omega)).sub ((p.balance.top.mul (h.det p.balance.bottom)).relax
    (by omega) (by omega) (by omega) (by omega))
end
/- IrisRadialBad -/
section
open MvPolynomial Flow Ruling Koala73.Geometry
open scoped Classical
variable{P:Ideal R}{D N J F Q:R}{G:Root F}{H:Raw}
variable{z:Fin 5→Ω}{d:ℕ}
theorem tangent_free(hw:degreeOf 2 F=0)(hq:degreeOf 2 Q=0):
  degreeOf 2 (tangent F Q)=0:=by
 rw[tangent_apply]
 exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
  (freeW_mul (deriv_free hw 3) (deriv_free hq 4)).le
  (freeW_mul (deriv_free hw 4) (deriv_free hq 3)).le))
theorem Law.exception_free(p:Law F J N D G):degreeOf 2 (exceptionEq F N D)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
  (freeW_mul p.bottom_free (tangent_free p.free p.top_free)).le
  (freeW_mul p.top_free (tangent_free p.free p.bottom_free)).le))
theorem Law.exception_eq(p:Law F J N D G):
  exceptionEq F N D=D*tangent F J-J*tangent F D:=by
 have ht:tangent F (MvPolynomial.X 2)=0:=by
  rw[tangent_apply,pderiv_X_of_ne (by decide:(2:Fin 5)≠4),
   pderiv_X_of_ne (by decide:(2:Fin 5)≠3),mul_zero,mul_zero,sub_zero]
 rw[p.shift,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,exceptionEq]
 ring
theorem exception_proper(q:PlaneLaw P F d)(p:InGraph P F H)(h:TwoLight P)
  (l:Law F (jetH H) (topH H) (botH H) G):
  ¬F∣exceptionEq F (topH H) (botH H):=by
 intro hd
 have hm:=(q.test _ l.exception_free).mpr hd
 rw[l.exception_eq] at hm
 have he:=P.add_mem hm (P.mul_mem_right (tangent F (botH H)) (show jetH H∈P from p.graph.law))
 rw[sub_add_cancel] at he
 exact axis_det h p ((p.graph.prime.mem_or_mem he).resolve_left p.graph.live)
theorem exception_zero(p:InGraph P F H)(l:Law F (jetH H) (topH H) (botH H) G)
  (hf:aeval z F=0)(hj:aeval z (jetH H)=0)
  (hz:¬Regular F (jetH H) (botH H) z):aeval z (exceptionEq F (topH H) (botH H))=0:=by
 rw[l.exception_eq,map_sub,map_mul,map_mul,hj,zero_mul,sub_zero]
 by_contra he
 exact hz ⟨hf,hj,left_ne_zero_of_mul he,active_slope p (left_ne_zero_of_mul he),
  right_ne_zero_of_mul he⟩
def badDegree(x y:ℕ):=y*(3*x-1)+(x-y)*(3*y)
def badHeight(y a b:ℕ):=6*y*(a+p7000*b)
theorem exception_bound(q:PlaneLaw P F d)(p:InGraph P F H)(h:TwoLight P)
  (l:Law F (jetH H) (topH H) (botH H) G)
  (ha:6*planeY F*planeA F<p7000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤badHeight (planeY F) (planeA F) (planeB F) ∧
   degreeOf 1 f≤badDegree (planeX F) (planeY F) ∧
   ∀z:Fin 5→Ω,z 4=z 3^p7000→aeval z F=0→aeval z (jetH H)=0 →
    ¬Regular F (jetH H) (botH H) z→f∈thick ![z 3,z 0] 1:=by
 obtain⟨f,hf,hd,ho⟩:=meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
  l.exception_free (exception_proper q p h l) l.exception_dims
  (Nat.mul_pos (by decide) l.balance.positive)
 have h₁:degreeOf 1 f≤6*planeY F*planeA F:=(hd 1).trans_eq (by
  simp only[Gauss.widths,Matrix.cons_val_one,Matrix.cons_val_zero];ring)
 have h₂:degreeOf 2 f≤6*planeY F*planeB F:=(hd 2).trans_eq (by
  simp[Gauss.widths];ring)
 obtain⟨hn,hh,hy⟩:=collapse_bounds hf (h₁.trans_lt ha)
 refine⟨_,hn,hh.trans ?_,hy.trans (hd 0),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by rw[badHeight];ring)
 intro z hz hx hj he
 exact collapse_order hz (ho z hx (exception_zero p l hx hj he))
end
end Iris71.Geo.Radial
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
section
variable{K ι τ σ κ:Type} [Field K]
variable{A A' D:Submodule K (ι→K)}{B B' E:Submodule K (τ→K)}
variable{n m k j:ℕ}
/- AtlasOuter71 -/
section
def along(K:Type)[Field K](p:σ→ι):(ι→K) →ₐ[K] (σ→K):=
 AlgHom.pi (fun z=>Pi.evalAlgHom K _ (p z))
def rect(A:Submodule K (ι→K))(B:Submodule K (τ→K)):Submodule K (ι×τ→K):=
 A.map (along K Prod.fst).toLinearMap*B.map (along K Prod.snd).toLinearMap
theorem rect_mono(ha:A≤A')(hb:B≤B'):rect A B≤rect A' B':=
 mul_le_mul' (Submodule.map_mono ha) (Submodule.map_mono hb)
theorem independent[Fintype σ][Fintype κ]{a:σ→ι→K}{b:κ→τ→K}
  (ha:LinearIndependent K a)(hb:LinearIndependent K b):
  LinearIndependent K (fun i:σ×κ=>fun x:ι×τ=>a i.1 x.1*b i.2 x.2):=by
 rw[Fintype.linearIndependent_iff]
 intro g h u
 rw[Fintype.sum_prod_type] at h
 refine Fintype.linearIndependent_iff.mp hb (fun j=>g (u.1,j)) ?_ u.2
 ext y
 have hh: ∑i,(∑j,g (i,j)*b j y)•a i=0:=by
  ext x
  have hy:=congrFun h (x,y)
  simpa only[Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
   Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hy
 simpa only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
  Fintype.linearIndependent_iff.mp ha _ hh u.1
theorem rect_span(a:σ→ι→K)(b:κ→τ→K):
  rect (Submodule.span K (Set.range a)) (Submodule.span K (Set.range b)) =
   Submodule.span K (Set.range (fun i:σ×κ=>fun x:ι×τ=>a i.1 x.1*b i.2 x.2)):=by
 rw[rect,Submodule.map_span,Submodule.map_span,Submodule.span_mul_span]
 congr 1
 ext f
 constructor
 · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
   exact⟨(i,j),rfl⟩
 · rintro ⟨⟨i,j⟩,rfl⟩
   exact⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
theorem own_basis(A:Submodule K (ι→K))[Module.Finite K A]:
  ∃a:Fin (finrank K A)→ι→K,LinearIndependent K a∧Submodule.span K (Set.range a)=A:=by
 let b:=finBasis K A
 refine⟨A.subtype ∘ b,b.linearIndependent.map' _ A.ker_subtype,?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,A.range_subtype]
theorem rect_rank(A:Submodule K (ι→K))(B:Submodule K (τ→K))
  [Module.Finite K A][Module.Finite K B]:finrank K (rect A B)=finrank K A*finrank K B:=by
 obtain⟨a,ha,h⟩:=own_basis A
 obtain⟨b,hb,h'⟩:=own_basis B
 have he:=rect_span a b
 rw[h,h'] at he
 rw[he,finrank_span_eq_card (independent ha hb),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
instance finite_rect (A:Submodule K (ι→K)) (B:Submodule K (τ→K))
  [Module.Finite K A][Module.Finite K B]:Module.Finite K (rect A B):=by
 unfold rect
 exact Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.mul Submodule.FG.of_finite)
theorem rect_slice{f:ι×τ→K}(h:f∈rect A B)(y:τ):
  (fun x=>f (x,y))∈A:=by
 apply Submodule.mul_induction_on (M:=A.map (along K (Prod.fst:ι×τ→ι)).toLinearMap)
  (N:=B.map (along K Prod.snd).toLinearMap) (C:=fun f=>(fun x=>f (x,y))∈A) h
 · intro x hx z hz
   obtain⟨a,ha,rfl⟩:=hx
   obtain⟨b,hb,rfl⟩:=hz
   change (fun x=>a x*b y)∈A
   simpa only[Pi.smul_def,smul_eq_mul,mul_comm] using A.smul_mem (b y) ha
 · intro x z hx hz;exact A.add_mem hx hz
theorem rect_disjoint(h:Disjoint A A'):Disjoint (rect A B) (rect A' B'):=by
 rw[Submodule.disjoint_def]
 intro f hf hg
 ext ⟨x,y⟩
 exact congrFun (Submodule.disjoint_def.mp h _ (rect_slice hf y) (rect_slice hg y)) x
theorem rect_left(A A':Submodule K (ι→K))(B:Submodule K (τ→K)):
  rect (A⊔A') B=rect A B⊔rect A' B:=by rw[rect,Submodule.map_sup,Submodule.sup_mul];rfl
theorem part(h:A≤A'):∃U,Disjoint A U∧A'=A⊔U:=by
 obtain⟨U,hU⟩:=Submodule.exists_isCompl A
 refine⟨U⊓A',hU.disjoint.mono_right inf_le_left,?_⟩
 rw[←sup_inf_assoc_of_le U h,hU.sup_eq_top,top_inf_eq]
theorem corner{T:Submodule K (ι×τ→K)}(h:A≤A')(h₁:rect A B≤T)
  (h₂:T≤rect A B'):
  rect A' B⊓T=rect A B:=by
 obtain⟨U,hu,rfl⟩:=part h
 have hh:=(rect_disjoint (B:=B') (B':=B) hu).mono_left h₂
 rw[rect_left,sup_inf_assoc_of_le _ h₁,inf_comm (rect U B),hh.eq_bot,sup_bot_eq]
theorem appended{T:Submodule K (ι×τ→K)}
  [Module.Finite K A][Module.Finite K A'][Module.Finite K B][Module.Finite K T]
  (h:A≤A')(h₁:rect A B≤T)(h₂:T≤rect A B'):
  (finrank K ↥(rect A' B⊔T):ℤ)=(finrank K A'-(finrank K A:ℤ))*finrank K B+finrank K T:=by
 have he:=Submodule.finrank_sup_add_finrank_inf_eq (rect A' B) T
 rw[corner h h₁ h₂,rect_rank,rect_rank] at he
 have hs:=congrArg (fun x:ℕ=>(x:ℤ)) he
 push_cast at hs
 rw[sub_mul]
 omega
end
/- AtlasSplice71 -/
section
abbrev Seq:=ℕ→ℤ
def tail(g:Seq):Seq:=fun n=>g (n+1)
def fuse(f g:Seq):Seq
 | 0=>f 0*g 0
 | n+1=>diff f n*g 0+fuse f (tail g) n
theorem fuse_const(c:ℤ)(g:Seq)(n:ℕ):fuse (fun _=>c) g n=c*g n:=by
 induction n generalizing g with
 | zero=>rw[fuse]
 | succ n ih=>rw[fuse,ih];simp[diff,tail]
theorem fuse_sub_left(f g u:Seq):
  fuse (fun i=>f i-g i) u=fun i=>fuse f u i-fuse g u i:=by
 ext n
 induction n generalizing u with
 | zero=>simp[fuse,sub_mul]
 | succ n ih=>rw[fuse,fuse,fuse,ih];unfold diff;ring
theorem fuse_sub_right(f g u:Seq):
  fuse u (fun i=>f i-g i)=fun i=>fuse u f i-fuse u g i:=by
 ext n
 induction n generalizing f g with
 | zero=>simp[fuse,mul_sub]
 | succ n ih=>
  rw[fuse,fuse,fuse,show tail (fun i=>f i-g i) =
   fun i=>tail f i-tail g i from rfl,ih];ring
theorem fuse_diff(f g:Seq):
  diff (fuse f g)=fun n=>fuse (diff f) g n+f 0*diff g n:=by
 ext n
 induction n generalizing g with
 | zero=>
  simp only[diff,fuse,tail]
  ring
 | succ n ih=>
  have he:fuse f (tail g) (n+1)-fuse f (tail g) n =
    fuse (diff f) (tail g) n+f 0*diff g (n+1):=ih (tail g)
  change fuse f g (n+1+1)-fuse f g (n+1)=_
  have aux (t:Seq) (k:ℕ):fuse t g (k+1)=diff t k*g 0+fuse t (tail g) k:=rfl
  rw[aux f,aux f,aux (diff f)]
  unfold diff at he ⊢
  linear_combination he
theorem diff_add(f g:Seq)(m:ℕ)(c:ℤ):
  diff^[m] (fun i=>f i+c*g i)=fun i=>diff^[m] f i+c*diff^[m] g i:=by
 induction m with
 | zero=>rfl
 | succ m ih=>
  simp only[Function.iterate_succ_apply',ih]
  ext i
  unfold diff;ring
theorem diff_more{g:Seq}{c:ℤ}(hg:diff^[m] g=fun _=>c)(k:ℕ):
  diff^[k+m] (diff g)=fun _=>0:=by
 rw[←Function.iterate_succ_apply, ←Nat.add_succ,Function.iterate_add_apply,
  Function.iterate_succ_apply',hg]
 have hz:diff (fun _=>c)=(fun _=>0):=by ext;simp[diff]
 simp only[hz]
 exact Function.iterate_fixed (show diff (fun _=>0)=(fun _=>0) from by ext;simp[diff]) _
theorem fuse_degree{f g:Seq}{a b:ℤ}(hf:diff^[n] f=fun _=>a)
  (hg:diff^[m] g=fun _=>b):
  diff^[n+m] (fuse f g)=fun _=>a*b:=by
 induction n generalizing f with
 | zero=>
  rw[Function.iterate_zero_apply] at hf
  rw[zero_add,hf,show fuse (fun _=>a) g=_ from funext (fuse_const a g)]
  have ht:=diff_add (fun _=>0) g m a
  rw[hg,Function.iterate_fixed (show diff (fun _=>0)=(fun _=>0)
   from by ext;simp[diff])] at ht
  simpa using ht
 | succ n ih=>
  rw[Function.iterate_succ_apply] at hf
  rw[Nat.succ_add,Function.iterate_succ_apply,fuse_diff,diff_add,ih hf,diff_more hg]
  simp
end
/- AtlasStair71 -/
section
variable{U:Submodule K (ι×τ→K)}
def left(τ:Type)(A:Submodule K (ι→K)):=
 A.map (along K (Prod.fst:ι×τ→ι)).toLinearMap
def right(ι:Type)(B:Submodule K (τ→K)):=
 B.map (along K (Prod.snd:ι×τ→τ)).toLinearMap
def stair(D:Submodule K (ι→K))(E:Submodule K (τ→K))
  (A:Submodule K (ι→K))(B:Submodule K (τ→K))(n:ℕ):=
 (left τ D⊔right ι E)^n*rect A B
theorem stair_right(D:Submodule K (ι→K))(E:Submodule K (τ→K))
  (A:Submodule K (ι→K))(B:Submodule K (τ→K))(n:ℕ):
  right ι E*stair D E A B n=stair D E A (E*B) n:=by
 rw[stair,mul_left_comm,stair,rect,rect,right,Submodule.map_mul,mul_left_comm _ (A.map _)]
theorem stair_low(n:ℕ):
  rect (D^n*A) B≤ stair D E A B n:=by
 rw[stair,rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
 exact mul_le_mul' (pow_le_pow_left' (show left τ D≤_ from le_sup_left) n) le_rfl
theorem stair_top(hD:Good D)(hE:Good E)(n:ℕ):
  stair D E A B n≤rect (D^n*A) (E^n*B):=by
 rw[stair,rect,rect,Submodule.map_mul,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,
  mul_mul_mul_comm]
 have h₁:(1:ι×τ→K)∈left τ D:=⟨1,hD.1,rfl⟩
 have h₂:(1:ι×τ→K)∈right ι E:=⟨1,hE.1,rfl⟩
 rw[←mul_pow]
 refine mul_le_mul' (pow_le_pow_left' ?_ n) le_rfl
 refine sup_le (fun x hx=> ?_) (fun x hx=> ?_)
 · simpa[left,right] using Submodule.mul_mem_mul hx h₂
 · simpa[left,right] using Submodule.mul_mem_mul h₁ hx
theorem join_succ{R:Type} [CommRing R][Algebra K R](C F:Submodule K R)(n:ℕ):
  (C⊔F)^(n+1)=C^(n+1)⊔F*(C⊔F)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  apply le_antisymm
  · rw[pow_succ',Submodule.sup_mul]
    apply sup_le _ le_sup_right
    rw[ih,Submodule.mul_sup,←pow_succ',mul_left_comm C F]
    exact sup_le_sup le_rfl (mul_le_mul' le_rfl (by
     rw[←ih,pow_succ']
     exact mul_le_mul' le_sup_left le_rfl))
  apply sup_le (pow_le_pow_left' le_sup_left _)
  rw[pow_succ' _ (n+1)]
  exact mul_le_mul' le_sup_right le_rfl
theorem stair_succ(n:ℕ):stair D E A B (n+1) =
  rect (D^(n+1)*A) B⊔stair D E A (E*B) n:=by
 rw[←stair_right,stair,join_succ,Submodule.sup_mul,mul_assoc (right ι E),stair]
 rw[rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
 rfl
theorem stair_good(hD:Good D)(hE:Good E)(ha:Good A)(hb:Good B)(n:ℕ):
  Good (stair D E A B n):=by
 have:=hD.2
 have:=hE.2
 have:=ha.2
 have:=hb.2
 have hu:Good (left τ D⊔right ι E):=
  ⟨Submodule.mem_sup_left ⟨1,hD.1,rfl⟩,by unfold left right;infer_instance⟩
 exact(hu.pow _).mul ⟨by
  simpa[rect,left,right] using Submodule.mul_mem_mul (show(1:ι×τ→K)∈left τ A from ⟨1,ha.1,rfl⟩)
   (show(1:ι×τ→K)∈right ι B from ⟨1,hb.1,rfl⟩),inferInstance⟩
def counts(D A:Submodule K (ι→K))(n:ℕ):ℤ:=finrank K ↥(D^n*A)
theorem stair_rank(hD:Good D)(hE:Good E)(ha:Good A)(hb:Good B)(n:ℕ):
  (finrank K (stair D E A B n):ℤ)=fuse (counts D A) (counts E B) n:=by
 induction n generalizing B with
 | zero=>
  have:=ha.2
  have:=hb.2
  rw[stair,fuse,counts,counts,pow_zero,pow_zero,pow_zero,one_mul,one_mul,one_mul,rect_rank,Nat.cast_mul]
 | succ n ih=>
  have h₁:D^n*A≤D^(n+1)*A:=by
   rw[pow_succ']
   exact mul_le_mul' (by simpa using mul_le_mul' (Submodule.one_le.mpr hD.1) (le_refl (D^n))) le_rfl
  have h₂:rect (D^n*A) B≤ stair D E A (E*B) n:=
   le_trans (rect_mono le_rfl (by simpa using mul_le_mul' (Submodule.one_le.mpr hE.1) (le_refl B))) (stair_low _)
  have hm:counts E (E*B)=tail (counts E B):=by
   ext i;rw[tail,counts,counts,pow_succ,mul_assoc]
  have:=((hD.pow n).mul ha).2
  have:=((hD.pow (n+1)).mul ha).2
  have:=hb.2
  have:=(stair_good hD hE ha (hE.mul hb) n).2
  rw[stair_succ,appended h₁ h₂ (stair_top hD hE n),ih (hE.mul hb),hm,fuse]
  have hz:counts E B 0=finrank K B:=by rw[counts,pow_zero,one_mul]
  rw[hz];rfl
end
end
section
open MvPolynomial
variable{K ι τ σ κ:Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable{A D:Submodule K (MvPolynomial ι K)}{B E:Submodule K (MvPolynomial τ K)}
variable{P:Ideal (MvPolynomial ι K)}{Q:Ideal (MvPolynomial τ K)}
variable{l:List (Submodule K (MvPolynomial ι K))}{r:List (Submodule K (MvPolynomial τ K))}
variable{n m k j:ℕ}
/- AtlasProductSet71 -/
section
abbrev pts(P:Ideal L):= ↥(zeroLocus K P)
def actual(P:Ideal L):L →ₐ[K] (pts P→K):=
 AlgHom.pi (fun x=>aeval x.val)
def paired(P:Ideal L)(Q:Ideal R):Z →ₐ[K] (pts P×pts Q→K):=
 AlgHom.pi (fun x=>aeval (Sum.elim x.1.val x.2.val))
def outer(P:Ideal L)(Q:Ideal R):=RingHom.ker (paired P Q)
variable(K ι τ) in
def lmap:L →ₐ[K] Z:=rename Sum.inl
variable(K ι τ) in
def rmap:R →ₐ[K] Z:=rename Sum.inr
def west(τ:Type)(A:Submodule K L):=carry (lmap K ι τ) A
def east(ι:Type)(B:Submodule K R):=carry (rmap K ι τ) B
def both(D:Submodule K L)(E:Submodule K R):=west τ D⊔east ι E
def dual(A:Submodule K L)(B:Submodule K R):=west τ A*east ι B
theorem paired_west(P:Ideal L)(Q:Ideal R)(f:L):
  paired P Q (lmap K ι τ f)=along K Prod.fst (actual P f):=by
 ext ⟨x,y⟩
 change aeval (Sum.elim x.val y.val) (rename Sum.inl f)=aeval x.val f
 rw[aeval_rename];rfl
theorem paired_east(P:Ideal L)(Q:Ideal R)(f:R):
  paired P Q (rmap K ι τ f)=along K Prod.snd (actual Q f):=by
 ext ⟨x,y⟩
 change aeval (Sum.elim x.val y.val) (rename Sum.inr f)=aeval y.val f
 rw[aeval_rename];rfl
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem actual_ker(hp:P.IsPrime):RingHom.ker (actual P)=P:=by
 ext f
 rw[RingHom.mem_ker]
 constructor
 · intro h
   rw[←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
   exact fun x hx=>congrFun h ⟨x,hx⟩
 intro h
 ext x
 exact x.property f h
theorem vanish(hp:P.IsPrime){f:L}:
  (∀x:pts P,aeval x.val f=0)↔f∈P:=by
 conv=>rhs;rw[←actual_ker hp]
 rw[RingHom.mem_ker]
 exact⟨fun h=>funext h,fun h x=>congrFun h x⟩
theorem find(hp:P.IsPrime){f:L}(hf:f∉P):
  ∃x:pts P,aeval x.val f≠0:=not_forall.mp (mt (vanish hp).mp hf)
end
/- AtlasOuterPrime71 -/
section
theorem slice_west(x:ι→K)(f:Z):
  ∃g:R, ∀y:τ→K,aeval y g=aeval (Sum.elim x y) f:=by
 refine⟨aeval (Sum.elim (C ∘ x) MvPolynomial.X) f,?_⟩
 intro y
 have he:(aeval y).comp (aeval (Sum.elim (C ∘ x) MvPolynomial.X))=aeval (Sum.elim x y):=by
  ext i
  cases i<;>simp
 exact DFunLike.congr_fun he f
theorem slice_east(y:τ→K)(f:Z):
  ∃g:L, ∀x:ι→K,aeval x g=aeval (Sum.elim x y) f:=by
 refine⟨aeval (Sum.elim MvPolynomial.X (C ∘ y)) f,?_⟩
 intro x
 have he:(aeval x).comp (aeval (Sum.elim MvPolynomial.X (C ∘ y)))=aeval (Sum.elim x y):=by
  ext i
  cases i<;>simp
 exact DFunLike.congr_fun he f
theorem outer_mem{f:Z}:f∈outer P Q↔
  ∀x:pts P, ∀y:pts Q,aeval (Sum.elim x.val y.val) f=0:=by
 rw[outer,RingHom.mem_ker]
 exact⟨fun h x y=>congrFun h (x,y),fun h=>funext (fun x=>h x.1 x.2)⟩
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem outer_prime(hp:P.IsPrime)(hq:Q.IsPrime):(outer P Q).IsPrime:=by
 constructor
 · intro he
   obtain⟨x,hx⟩:=find hp hp.one_notMem
   obtain⟨y,hy⟩:=find hq hq.one_notMem
   have ht:(1:Z)∈outer P Q:=by rw[he];trivial
   exact one_ne_zero (by simpa only[map_one] using (outer_mem.mp ht x y))
 intro f g h
 rw[outer_mem] at h ⊢
 rw[outer_mem]
 by_contra! hh
 obtain⟨⟨x,y,hf⟩,⟨x',y',hg⟩⟩:=hh
 obtain⟨q,h₁⟩:=slice_west x.val f
 obtain⟨r,h₂⟩:=slice_west x'.val g
 have hq₁:q∉Q:=fun ht=>hf ((h₁ y.val).symm.trans (y.property _ ht))
 have hq₂:r∉Q:=fun ht=>hg ((h₂ y'.val).symm.trans (y'.property _ ht))
 obtain⟨z,hz⟩:=find hq (fun h:q*r∈Q=>(hq.mem_or_mem h).elim hq₁ hq₂)
 rw[map_mul,h₁,h₂] at hz
 obtain⟨a,ha⟩:=slice_east z.val f
 obtain⟨b,hb⟩:=slice_east z.val g
 have ht:a*b∈P:=by
  rw[←vanish hp]
  intro t
  rw[map_mul,ha,hb,←map_mul]
  exact h t z
 rcases hp.mem_or_mem ht with h|h
 · exact left_ne_zero_of_mul hz ((ha x.val).symm.trans (x.property _ h))
 · exact right_ne_zero_of_mul hz ((hb x'.val).symm.trans (x'.property _ h))
end
/- AtlasOuterCol71 -/
section
section
variable{M N:Type} [CommRing M][CommRing N][Algebra K M][Algebra K N]
  {W:Submodule K M}
theorem valid_map(h:Good W)(φ:M →ₐ[K] N):Good (W.map φ.toLinearMap):=by
 have:=h.2
 exact⟨⟨1,h.1,map_one φ⟩,inferInstance⟩
theorem col_map(h:Good W)(φ:M →ₐ[K] N):
  col (RingHom.ker φ) W=finrank K (W.map φ.toLinearMap):=by
 have:=h.2
 have he:LinearMap.ker φ.toLinearMap=(RingHom.ker φ).restrictScalars K:=by ext;rfl
 have hi:=image_rank W φ.toLinearMap
 rw[he] at hi
 rw[col_eq];omega
end
theorem west_good(τ:Type)(ha:Good A):Good (west τ A):=valid_map ha _
theorem east_good(ι:Type)(hb:Good B):Good (east ι B):=valid_map hb _
theorem dual_good(ha:Good A)(hb:Good B):Good (dual A B):=
 (west_good τ ha).mul (east_good ι hb)
theorem both_good(hD:Good D)(hE:Good E):Good (both D E):=by
 have:=(west_good τ hD).2
 have:=(east_good ι hE).2
 exact⟨Submodule.mem_sup_left (west_good τ hD).1,by unfold both;infer_instance⟩
theorem map_west(P:Ideal L)(Q:Ideal R)(A:Submodule K L):
  (west τ A).map (paired P Q).toLinearMap =
   left (pts Q) (A.map (actual P).toLinearMap):=by
 rw[west,carry,left,←Submodule.map_comp,←Submodule.map_comp]
 exact congrArg (fun g=>A.map g) (LinearMap.ext (paired_west P Q))
theorem map_east(P:Ideal L)(Q:Ideal R)(B:Submodule K R):
  (east ι B).map (paired P Q).toLinearMap =
   right (pts P) (B.map (actual Q).toLinearMap):=by
 rw[east,carry,right,←Submodule.map_comp,←Submodule.map_comp]
 exact congrArg (fun g=>B.map g) (LinearMap.ext (paired_east P Q))
def columns(P:Ideal L)(D A:Submodule K L):Seq:=fun i=>col P (D^i*A)
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem actual_rank(hp:P.IsPrime)(hD:Good D)(ha:Good A):
  columns P D A=counts (D.map (actual P).toLinearMap) (A.map (actual P).toLinearMap):=by
 ext i
 rw[columns,counts,←Submodule.map_pow,←Submodule.map_mul,
  ←col_map ((hD.pow i).mul ha),actual_ker hp]
theorem outer_rank(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (ha:Good A)(hb:Good B):
  columns (outer P Q) (both D E) (dual A B)=fuse (columns P D A) (columns Q E B):=by
 ext i
 rw[actual_rank hp hD ha,actual_rank hq hE hb,←stair_rank
  (valid_map hD _) (valid_map hE _) (valid_map ha _) (valid_map hb _)]
 rw[columns,outer,col_map (((both_good hD hE).pow _).mul (dual_good ha hb)),
  Submodule.map_mul,Submodule.map_pow,both,dual,Submodule.map_mul,Submodule.map_sup,
  map_east,map_west,map_east,map_west]
 rfl
end
/- AtlasOuterChanges71 -/
section
def changes(P:Ideal L)(D A:Submodule K L)(l:List (Submodule K L)):Seq:=
 fun i=>moves l (col P) (D^i*A)
def separate(l:List (Submodule K L))(r:List (Submodule K R)):=
 l.map (west τ) ++ r.map (east ι)
theorem changes_cons(P:Ideal L)(D A F:Submodule K L)(l:List (Submodule K L)):
  changes P D A (F::l)=fun i=>changes P D (A*F) l i-changes P D A l i:=by
 ext i
 rw[changes,changes,changes,moves_cons,mul_assoc]
theorem changes_pow(P:Ideal L)(D A:Submodule K L)(l:List (Submodule K L))(n t:ℕ):
  diff^[n] (changes P D A l) t=changes P D A (List.replicate n D ++ l) t:=by
 induction n generalizing t with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih,List.replicate_succ,List.cons_append]
  unfold changes
  rw[moves_cons,pow_succ,mul_right_comm _ D A]
theorem west_mul(τ:Type)(A D:Submodule K L):
  west τ (A*D)=west τ A*west τ D:=Submodule.map_mul _ _ _
theorem east_mul(ι:Type)(B E:Submodule K R):
  east ι (B*E)=east ι B*east ι E:=Submodule.map_mul _ _ _
theorem dual_west(A D:Submodule K L)(B:Submodule K R):
  dual A B*west τ D=dual (A*D) B:=by rw[dual,dual,west_mul,mul_right_comm]
theorem dual_east(A:Submodule K L)(B E:Submodule K R):
  dual A B*east ι E=dual A (B*E):=by rw[dual,dual,east_mul,mul_assoc]
variable[Finite ι][Finite τ][IsAlgClosed K]
theorem outer_changes(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (ha:Good A)(hb:Good B)(hl:ProperList l)(hr:ProperList r):
  changes (outer P Q) (both D E) (dual A B) (separate l r) =
   fuse (changes P D A l) (changes Q E B r):=by
 induction l generalizing A with
 | nil=>
  induction r generalizing B with
  | nil=>exact outer_rank hp hq hD hE ha hb
  | cons a r ih=>
   have hg:=hr _ (List.mem_cons_self ..)
   rw[show separate ([]:List (Submodule K L)) (a::r) =
    east ι a :: separate ([]:List (Submodule K L)) r from rfl,changes_cons,dual_east,
    ih (hb.mul hg) hr.tail,ih hb hr.tail,changes_cons Q,fuse_sub_right]
 | cons a l ih=>
  have hg:=hl _ (List.mem_cons_self ..)
  rw[show separate (a::l) r=west τ a :: separate l r from rfl,changes_cons,
   dual_west,ih (ha.mul hg) hl.tail,ih ha hl.tail,changes_cons P,fuse_sub_left]
end
/- AtlasAxisTrace71 -/
section
variable{α β:Type} [Fintype α][Fintype β]
variable{U:α→ Submodule K (MvPolynomial ι K)}{W:β→ Submodule K (MvPolynomial τ K)}
def sets(D:Submodule K L)(l:List (Submodule K L)):=canon (D::l)
theorem sets_valid[Finite ι](hD:Good D)(hl:ProperList l):Valid (sets D l):=
 canon_valid (hl.cons hD)
theorem sets_D(D:Submodule K L)(l:List (Submodule K L)):
  ∃i,sets D l i=D:=canon_mem (List.mem_cons_self ..)
theorem sets_l{A:Submodule K L}(D:Submodule K L)(ha:A∈l):
  ∃i,sets D l i=A:=canon_mem (List.mem_cons_of_mem D ha)
theorem axis_high[Finite ι][Infinite K](hD:Good D)(hl:ProperList l)
  (hd:dim P≤n+l.length):
  ∃t, ∀j≥t,diff^[n] (changes P D (product (sets D l)^j) l) =
   fun _=>symbol P (List.replicate n D ++ l):=by
 let u:=sets D l
 have hm:∀y∈List.replicate n D ++ l, ∃i,u i=y:=by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · rw[(List.mem_replicate.mp h).2]
    exact sets_D _ _
  exact sets_l _ h
 obtain⟨a,ha⟩:=(symbol_fixed (sets_valid hD hl) hm (I:=P) (by simpa)).uniform
 obtain⟨k,hk⟩:=sets_D D l
 refine⟨a,fun j hj=>funext fun i=> ?_⟩
 have hx:=ha (i•unitAt k+fun _=>j) (by intro r;exact hj.trans (Nat.le_add_left ..))
 rw[changes_pow,changes]
 rw[piece_add,←product_pow] at hx
 have ht:piece u (i•unitAt k)=D^i:=by
  rw[piece,prod_eq_single k]
  · simp[u,hk,unitAt]
  · intro r _ hr;simp[unitAt,hr]
  · simp
 change piece (sets D l) (i•unitAt k)=D^i at ht
 rwa[ht] at hx
def combine(U:α→ Submodule K L)(W:β→ Submodule K R):=
 Sum.elim (west τ ∘ U) (east ι ∘ W)
theorem map_prod_aux{M N:Type} [CommRing M][CommRing N][Algebra K M][Algebra K N]
  (φ:M →ₐ[K] N)(f:α→ Submodule K M)(s:Finset α):
  (∏i∈s,f i).map φ.toLinearMap= ∏i∈s,(f i).map φ.toLinearMap:=by
 induction s using Finset.induction_on with
 | empty=>simp[Submodule.map_one]
 | @insert i s hi ih=>rw[prod_insert hi,Submodule.map_mul,prod_insert hi,ih]
theorem combine_prod(U:α→ Submodule K L)(W:β→ Submodule K R):
  product (combine U W)=dual (product U) (product W):=by
 simp only[product,piece,pow_one,Fintype.prod_sum_type,combine,Sum.elim_inl,Sum.elim_inr,
  Function.comp_apply,dual,west,east,carry,map_prod_aux]
def linked(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R)):=
 extend (combine (sets D l) (sets E r)) (both D E)
theorem linked_valid[Finite ι][Finite τ](hD:Good D)(hE:Good E)
  (hl:ProperList l)(hr:ProperList r):Valid (linked D E l r):=by
 have hg:∀i,Good (linked D E l r i):=by
  rintro (_|(_|_))
  · exact both_good hD hE
  · exact west_good _ ((sets_valid hD hl).1 _)
  · exact east_good _ ((sets_valid hE hr).1 _)
 have hu:=fun i=>(hg i).1
 refine⟨hg,ample_coords (product_unit hu) ?_⟩
 rintro (i|i)
 · apply product_le hu (some (.inl none))
   exact⟨MvPolynomial.X i,show MvPolynomial.X i∈restrictTotalDegree ι K 1 from by simp[mem_restrictTotalDegree],
    rename_X _ _⟩
 · apply product_le hu (some (.inr none))
   exact⟨MvPolynomial.X i,show MvPolynomial.X i∈restrictTotalDegree τ K 1 from by simp[mem_restrictTotalDegree],
    rename_X _ _⟩
theorem linked_mem(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R))(n:ℕ):
  ∀y∈List.replicate n (both D E) ++ separate l r, ∃i,linked D E l r i=y:=by
 intro y hy
 rcases List.mem_append.mp hy with h|h
 · exact⟨none,(List.mem_replicate.mp h).2.symm⟩
 rcases List.mem_append.mp h with h|h
 · obtain⟨a,ha,rfl⟩:=List.mem_map.mp h
   obtain⟨i,hi⟩:=sets_l D ha
   exact⟨some (.inl i),congrArg (west τ) hi⟩
 obtain⟨a,ha,rfl⟩:=List.mem_map.mp h
 obtain⟨i,hi⟩:=sets_l E ha
 exact⟨some (.inr i),congrArg (east ι) hi⟩
end
/- AtlasOuterSymbol71 -/
section
theorem linked_pow(D:Submodule K L)(E:Submodule K R)
  (l:List (Submodule K L))(r:List (Submodule K R))(n:ℕ):
  product (linked D E l r)^n=(both D E)^n *
   dual (product (sets D l)^n) (product (sets E r)^n):=by
 have he:product (linked D E l r) =
   product (combine (sets D l) (sets E r))*both D E:=by
  rw[linked,product,piece_extend,pow_one];rfl
 rw[he,combine_prod,mul_pow,mul_comm,dual,dual,mul_pow]
 simp only[west,east,carry,Submodule.map_pow]
variable[Finite ι][Finite τ][IsAlgClosed K][Infinite K]
theorem outer_symbol(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (hl:ProperList l)(hr:ProperList r)(hP:dim P≤n+l.length)
  (hQ:dim Q≤ m+r.length)(hd:dim (outer P Q)≤n+m+l.length+r.length):
  symbol (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
   symbol P (List.replicate n D ++ l)*symbol Q (List.replicate m E ++ r):=by
 have ht:dim (outer P Q)≤(List.replicate (n+m) (both D E) ++ separate l r).length:=by
  simpa only[separate,List.length_append,List.length_replicate,List.length_map,add_assoc] using hd
 obtain⟨a,ha⟩:=(symbol_fixed (linked_valid hD hE hl hr)
  (linked_mem D E l r (n+m)) ht).uniform
 obtain⟨b,hb⟩:=axis_high hD hl hP
 obtain⟨c,hc⟩:=axis_high hE hr hQ
 let t:=a+b+c
 have he:=ha (fun _=>t) (fun _=>show a≤t from by unfold t;omega)
 rw[←product_pow,linked_pow] at he
 have hx:=fuse_degree (hb t (by unfold t;omega)) (hc t (by unfold t;omega))
 rw[←outer_changes hp hq hD hE ((sets_valid hD hl).product_good.pow t)
  ((sets_valid hE hr).product_good.pow t) hl hr] at hx
 have hi:=congrFun hx t
 rw[changes_pow,changes] at hi
 exact he.symm.trans hi
theorem outer_price(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (hl:ProperList l)(hr:ProperList r)(hP:dim P≤n+l.length)
  (hQ:dim Q≤ m+r.length)(hd:dim (outer P Q)≤n+m+l.length+r.length):
  mixed (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
   mixed P (List.replicate n D ++ l)*mixed Q (List.replicate m E ++ r):=by
 rw[mixed,outer_symbol hp hq hD hE hl hr hP hQ hd,Int.cast_mul];rfl
end
/- AtlasOuterDim71 -/
section
variable[Finite ι][Finite τ][IsAlgClosed K][Infinite K]
theorem price0(hp:P.IsPrime)(hq:Q.IsPrime)(hD:Good D)(hE:Good E)
  (hP:dim P≤n)(hQ:dim Q≤ m)(hd:dim (outer P Q)≤n+m):
  mixed (outer P Q) (List.replicate (n+m) (both D E)) =
   mixed P (List.replicate n D)*mixed Q (List.replicate m E):=by
 have hh:=outer_price (l:=[]) (r:=[]) hp hq hD hE
  (by simp[ProperList]) (by simp[ProperList]) hP hQ hd
 simpa only[separate,List.map_nil,List.nil_append,List.append_nil] using hh
theorem outer_dim(hp:P.IsPrime)(hq:Q.IsPrime):
  dim (outer P Q)=dim P+dim Q:=by
 have ha:=standard_good ι K
 have hb:=standard_good τ K
 have hh:=both_good ha hb
 let D:=both (standard ι K) (standard τ K)
 have hm:Ample D:=by
  apply ample_coords hh.1
  rintro (i|i)
  · exact Submodule.mem_sup_left ⟨MvPolynomial.X i,by simp[standard,mem_restrictTotalDegree],rename_X _ _⟩
  · exact Submodule.mem_sup_right ⟨MvPolynomial.X i,by simp[standard,mem_restrictTotalDegree],rename_X _ _⟩
 rcases lt_trichotomy (dim (outer P Q)) (dim P+dim Q) with hl|he|hl
 · have ht:=price0 hp hq ha hb le_rfl le_rfl hl.le
   rw[mixed_drop (ProperList.replicate hh _) (by simpa using hl)] at ht
   exact((mul_pos (deg_positive hp.ne_top ha (standard_ample _ _))
    (deg_positive hq.ne_top hb (standard_ample _ _))).ne ht).elim
 · exact he
 let a:=dim (outer P Q)-dim Q
 have e:dim (outer P Q)=a+dim Q:=by unfold a;omega
 have ht:=deg_positive (outer_prime hp hq).ne_top hh hm
 rw[deg,e,price0 hp hq ha hb (by omega) le_rfl e.le,
  mixed_drop (ProperList.replicate ha _) (by simp;omega),zero_mul] at ht
 exact(lt_irrefl _ ht).elim
end
/- AtlasJoinPower71 -/
section
section
variable{M:Type} [CommRing M][Algebra K M]
 {U V W:Submodule K M}
theorem join_induct(h:∀i j:ℕ,i+j=n→U^i*V^j≤W):
  (U⊔V)^n≤W:=by
 induction n generalizing W with
 | zero=>simpa using h 0 0 rfl
 | succ n ih=>
  rw[join_succ]
  refine sup_le (by simpa using h (n+1) 0 rfl) ?_
  have hq:∀i j:ℕ,i+j=n→U^i*V^j ≤
    ⨆ k∈range (n+1),U^k*V^(n-k):=by
   intro i j e
   rw[show j=n-i by omega]
   exact le_iSup₂_of_le i (mem_range.mpr (by omega)) le_rfl
  refine le_trans (mul_le_mul' (le_refl V) (ih hq)) ?_
  rw[Submodule.mul_iSup]
  refine iSup_le fun i=> ?_
  rw[Submodule.mul_iSup]
  refine iSup_le fun hi=> ?_
  rw[mul_left_comm,←pow_succ']
  have:=mem_range.mp hi
  exact h _ _ (by omega)
theorem join_double(hu:U^n≤W)(hv:V^n≤W):
  (U⊔V)^(n+n)≤W*(U⊔V)^n:=by
 apply join_induct
 intro i j h
 rcases le_total n i with he|he
 · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le he
   rw[pow_add,mul_assoc]
   refine mul_le_mul' hu ?_
   rw[show n=k+j by omega]
   rw[pow_add]
   exact mul_le_mul' (pow_le_pow_left' le_sup_left _) (pow_le_pow_left' le_sup_right _)
 have hj:n≤j:=by omega
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
 rw[mul_comm,pow_add,mul_assoc]
 refine mul_le_mul' hv ?_
 rw[show n=k+i by omega,pow_add]
 exact mul_le_mul' (pow_le_pow_left' le_sup_right _) (pow_le_pow_left' le_sup_left _)
theorem pow_into(hu:Good U)(hv:Good V)(hw:Good W)(h:U^n≤W)(h':V^n≤W)
  (k:ℕ):(U⊔V)^(k*n)≤W^(k+1):=by
 induction k with
 | zero=>simpa using Submodule.one_le.mpr hw.1
 | succ k ih=>
  cases k with
  | zero=>
   rw[Nat.zero_add,one_mul,pow_succ W,pow_one]
   apply join_induct
   intro i j hij
   exact mul_le_mul' ((power_inc hu.1 (show i≤n by omega)).trans h)
    ((power_inc hv.1 (show j≤n by omega)).trans h')
  | succ k=>
   rw[show(k+1+1)*n=n+n+k*n by ring,pow_add]
   refine le_trans (mul_le_mul' (join_double h h') le_rfl) ?_
   rw[mul_assoc,←pow_add,show n+k*n=(k+1)*n by ring,pow_succ' W]
   exact mul_le_mul' le_rfl ih
end
variable[Finite ι][Infinite K]
theorem strip(hl:ProperList l)(hd:dim P≤l.length+1)
  (ha:Good A)(hb:Good D)(h:∀i:ℕ,A^(i*n)≤D^(i+1)):
  n*mixed P (A::l)≤ mixed P (D::l):=by
 by_contra! h₀
 obtain⟨i,hi⟩:=exists_nat_gt (mixed P (D::l)/(n*mixed P (A::l)-mixed P (D::l)))
 rw[div_lt_iff₀ (sub_pos.mpr h₀)] at hi
 have ht:=mixed_mono hl hd (ha.pow _) (hb.pow _) (h i)
 rw[mixed_pow hl hd ha,mixed_pow hl hd hb] at ht
 push_cast at ht
 linarith only[ht,hi]
theorem diff_price{x y:L}{U V:Submodule K L}
  (hl:ProperList l)(hd:dim P≤l.length+1)
  (ha:Good U)(hb:Good V)(hw:Good D)(hx:x∈U)(hy:y∈V)
  (h:U^n≤D)(h':V^n≤D):
  n*mixed P (varied K (x-y)::l)≤ mixed P (D::l):=by
 have hg:varied K (x-y)≤U⊔V:=by
  apply Submodule.span_le.mpr
  rintro _ (rfl|hr)
  · exact Submodule.mem_sup_left ha.1
  rw[Set.mem_singleton_iff] at hr
  rw[hr];exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
 exact strip hl hd (varied_good _) hw fun k=>
  (pow_le_pow_left' hg _).trans (pow_into ha hb hw h h' k)
end
/- AtlasThrough71 -/
section
open Iris71.Geo.Ruling
variable{f:MvPolynomial ι K}{x:ι→K}
variable{S:List (Ideal (MvPolynomial ι K))}{l₀:List (MvPolynomial ι K)}
variable[Finite ι][Infinite K]
theorem through(hp:P.IsPrime)(hd:dim P=n+1)(h:Divisor P f n S)
  (hx:x∈zeroLocus K P)(hz:aeval x f=0):
  ∃J∈S,x∈zeroLocus K J:=by
 have hh:=h.germs _ _ (probe_order (thick_one.mpr hz))
 by_contra! hn
 have he:(S.map ((probe x).mass n)).sum=0:=by
  apply List.sum_eq_zero
  intro t ht
  obtain⟨J,hj,rfl⟩:=List.mem_map.mp ht
  exact probe_away (hn J hj)
 rw[he,Nat.cast_one,one_mul] at hh
 exact not_le.mpr zero_lt_one ((probe_lower hp hd hx).trans hh)
structure Sliced(P:Ideal L) (n:ℕ) (l₀:List L) (S:List (Ideal L)):Prop where
 has:∀J∈S,J.IsPrime∧P≤J∧dim J=n∧ ∀f∈l₀,f∈J
 covers:∀x∈zeroLocus K P,(∀f∈l₀,aeval x f=0) →
  (∃J∈S,x∈zeroLocus K J) ∨
  ∃J:Ideal L,J.IsPrime∧P≤J∧n<dim J∧(∀f∈l₀,f∈J)∧x∈zeroLocus K J
 bound:∀r:List (Submodule K L),ProperList r→ r.length=n →
  (S.map (fun J=>mixed J r)).sum≤ mixed P (l₀.map (varied K) ++ r)
theorem proper_varied(l:List L):ProperList (l.map (varied K)):=by
 intro D h
 obtain⟨x,_,rfl⟩:=List.mem_map.mp h
 exact varied_good _
theorem proper_append{l r:List (Submodule K L)}(hl:ProperList l)(hr:ProperList r):
  ProperList (l++r):=fun _ h=>(List.mem_append.mp h).elim (hl _) (hr _)
theorem flat_sum{T:Type}(S:List T)(f:T→ List T)(g:T→ℚ):
  ((S.flatMap f).map g).sum=(S.map (fun i=>((f i).map g).sum)).sum:=by
 induction S with
 | nil=>rfl
 | cons a l ih=>simp only[List.flatMap_cons,List.map_append,List.sum_append,ih,
   List.map_cons,List.sum_cons]
end
end
end Atlas71.Multi.External
end
end
end
