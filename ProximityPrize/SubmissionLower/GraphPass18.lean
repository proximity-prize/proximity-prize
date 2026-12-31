import ProximityPrize.SubmissionLower.QuinticTangent18
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.TrialChoice
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticRelation
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
open Koala73.Protocol
variable{T U:Finset K}{y₀:K→J→E}
 {P:Ideal (Poly E)}{price:ℚ}{w₀ b₀:ℕ}
 {V:ℕ→ Poly E}
structure Extra(d:Derivation ℤ E E) (y₀:K→J→E) (T:Finset K)
  (V:ℕ→ Poly E)(W₀:ℕ:=46):Prop where
 live:∃i:ℕ,0< i∧i<9∧V i≠0
 ordinary:∀i<9,(V i).totalDegree≤97
 index:∀i<9,WeightCap Fin.val (W₀-3*i) (V i)
 value:∀z∈T,(∑i∈range 9,(-d (y₀ z 3))^i*eval (y₀ z) (V i))=0
def Budget(B:Box J)(l s v c:ℕ)(d:Derivation ℤ E E)(y₀:K→J→E)
  (T:Finset K):Prop:=
 (270≤c∧(v=62→275≤c))∨(48500≤c*s∧ ∃W₀,46≤W₀∧500*W₀≤c*v∧ ∃V,Extra d y₀ T V W₀)
theorem Budget.sub(h:Budget B l s v c d y₀ T)(hu:U⊆T):
  Budget B l s v c d y₀ U:=by
 rcases h with ha|⟨hs,W₀,hw,hv,V,hV⟩
 · exact Or.inl ha
 exact Or.inr ⟨hs,W₀,hw,hv,V,hV.live,hV.ordinary,hV.index,fun z hz=>hV.value z (hu hz)⟩
theorem regular_num{x:J→E}(h:(mover d R).Regular d x):
  eval x (num d R)=(-d (x 3))*eval x (sep R):=by
 have hn:=h.unit
 change eval x (sep R*sep R)≠0 at hn
 rw[map_mul] at hn
 have hv:=h.velocity 3
 change eval x (sep R*field d R 3)=eval x (sep R*sep R)*d (x 3) at hv
 simp only[field,after,lt_self_iff_false,dite_false,ite_true,mul_zero,zero_sub,map_mul,map_neg] at hv
 have hh:=mul_left_cancel₀ (left_ne_zero_of_mul hn) (by
  rw[←mul_assoc]
  exact hv:eval x (sep R) * -eval x (num d R) =
   eval x (sep R)*(eval x (sep R)*d (x 3)))
 rw[neg_mul,mul_comm (d (x 3)),←hh,neg_neg]
theorem vanish{W₀:ℕ}(h:Extra d y₀ T V W₀)
  (hh:Heavy B (base Q) T y₀ s v l price m)(he:Speeds B l s v)
  (hm:12000≤ m)(hs:s≤588)
  (hz:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(mover d R).Regular d (y₀ z))
  (hr:Room B l Q (sep R) (num d R) (last R))[Q.IsPrime]:
  (∑i∈range 9,pole Q^i*up Q (V i))=0:=by
 let G:=fun i:ℕ=>num d R^i*sep R^(8-i)*V i
 have hd:(num d R).totalDegree≤303:=(total_of_cap (hz.num_bounds d).1).trans (by omega)
 have hd':(sep R).totalDegree≤303:=(total_of_cap hz.sep_bounds.1).trans (by omega)
 have hx:(∑i∈range 9,G i).totalDegree≤2521:=by
  refine totalDegree_finsetSum_le fun i hi=> ?_
  have hi':=mem_range.mp hi
  have hu:=h.ordinary i hi'
  have h₁:=(totalDegree_pow (num d R) i).trans (Nat.mul_le_mul_left i hd)
  have h₂:=(totalDegree_pow (sep R) (8-i)).trans (Nat.mul_le_mul_left _ hd')
  unfold G
  exact(totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add h₁ h₂)) hu).trans
   (by omega))
 have hg:(∑i∈range 9,G i)∈base Q:=by
  apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sum]
  convert congrArg (fun t=>t*eval (y₀ z) (sep R)^8) (h.value z hz) |>.trans (zero_mul _) using 1
  rw[sum_mul]
  refine sum_congr rfl fun i hi=> ?_
  have hu:=mem_range.mp hi
  simp only[G,map_mul,map_pow,regular_num (hreg z hz),mul_pow]
  conv_rhs=>rhs;rw[show 8=i+(8-i) by omega,pow_add]
  ring
 have hp:up Q (∑i∈range 9,G i)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hg
 apply mul_left_cancel₀ (pow_ne_zero 8 hr.nonzero)
 rw[mul_zero,mul_sum,←hp]
 simp only[up,map_sum]
 refine sum_congr rfl fun i hi=> ?_
 have hu:=mem_range.mp hi
 change _=up Q (num d R^i*sep R^(8-i)*V i)
 have ht:up Q (num d R^i*sep R^(8-i)*V i) =
   up Q (num d R)^i*up Q (sep R)^(8-i)*up Q (V i):=by simp only[up,map_mul,map_pow]
 rw[ht,←hr.graph,mul_pow]
 change up Q (sep R)^8*(pole Q^i*up Q (V i))=_
 conv_lhs=>lhs;rw[show 8=i+(8-i) by omega,pow_add]
 ring
theorem reduce_sum{f:ℕ→Ext E ⧸ Q}
  (hh:∀i<9,f i∈level B l Q c)(hl:∃i<9,f i≠0)
  (h:(∑i∈range 9,pole Q^i*f i)=0):Relation B l Q c:=by
 let L:=(range 9).filter (fun i=>f i≠0)
 obtain⟨i,hi,hl⟩:=hl
 have hn:L.Nonempty:=⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩⟩
 let q:=L.max' hn
 obtain⟨hq,hne⟩:=mem_filter.mp (max'_mem L hn)
 change f q≠0 at hne
 have hq':q<9:=mem_range.mp hq
 have hs:(∑i∈range (q+1),pole Q^i*f i)=0:=by
  rw[←h]
  apply sum_subset (range_mono (by omega))
  intro j hj hqj
  have h₀:f j=0:=by
   by_contra hb
   exact hqj (mem_range.mpr (Nat.lt_succ_of_le (le_max' L j (mem_filter.mpr ⟨hj,hb⟩))))
  rw[h₀,mul_zero]
 rw[sum_range_succ] at hs
 have hq₀:0<q:=by
  by_contra! h
  rw[show q=0 by omega] at hs hne
  exact hne (by simpa using hs)
 refine⟨q,hq₀,by omega,f q,hh q hq',hne,fun j=> -f j,
  fun j hj=>Submodule.neg_mem _ (hh j (by omega)),?_⟩
 refine(eq_neg_of_add_eq_zero_left ((add_comm ..).trans hs)).trans ?_
 rw[←sum_neg_distrib]
 exact sum_congr rfl fun j _=>(mul_neg (pole Q^j) (f j)).symm
end Aster71.Pole
end
end UnitQuinticRelation
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticBudget
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
open Koala73.Protocol
variable{T U:Finset K}{y₀:K→J→E}
 {P:Ideal (Poly E)}{price:ℚ}{w₀ b₀:ℕ}
 {V:ℕ→ Poly E}
variable{W₀:ℕ}
theorem low_index(hw₀:46≤W₀){i:J}(h:active F i)(hw:WeightCap Fin.val (W₀-3) F):
  WeightCap Fin.val (W₀-4+i.val) F:=by
 by_cases hu:i=0
 · subst i
   intro a ha
   rw[Finsupp.weight_eq_sum]
   have he (j:J):a j•j.val=0:=by
    by_cases hj:a j=0
    · simp[hj]
    have h':=h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
    simp[show j=0 by omega]
   exact(sum_eq_zero fun j _=>he j).le.trans (Nat.zero_le _)
 exact hw.mono (by omega)
theorem low_driver[CharP E 2130706433](hw₀:46≤W₀)(h:Extra d y₀ T V W₀)
  (hh:Heavy B (base Q) T y₀ s v l price m)(he:Speeds B l s v)
  (hm:12000≤ m)(hj:∀z∈T,Aligned d (y₀ z) 3)
  (hz:∀i<9,up Q (V i)=0):
  ∃F,Law F 3 97 (W₀-1)∧F∈base Q∧pderiv 3 F∉base Q:=by
 obtain⟨i,hi,hi',hv⟩:=h.live
 have h₀:V i∈base Q:=show inc E (V i)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp (hz i hi')
 have hn:=has_variable hh.prime.ne_top h₀ hv
 let a:=(V i).vars.max' hn
 have ha:a∈(V i).vars:=max'_mem _ _
 have hx:active (V i) a:=fun _ h=>le_max' _ _ h
 have hlaw:Law (V i) a 97 (W₀-4+a.val):=
  ⟨h.ordinary i hi',low_index hw₀ hx ((h.index i hi').mono (by omega)),hx⟩
 obtain⟨G,k',t,hG,_,h₁,h₂,h₃,h₄⟩:=
  hlaw.trace ha (Derived.base (d:=d) (H:=V i)) (by decide:97<2130706433) hh.prime.ne_top h₀
 obtain⟨F,z,hF,hF',_,hmem,hunk⟩:=hh.prolonged he hj (by omega) hG h₂ h₃ h₄
 exact⟨F,⟨hF.ordinary,hF.index.mono (by omega),hF.upper⟩,hmem,hunk⟩
theorem second_relation(hh:Heavy B (base Q) T y₀ s v l price m)(he:Speeds B l s v)
  (hm:12000≤ m)(hs:s≤588)(hj:∀z∈T,Aligned d (y₀ z) 3)
  (hz:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(mover d R).Regular d (y₀ z))
  (hr:Room B l Q (sep R) (num d R) (last R))[Q.IsPrime]
  (hs':48500≤c*s)(hw₀:46≤W₀)(hv':500*W₀≤c*v)
  (hf:Law F 3 97 (W₀-1))(hf':F∈base Q)(hp:pderiv 3 F∉base Q):
  Relation B l Q c:=by
 have ho:WeightCap (fun _=>1) 97 F:=WeightCap.of_total hf.ordinary
 have hx:WeightCap (fun _=>1) 97 (shift3 d F):=
  dr_cap (n:=97) (c:=0) d _ _ WeightCap.one (after_one 3) ho
 have hy:WeightCap Fin.val W₀ (shift3 d F):=by
  rw[show W₀=W₀-1+1 by omega]
  exact dr_cap (n:=W₀-1) (c:=1) d _ _
   (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hf.index
 have h₀:up Q (pderiv 3 F)∈level B l Q c:=
  level_of_cap he (ho.pd 3) (hf.index.pd 3) (by omega) (by omega)
 have h₁:up Q (shift3 d F)∈level B l Q c:=
  level_of_cap he hx hy hs' hv'
 refine simple_relation h₀ h₁ (fun e=>hp (show inc E (pderiv 3 F)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp e)) ?_
 have hd:(num d R).totalDegree≤303:=(total_of_cap (hz.num_bounds d).1).trans (by omega)
 have hd':(sep R).totalDegree≤303:=(total_of_cap hz.sep_bounds.1).trans (by omega)
 let H:=num d R*pderiv 3 F-sep R*shift3 d F
 have hb:H.totalDegree≤400:=by
  refine(totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact(totalDegree_mul _ _).trans ((Nat.add_le_add hd (total_of_cap (ho.pd 3))).trans (by omega))
  exact(totalDegree_mul _ _).trans (Nat.add_le_add hd' (total_of_cap hx))
 have hg:H∈base Q:=by
  apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
  intro z ht
  have hu:=(hj z ht).trimmed
  rw[freeze_full] at hu
  have hl:=Implicit.correction d (after 3) F 3 (y₀ z) hu
   (by rw[←aeval_eq_eval];exact hh.sites z ht F hf')
  rw[show(after 3 3:Poly E)=0 by simp[after],map_zero,zero_sub] at hl
  rw[thick_one,aeval_eq_eval]
  unfold H
  rw[map_sub,map_mul,map_mul,regular_num (hreg z ht),hl]
  ring
 have ht:up Q (num d R)*up Q (pderiv 3 F) =
   up Q (sep R)*up Q (shift3 d F):=by
  have h':up Q H=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hg
  simpa only[H,up,map_sub,map_mul,sub_eq_zero] using h'
 rw[←hr.graph,mul_comm (pole Q),mul_assoc] at ht
 exact mul_left_cancel₀ hr.nonzero ht
theorem Budget.relation[CharP E 2130706433](h:Budget B l s v c d y₀ T)
  (hh:Heavy B (base Q) T y₀ s v l price m)(he:Speeds B l s v)
  (hm:12000≤ m)(hs:s≤588)(hj:∀z∈T,Aligned d (y₀ z) 3)
  (hz:Data R (s/2) ((v+1)/2))
  (hreg:∀z∈T,(mover d R).Regular d (y₀ z))
  (hr:Room B l Q (sep R) (num d R) (last R))[Q.IsPrime]
  (hs₀:76≤ s)(hv₀:v=62∨v=76∨v=84∨95≤v):
  Relation B l Q c:=by
 rcases h with ha|⟨hs',W₀,hw₀,hv',V,h⟩
 · have h₀:270≤c:=ha.1
   have h₁:500*(s/2+1)≤c*s:=by
    exact(show 500*(s/2+1)≤270*s by omega).trans (Nat.mul_le_mul_right _ h₀)
   have h₂:500*((v+1)/2+3)≤c*v:=by
    by_cases h:v=62
    · exact(show 500*((v+1)/2+3)≤275*v by omega).trans (Nat.mul_le_mul_right _ (ha.2 h))
    exact(show 500*((v+1)/2+3)≤270*v by omega).trans (Nat.mul_le_mul_right _ h₀)
   exact simple_relation (level_of_cap he hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega))
    (level_of_cap he (hz.num_bounds d).1 (hz.num_bounds d).2 h₁ h₂) hr.nonzero hr.graph
 by_cases hl:∃i<9,up Q (V i)≠0
 · refine reduce_sum ?_ hl (vanish h hh he hm hs hz hreg hr)
   intro i hi
   exact level_of_cap he (WeightCap.of_total (h.ordinary i hi)) (h.index i hi) hs' (by omega)
 push Not at hl
 obtain⟨F,hF,hm',hp⟩:=low_driver hw₀ h hh he hm hj hl
 exact second_relation hh he hm hs hj hz hreg hr hs' hw₀ hv' hF hm' hp
end Aster71.Pole
end
end UnitQuinticBudget
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticCut
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Aster71.Trace
theorem graph_costs{δ₁:ℕ}(hδ:108≤δ₁){r:MidRate}{l:ℕ}(hc:r.c+1≤117879):
  ((r.c+1:ℚ)/l)*(20000/l)≤(1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 ∧
  (1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2+((r.c+1:ℚ)/l)*(161/l)≤(1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 ∧
  (1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2+((r.c+1:ℚ)/l)*(2/l)≤(1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117879:=by exact_mod_cast hc
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 all_goals have hδ':(108:ℚ)≤δ₁:=by exact_mod_cast hδ
 all_goals linarith only[hh,hδ']
end Aster71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
/-- Persistence on a curve forced by a cut on the derivative graph. -/
def GraphCut(δ₁:ℕ)(B₀:Box Coord)(j₀:K→ Coord→E)(l s v₀:ℕ)
  (d:Derivation ℤ E E)(b:f.MidBasis)(ι:K →+* E)(u:E)(n:ℕ)(r:MidRate):Prop:=
 ∀(R:Pole.Driver E) (G:Ideal (MvPolynomial Coord E)) (T:Finset K),
  Pole.Data R (s/2) ((v₀+1)/2) →
  G.IsPrime→dim G=2→ Pole.sep R∉G →
  (∀Q,Q.IsPrime→ Pole.base Q=G →
   Pole.Room B₀ l Q (Pole.sep R) (Pole.num d R) (Pole.last R)→ Pole.Relation B₀ l Q δ₁) →
  (∀z∈T,j₀ z∈zeroLocus E G) →
  (∀z∈T,eval (j₀ z) (Pole.sep R)≠0) →
  (∀z∈T,(Pole.mover d R).Regular d (j₀ z)) →
  JetData f ι u d j₀ T 3 n →
  (Pole.mover d R).mid_check d b ι u n r.x∉G →
  ¬ Cap (load G T j₀ (fun _=>1)) 2 (((1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
  ∃D,G≤D∧Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500 ∧
   Still ((Pole.mover d R).differential d) D (540*(r.x-18850))
    ((Pole.mover d R).mid_check d b ι u n r.x)
end Aster71
end
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {D A F:Poly E}{R:Driver E}{P Q:Ideal (Ext E)}{g:Ext E}
 {x:J→E}{s v e l i t n N:ℕ}{B:Box J}
 {T:Finset K}{j:K→J→E}{r:MidRate}
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
theorem graph_load(he:eqn D A∈Q)(hd:∀z∈T,eval (j z) D≠0):
  load Q T (liftPoint D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,local_size he (hd z hz)]
theorem graph_inj(D A:Poly E)(hj:Set.InjOn j (T:Set K)):
  Set.InjOn (liftPoint D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem lift_order
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0)(ht:0<t)(hn:0<N)
  (hf:F∈thick x t)(A:Poly E):
  g∈Q⊔thick (liftPoint D A x) (t*N):=by
 let y:=liftPoint D A x
 let I:=Q⊔thick y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply inc_thick
  change F^N∈thick x (t*N)
  rw[thick_eq_pow,pow_mul]
  rw[thick_eq_pow] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,inc_eval]
  exact pow_ne_zero _ hv
 refine cancel_jet (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem lift_proper(hp:Q.IsPrime)(hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem lift_section(he:eqn (sep R) (num d R)∈Q)
  (hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨95≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t)(hf:∀z∈T,F∈thick (j z) t):
  ∃g,(chart B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>lift_order hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
theorem cost_surface{δ₁:ℕ}(hl:0<l){x y:ℚ}(hx:0≤x)(hy:y≤(64013+380*(δ₁:ℚ))*x):
  (75957/(500*l:ℚ))*(75417/(500*l:ℚ))*y≤(1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2*x:=by
 field_simp
 linarith only[hx,hy,mul_nonneg (Nat.cast_nonneg (α:=ℚ) δ₁) hx]
theorem cost_curve(hl:0<l){x y:ℚ}(hx:0≤x)(hy:251*x≤y):
  37500/(l:ℚ)*x≤75957/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem pay_surface(hl:0<l)(ht:n+1≤75417*t):
  (75957/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((75957/(500*l:ℚ))*(75417/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤75417*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem pay_curve(hl:0<l)(ht:n+1≤75957*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(75957/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤75957*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive{δ₁:ℕ}(hr:Relation B l Q δ₁)(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨95≤v)
  (h:Room B l Q (sep R) (num d R) (last R))(hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2)(hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)(hne:F∉base Q)
  (ht:0<t)(ht':n+1≤75417*t)(hf:∀z∈T,F∈thick (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   (((1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((75957/(500*l:ℚ))*coeff (chart B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 have hu:RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (75957/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
 rw[graph_load he hD] at hc
 exact hex (cap_mono hc (fun _=>le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hr hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨95≤v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((75957/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F)(ht:0<t)
  (ht':n+1≤75957*t)(hf:∀z∈T,F∈thick (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=curve_cut (v:=fun _=>t*(500*l)*1) (graph_inj _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz=>by simpa using hg' z hz)
 rw[load_scale (w:=fun _=>1)] at hc
 apply hex
 refine cap_cancel hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)
theorem project_trace(hs:Speeds B l s v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((75957/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)):
  Trace B (base Q) (incident (base Q) T j) j l s v 37500:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:incident Q T (liftPoint (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=mem_incident.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,inc_eval] at hv
   exact hv
  apply hex
  rw[←load_incident Q,hm]
  exact load_unit hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(graph_dimension hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono incident_sub,fun z hz=>(mem_incident.mp hz).2,?_⟩
 rw[load_incident]
 intro hx
 apply hex
 rw[graph_load he hD]
 exact cap_mono hx (fun _=>le_rfl)
  (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem graph_cut{δ₁:ℕ}(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨95≤v)
  (hr:r.Valid b.d)(hmax:r.surface≤75417)(hn:2*r.x≤n):
  GraphCut δ₁ B j l s v d b ι u n r:=by
 intro R G T hdata hp hd hsep hrel _hsite hD hreg hj hcheck hex
 obtain⟨Q,hq,hbase,he⟩:=graph_exists hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(graph_dimension hq he hsep).symm.trans hd
 have hh:=room hs hs' hv hdata hsep he
 have ht:0<r.x-18850:=by
  obtain⟨_,hx,_⟩:=hr.bounds
  omega
 have hcost:r.wt b.d+1≤75417*(r.x-18850):=
  ((show r.wt b.d<r.surface*(r.x-18850) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18850:ℕ)=δ at ht hcost ⊢
 have hvan:=hj.mid_check hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  expensive (hrel Q hq hbase hh) hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht hcost hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi
end Aster71.Pole
end
end UnitQuinticCut
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def cutPocket:Cuts:=⟨58,69,95,105,117,138,by decide,by decide,by decide,by decide⟩
theorem PocketVolumeA:Tilt.volume 540 235 58 105 117 681 132145 (401*178295-0)=4384648700493490:=
 facetVolume Dp Dp Dp Kq
theorem PocketVolumeB:Tilt.volume 540 235 69 95 138 681 132145 (401*178295-0)=4585140569333480:=
 facetVolume Dp Dp Dp Kq
theorem PocketVolumeI:Tilt.volume 540 235 58 95 117 681 132145 (401*178295-0)=4326494155888515:=
 facetVolume Dp Dp Dp Kq
theorem PocketVolume:volume 540 235 cutPocket 681 132145 (401*178295-0)=4643295113938455:=by
 have h:=volumeSplit 540 235 cutPocket 681 132145 (401*178295-0)
 rw[show cutPocket.z=58 from rfl,show cutPocket.zBound=69 from rfl,
  show cutPocket.p=95 from rfl,show cutPocket.P=105 from rfl,
  show cutPocket.r=117 from rfl,show cutPocket.R=138 from rfl,
  PocketVolumeA,PocketVolumeB,PocketVolumeI] at h
 exact splitSolve h Kq
theorem nf59:Tilt.bill 540 235 58 105 117 681 401=16692022410:=by
 have hg:Guards 540 235 58 105 117 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 58 105 117 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=16692022410) (C:=858318490) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem nf6a:Tilt.bill 540 235 69 95 138 681 401=17452468459:=by
 have hg:Guards 540 235 69 95 138 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 69 95 138 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=17452468459) (C:=101444941) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem nf6b:Tilt.bill 540 235 58 95 117 681 401=16473294263:=by
 have hg:Guards 540 235 58 95 117 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 58 95 117 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=16473294263) (C:=778020653) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem nf58:bill 540 235 cutPocket 681 401=17671196606:=by
 have h:=billSplit 540 235 cutPocket 681 401
 rw[show cutPocket.z=58 from rfl,show cutPocket.zBound=69 from rfl,
  show cutPocket.p=95 from rfl,show cutPocket.P=105 from rfl,
  show cutPocket.r=117 from rfl,show cutPocket.R=138 from rfl,
  nf59,nf6a,nf6b] at h
 exact splitSolve h Kq
theorem rankPocket[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  10896950855191≤finrank k (vault pin msg 401 540 235 235 132145 (401*178295)):=
 facetBound (cutFrame:=cutPocket) pin msg hi Dp nf58 PocketVolume Kq
end Aster71.Bevel.Tilt.Mix
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def pocketRow(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧WeightCap Fin.val 235 F∧ShortEq k F∧ ∀x∈T,F∈thick (y x) j
def pocketWitness(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧WeightCap Fin.val 235 F∧ShortEq k F∧ ∀x∈T,eval (y x) F=0
theorem pocketRow.lower(h:pocketRow k T y a (j+1) F):pocketRow k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem pocketRow.diff(h:pocketRow k T y a (j+1) F):pocketRow k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx=>partial_thick 3 (h.2.2.2 x hx)⟩
 exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))
theorem pocketRow.extract(h:pocketRow k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  pocketWitness k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←thick_one]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem Supply.pocketAux(h:Supply T y a w a (pocketRow k T y a) σ)
  (hp:Prior D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(occupancy a w b u r t z a:ℚ)<σ):
  pocketWitness k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
theorem pocket_row(hf:F∈physical k 540 235 235 132145 n)
  (hn:n≤401*178295):ShortEq k (toE F):=by
 refine⟨F,775,401*178295+50*540,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem tier_pocket(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145)(j:ℕ):
  tier E ρ fam 401 540 235 j ≤
   Submodule.span E {F | pocketRow k fam.labels (fieldJet E ρ fam) 540 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  pocket_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>vault_order hF hdeg hz⟩
def pocketSum:ℚ:=10896950855191/46150
variable[CharP E 2130706433][Infinite E]
def pocket_supply(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132145):
  Supply fam.labels (fieldJet E ρ fam) 540 235 540
   (pocketRow k fam.labels (fieldJet E ρ fam) 540) pocketSum where
 spaces:=tier E ρ fam 401 540 235
 proper:=fun j _=>tier_stage ρ fam hdeg 401 540 235 j
 rows:=fun j _=>tier_pocket ρ fam hdeg j
 lower:=by
  have hr:=(Bevel.Tilt.Mix.rankPocket (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 401 540 235)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46150)
  unfold pocketSum
  rw[mul_div_cancel₀ _ (by decide:(46150:ℚ)≠0)]
  exact_mod_cast hr
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E}{x:Coord→E}{w:Coord→ℕ}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {a b c s v l m n:ℕ}
def dir(F G:MvPolynomial Coord E)(i:Coord):=
 if i=3 then 24*F else G*after 3 i
def engine(d:Derivation ℤ E E)(F G:MvPolynomial Coord E):Motion E Coord where
 D:=G*G
 R:=dr d G (dir F G) G+dr d G (dir F G) G
 v:=fun i=>G*dir F G i
 value:=0
theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩
theorem regular(h:Aligned d x 3)(hn:eval x G≠0)
  (he:24*eval x F=eval x G*d (x 3)):(engine d F G).Regular d x:=by
 have hv (i:Coord):eval x (dir F G i)=eval x G*d (x i):=by
  unfold dir
  split
  · subst i
    rw[eval_mul,map_ofNat,he]
  rename_i hi
  have hh:=h.trimmed i hi
  rw[freeze_full] at hh
  rw[eval_mul,hh]
 refine⟨?_,?_,?_⟩
 · exact show eval x (G*G)≠0 by rw[map_mul];exact mul_ne_zero hn hn
 · simp only[engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
 intro i
 simp only[engine,eval_mul,hv,mul_assoc]
structure Bounds(F G:MvPolynomial Coord E):Prop where
 first:WeightCap (fun _=>1) 233 F
 next:WeightCap Fin.val 103 F
 lead:WeightCap (fun _=>1) 232 G
 endCap:WeightCap Fin.val 99 G
theorem Bounds.one(h:Bounds F G)(d:Derivation ℤ E E)(hb:464≤ s):
  (engine d F G).Small (fun _=>1) s:=
 small d (a:=232) (b:=232) h.lead h.first le_rfl hb (by omega) (after_one 3)
theorem Bounds.idx(h:Bounds F G)(d:Derivation ℤ E E)(hb:199≤v):
  (engine d F G).Small Fin.val v:=
 small d (a:=99) (b:=100) h.endCap (h.next.mono Dp) Dp hb
  ((show(0:Coord).val≤199 by decide).trans hb) (after_index 3)
theorem Bounds.stream(h:Bounds F G)(hj:JetData f ι u d j T 3 n)
  (hc:Speeds B l s v)(hs:464≤ s)(hv:199≤v)
  (hn:∀z∈T,eval (j z) G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3)):
  OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d):=
 (engine d F G).onCurve (d:=d) (fun z hz=>regular (hj.aligned z hz) (hn z hz) (he z hz))
  hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
  (by rw[hc.first];exact h.one d hs) (by rw[hc.second];exact h.idx d hv)
  hc.horizontal hc.vertical
variable{basis:f.MidBasis}{r:MidRate}{I₀ P:Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed(h:Bounds F G)(hc:Speeds B l s v)(hs:464≤ s)
  (hv:199≤v):Allowed (B.chart E) G (1/(l:ℚ)):=by
 have hl:=hc.pos
 refine⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
 · rw[hc.first,one_mul]
   exact h.lead.mono (by omega)
 · rw[hc.second,one_mul]
   exact h.endCap.mono (by omega)
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
theorem Bounds.curves[CharP E 2130706433](h:Bounds F G)
  (hj:JetData f ι u d j T 3 n)(hc:Speeds B l s v)
  (hs:464≤ s)(hv:199≤v)(hg:G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3))
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) I₀ T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hG:G∈P
 · have hh:=has_variable hp.ne_top hG hg
   let i:=G.vars.max' hh
   have hi:i∈G.vars:=max'_mem _ _
   have hlaw:Law G i 232 99:=
    ⟨total_of_cap h.lead,h.endCap,fun _ ha=>le_max' _ _ ha⟩
   exact(hj.sub (Subset.refl _) (by omega:i≤3)).mid_curve hlaw hi (by decide:232<2130706433)
    hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
 rw[←load_incident,add_div]
 let S:=incident P T j
 have hi:S⊆T:=incident_sub
 have hz:∀z∈S,j z∈zeroLocus E P:=fun _ h=>(mem_incident.mp h).2
 apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
 let W:=S.filter fun z=>eval (j z) G≠0
 have hw:W⊆S:=filter_subset _ _
 have sub:=hj.sub (hw.trans hi) (le_refl 3)
 have hc':=h.stream sub hc hs hv (fun z hz=>(mem_filter.mp hz).2)
  (fun z hz=>he z (hi (hw hz)))
 refine hc'.mid_onPrime hr hn hl ?_ hp hd (fun z hz'=>hz z (hw hz'))
 simpa only[Motion.flow,eval_X,engine] using sub.values
def driver(F G:MvPolynomial Coord E):Pole.Driver E:=
 ⟨G,fun _=> -(24*F)⟩
theorem driver_mover(d:Derivation ℤ E E)(F G:MvPolynomial Coord E):
  Pole.mover d (driver F G)=engine d F G:=by
 have he:Pole.field d (driver F G)=dir F G:=by
  funext i
  by_cases hi:i=3
  · subst i
    simp[Pole.field,driver,Pole.sep,Pole.num,dir,after]
  simp[Pole.field,driver,Pole.sep,dir,hi]
 simp only[Pole.mover,Pole.vel,he,engine]
 rfl
theorem Bounds.data(h:Bounds F G)(hs:464≤ s)(hv:199≤v):
  Pole.Data (driver F G) (s/2) ((v+1)/2):=by
 refine⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d=> ?_⟩
 change WeightCap _ _ (-(24*F))∧WeightCap _ _ (-(24*F))
 rw[←neg_mul]
 have he: -(24:MvPolynomial Coord E)=C (-(24:E)):=by simp[map_ofNat]
 rw[he]
 exact⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Aster71.Contact.JointSeed.Fourth
namespace Aster71.Pole
open MvPolynomial Koala73.Geometry
theorem mover_normal{E:Type} [Field E](d:Derivation ℤ E E)(R:Driver E):
  Normal d (mover d R):=by
 change deriv d R (sep R*sep R)=(sep R*sep R)*(vel d R (sep R)+vel d R (sep R))
 rw[scaled,Derivation.leibniz]
 simp only[smul_eq_mul]
 ring
end Aster71.Pole
end
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem Heavy.graph_parallel(h:Heavy B P T j s v l a 20000)(hs:Speeds B l s v)
  (hu:s≤588)(hM:M.Small B.S s)(hN:N.Small B.S 604)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.ordinary_charge _) (t:=1) Dp ?_ ?_
  · have h₀:=total_of_cap (hN.denom.mul (hM.velocity i))
    have h₁:=total_of_cap (hM.denom.mul (hN.velocity i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
   mul_left_comm,sub_self]
 intro A
 unfold Motion.differential
 rw[dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.graph_trim[CharP E 2130706433]
  {δ₁:ℕ}(hδ:108≤δ₁)(hbudget:Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75417)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=62∨v₀=76∨v₀=84∨95≤v₀)(hs':s≤588)(tight:v₀<76→s≤548)
  (modeFee:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨(444≤ s∧199≤v₀))
  (graph:GraphCut δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 20000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤303)(hw:w₀≤132)
  {A₀:Pole.Driver E}(hdata:Pole.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(Pole.mover d A₀).Small B₀.S s)(h₂:(Pole.mover d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(Pole.mover d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:WeightCap Fin.val 235 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤303)(ha₁:w₁≤132)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117879:=by have:=hr.tight;omega
 let M:=Pole.mover d A₀
 have hM:Normal d M:=Pole.mover_normal d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (Pole.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (Pole.sep A₀*Pole.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(scalarMotion d R).Small B₀.S 604:=by
  rw[he.first];exact hLaw.first Dp (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 259:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.graph_implies_tangent he (p:=2130706433) Dp Dp
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.graph_parallel he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.excess
  apply load_unit hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hsG:(scalarMotion d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:Pole.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.sites y hy _ he')
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:GraphStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₂,hx,_⟩:=hr.bounds
 have hnc:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.coupled_check hh.prime (le_refl _) hmG hsG ht (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (Aster71.scalar_rate d R)
   (show M.value=(scalarMotion d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.graph_separate hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hsv hs hb' hw (by omega) modeFee hV hVd hVw hU' hmem
 have hgd:affineDegree G≤163620:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:303*540≤163620)
 have extra (h:v₀<76):s≤548∧affineDegree G≤148500:=by
  refine⟨tight h,(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_⟩
  have small:U.totalDegree≤275:=by have:=tight h;exact hu.ordinary.trans (by omega)
  exact_mod_cast (Nat.mul_le_mul small hVd).trans (by decide:275*540≤148500)
 have hpd:=active_partial (hdeg.trans_lt (by decide:303<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (graph_costs (l:=l) hδ hc).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hrel (Q:Ideal (MvPolynomial (Option Coord) E)) (hq:Q.IsPrime) (hb:Pole.base Q=G)
   (hr:Pole.Room B₀ l Q (Pole.sep A₀) (Pole.num d A₀) (Pole.last A₀)):
   Pole.Relation B₀ l Q δ₁:=by
  exact hbudget.relation (by rw[hb];exact hh:Heavy B₀ (Pole.base Q) T j₀ s v₀ l ((r.c+1:ℚ)/l) 20000)
   he Dp hs' hjet.aligned hdata hm hr (by omega) hv
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
  (fun z hz=>hh.sites z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd extra
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end Aster71
end
-- SweepReduced
set_option maxHeartbeats 163620
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
open Contact.JointSeed.Fourth
variable{X₀ Y₀:MvPolynomial Coord E}{c:ℚ}{w₂:ℕ}
theorem Heavy.pick_fast[CharP E 2130706433]
  (hh:Heavy B₀ G T j₀ s v₀ l c 20000)(he:Speeds B₀ l s v₀)
  (hj:JetData f ι u d j₀ T 3 n)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=62∨v₀=76∨v₀=84∨95≤v₀)(hd:NaturalDeriv k d)
  (hu:Law U 3 b₀ w₀)(hi:3∈U.vars)(hb':b₀≤303)(hw':w₀≤132)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)(hUg:U∈G)
  (mode:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨ ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0 ∧
   PolyBox k w₂ Y₀∧w₂≤1100000000∧464≤ s∧199≤v₀ ∧
   ∀z∈T,24*eval (j₀ z) X₀=eval (j₀ z) Y₀*d (j₀ z 3)):
  ∃(A₀:Pole.Driver E), ∃R L b₁ a,Law R 3 b₁ a∧b₁≤303∧a≤132 ∧
   R∈G∧pderiv 3 R∉G∧ShortEq k R ∧
   Pole.Data A₀ (s/2) ((v₀+1)/2)∧(Pole.mover d A₀).Small B₀.S s∧(Pole.mover d A₀).Small B₀.T v₀ ∧
   L∉G∧Tariff B₀ s v₀ L 2 ∧
   ∀z∈T,eval (j₀ z) L≠0→eval (j₀ z) (pderiv 3 R)≠0∧(Pole.mover d A₀).Regular d (j₀ z):=by
 have small (R:MvPolynomial Coord E) (b₁ a:ℕ) (hf:Law R 3 b₁ a)
   (hb₁:b₁≤303)(ha₁:a≤132)(hu₁:2*(b₁-1)≤ s)(hv₁:2*(a-3)+1≤v₀)(hmem:R∈G)(hunk:pderiv 3 R∉G)
   (hRk:ShortEq k R):
   ∃(A₀:Pole.Driver E), ∃R L b₁ a,Law R 3 b₁ a∧b₁≤303∧a≤132 ∧
   R∈G∧pderiv 3 R∉G∧ShortEq k R ∧
   Pole.Data A₀ (s/2) ((v₀+1)/2)∧(Pole.mover d A₀).Small B₀.S s∧(Pole.mover d A₀).Small B₀.T v₀ ∧
   L∉G∧Tariff B₀ s v₀ L 2 ∧
   ∀z∈T,eval (j₀ z) L≠0→eval (j₀ z) (pderiv 3 R)≠0∧(Pole.mover d A₀).Regular d (j₀ z):=by
  refine⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
   Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
  · rw[he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
  · rw[he.second,Pole.implicit_mover];exact hf.second (by omega)
  · rw[he.first];exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second];exact(hf.index.pd 3).mono (by omega)
  rw[Pole.implicit_mover]
  exact fun z hz hx=>⟨hx,(hj.aligned z hz).full_regular
   (by rw[←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
 rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
 · obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
    hh.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hUg
   exact small R b₀ a hf hb' (by omega) hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
 by_cases hY:Y₀∈G
 · have hm:=has_variable hh.prime.ne_top hY hy
   let i:=Y₀.vars.max' hm
   have hi':i∈Y₀.vars:=max'_mem _ _
   have hlaw:Law Y₀ i 232 99:=
    ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha=>le_max' _ _ ha⟩
   obtain⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩:=
    hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide:232<2130706433) hh.prime.ne_top hY
   obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=hh.prolonged he hj.aligned Dp hF h₂ h₃ h₄
   exact small R 232 a hf Dp (by omega) (by omega) (by omega) hmem hunk
    (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans Dp))
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hUg
 refine⟨driver X₀ Y₀,R,Y₀*pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
  hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hsf hvf,
  ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
 · rw[he.first,driver_mover];exact hh₁.one d hsf
 · rw[he.second,driver_mover];exact hh₁.idx d hvf
 · rw[he.first];exact(hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
 · rw[he.second];exact(hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
 rw[driver_mover]
 intro z hz hx
 rw[map_mul] at hx
 exact⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩
theorem JetData.graph_reduced[CharP E 2130706433]
  {δ₁:ℕ}(hδ:108≤δ₁)(hbudget:Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75417)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=62∨v₀=76∨v₀=84∨95≤v₀)(hs':s≤588)(tight:v₀<76→s≤548)
  (hu:Law U 3 b₀ w₀)(mode:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨ ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0 ∧
   PolyBox k w₂ Y₀∧w₂≤1100000000∧464≤ s∧199≤v₀ ∧
   ∀z∈T,24*eval (j₀ z) X₀=eval (j₀ z) Y₀*d (j₀ z 3))
  (hi:3∈U.vars)(hb':b₀≤303)(hw':w₀≤132)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤540∧WeightCap Fin.val 235 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117879:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.graph_costs (l:=l) hδ hc
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(20000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
  · exact((hj.mid_curve hu hi (by omega:b₀<2130706433) he (by omega) (by omega) hr
     (by omega) (by omega)).restrict hP)
  exact hh₁.curves (I₀:=P) hj he hsf hvf hy
   (fun z hz=>hrel z (hW hz)) hr (by omega) (by omega)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:(1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2≤(1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by linarith) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 20000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩:=
  hh₀.pick_fast he hj hsv hs hv hd' hu hi hb' hw' hU hu' hbase
   (mode.imp_right (by
    rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    exact⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun z hz=>h₇ z (hW hz)⟩))
 let S₀:=W₀.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hheavy:Heavy B₀ P S₀ j₀ s v₀ l C₀ 20000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 have modeFee:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨(444≤ s∧199≤v₀):=by
  rcases mode with h|⟨_,_,_,_,_,_,_,hs,hv,_⟩
  · exact Or.inl h
  exact Or.inr ⟨by omega,by omega⟩
 exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hsv hs hv hs' tight modeFee
  (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
  hdata h₁ h₂ (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
  hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk
end Aster71
end
end UnitQuinticSurface
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Graph geometry follows espitau #1015.
   The arbitrary prior, choice of speed and integer receipts are for 71.18. -/
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open Contact.JointSeed.Fourth
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {H D:MvPolynomial Coord E}{B:Box Coord}
 {b u n s r t z l v c m κ ε p q:ℕ}{bs:List ShiftBand18}
 {fam:Family}{T S:Finset K}{y:K→ Coord→E}
def nbm6(c:ℕ):=1486200000+8708000*c
structure GraphPass18(s v c:ℕ):Prop where
 ratio:33*v≤ s
 lower:188≤ s/20
 upper:s/20≤588
 tight:v<76→s/20≤548
 level:v=62∨v=76∨v=84∨95≤v
 cost:108≤c
def naY8(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E)(y:K→ Coord→E)(T:Finset K)(b u s v:ℕ):=
 (2*(b-1)≤ s/20∧2*(u-3)+1≤v) ∨
 ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0∧PolyBox k w₂ Y₀∧w₂≤1100000000 ∧
  464≤ s/20∧199≤v ∧
  ∀a∈T,24*eval (y a) X₀=eval (y a) Y₀*d (y a 3)
theorem naY8.sub{d:Derivation ℤ E E}(h:naY8 k d y T b u s v)
  (hs:S⊆T):naY8 k d y S b u s v:=by
 rcases h with h|⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
 · exact Or.inl h
 exact Or.inr ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun a ha=>h₇ a (hs ha)⟩
theorem nq4s(b u:ℕ)(hp:0<v)(hs:33*v≤ s):
  ∃B:Box Coord,Measure18 v B b u 120 s∧Speeds B 120 (s/20) v:=by
 have hv:0<20*v:=by omega
 have hd:6*(20*v)≤6*s:=by omega
 have h₀:=standard hv hd
 refine⟨scalarBox _ _ hv hd,⟨⟨h₀,?_,dvd_mul_right ..⟩,by decide,?_,?_⟩,
   h₀.first,h₀.second,by decide,by omega,hp,?_,?_⟩
 · change 6*(20*v)<6*s
   omega
 · change ((6*s:ℕ):ℚ)*20=120*s
   push_cast
   ring
 · change 6*(20*v)=120*v
   omega
 · change 120*(s/20)≤6*s
   omega
 · change 120*v≤6*(20*v)
   omega
theorem no6N(g:MidConcrete k fam y)
  (h:Incidence fam y H b u T)(hi:3∈H.vars)(hb:b≤303)(hu:u≤132)
  (hR:PolyBox k m H)(hm:m≤1100000000)
  (hx:pocketWitness k fam.labels y 540 H)
  (hPass:GraphPass18 s v c)(hMode:naY8 k g.d y T b u s v)
  (ho:Pole.Budget B 120 (s/20) v c g.d y T)
  (hg:Measure18 v B b u 120 s)(he:Speeds B 120 (s/20) v)
  {e:K→ℕ}(hcontact:∀a∈T,H∈thick (y a) (e a))(hw:0 < ∑a∈T,e a):
  B.Scene H T y e ((nbm6 c:ℚ)/(120:ℚ)^2) (117879/(120:ℚ)):=by
 have hj:=g.jets_at h.inside
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx
 have hc:g.rate.c+1≤117879:=by have:=g.rates.tight;omega
 have hn':=g.properties.length
 have hx':=g.rates.bounds.2.2.1
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have he':=g.rates.bounds.2.2.2.1
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hlaw:=(h.toTypeCap.model hg.toRoom).law
 rw[nbm6,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
 refine⟨h.prime,hg.toRoom.toStandard,hcontact,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.graph_reduced hPass.cost ho he hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling (by decide) (by decide)
    (he.vertical.trans hg.toRoom.flat.le) (by have:=hPass.ratio;omega) hPass.lower hPass.level hPass.upper hPass.tight
    hlaw hMode hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,fun a ha=>hv a (h.inside ha)⟩
 rcases hMode with ⟨hb',hu'⟩ | ⟨X₀,Y₀,w,hb',hg',hG,hq,hs',hv',hl⟩
 · exact(hj.mid_curve hlaw hi (p:=2130706433) (by omega) he hb' hu' g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
 exact(hb'.curves hj he hs' hv' hg' hl g.rates (by omega) (by omega)).mono
  (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
theorem nem9(g:MidConcrete k fam y)
  (mini:Supply fam.labels y 540 235 540 (pocketRow k fam.labels y 540) Contact.Entry.pocketSum)
  (hp:Prior D fam.labels y 144500 63000 r t z)
  (hD:∀x∈T,eval (y x) D≠0)
  (h:Incidence fam y H b u T)(hi:3∈H.vars)(hb:b≤303)(hu:u≤132)
  (hd:pderiv 3 H≠0)(ha:Accessible (Ideal.span {H}))
  (hR:PolyBox k m H)(hm:m≤1100000000)
  (hs:(occupancy 540 235 b u r t z 540:ℚ)<Contact.Entry.pocketSum)
  (hPass:GraphPass18 s v c)(hMode:naY8 k g.d y T b u s v)
  (ho:∀B:Box Coord,Pole.Budget B 120 (s/20) v c g.d y T)
  (hn:0<n)
  (hr:receipt18 v b u r t z n b b s (nbm6 c) κ ε p q bs):
  T.card<n:=by
 have hx:=mini.pocketAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap hd (h.coprime hD) (by decide) hs
 obtain⟨B,hg,he⟩:=nq4s b u (v:=v) (by have:=hPass.level;omega) hPass.ratio
 apply njA5 g.toMidSetup hp hD h.toTypeCap hd ha h.inside h.vanishes hn hr hg
 intro S hS hSn e hcontact hw
 have hne:S.Nonempty:=card_pos.mp (hSn.symm ▸ hn)
 have h':Incidence fam y H b u S:=⟨h.toTypeCap,hS.trans h.inside,hne,fun x hx=>h.vanishes x (hS hx)⟩
 exact no6N g h' hi hb hu hR hm hx hPass (hMode.sub hS) ((ho B).sub hS) hg he hcontact hw
end Aster71.Layers
end
end
