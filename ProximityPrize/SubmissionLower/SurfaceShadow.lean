import ProximityPrize.SubmissionLower.SurfaceOrbit
import ProximityPrize.SubmissionLower.SurfaceElim
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

theorem plane_eq {I : Ideal (MvPolynomial (Fin 3) E)} {H : MvPolynomial (Fin 3) E}
    (hd : dim I = 2) (h : Prime H) (hm : H ∈ I) : Ideal.span {H} = I := by
  have hi := Ideal.isPrime_span_singleton_of_prime h
  have hdim := natDegree_affineHilbertPolynomial_span_singleton_add_one h.ne_zero hi.ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hdim
  have he : dim (Ideal.span {H}) = 2 := Nat.succ.inj hdim
  have hl := (Ideal.span_singleton_le_iff_mem I).mpr hm
  refine le_antisymm hl ?_
  intro g hg
  by_contra hn
  have hu := sup_le hl ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have hx := (natDegree_affineHilbertPolynomial_le_of_le hu).trans (cut_drop hi hn)
  change dim I ≤ dim (Ideal.span {H})-1 at hx
  omega

theorem remove {I : Ideal (MvPolynomial (Fin 3) E)} (hi : I.IsPrime) (hd : dim I = 2)
    {H : MvPolynomial (Fin 3) E} (hn : H ≠ 0) :
    ∃ L, L ∣ H ∧ L ∉ I ∧ ∀ J : Ideal (MvPolynomial (Fin 3) E), J.IsPrime → dim J = 2 →
      H ∈ J → L ∉ J → I = J := by
  induction H using WellFounded.induction (measure totalDegree).wf with
  | h H ih =>
    by_cases hh : H ∈ I
    · obtain ⟨f,hf,hp,g,rfl⟩ := prime_at hi hh hn
      have hne := right_ne_zero_of_mul hn
      have hpos : 0 < f.totalDegree := by
        by_contra! he
        have hu : f.vars = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          exact mem_vars_iff_degreeOf_ne_zero.mp hi
            (Nat.eq_zero_of_le_zero ((degreeOf_le_totalDegree ..).trans he))
        have he' := vars_eq_empty_iff_eq_C.mp hu
        have hne : f.coeff 0 ≠ 0 := fun h => hp.ne_zero (he'.trans (by rw [h,map_zero]))
        apply hp.not_isUnit
        rw [he']
        exact (isUnit_iff_ne_zero.mpr hne).map _
      have hlt : g.totalDegree < (f*g).totalDegree := by
        rw [totalDegree_mul_of_isDomain hp.ne_zero hne];omega
      obtain ⟨L,hL,hL',he⟩ := ih g hlt hne
      refine ⟨L,dvd_mul_of_dvd_right hL _,hL',fun J hj hd' hfg hLJ => ?_⟩
      rcases hj.mem_or_mem hfg with h|h
      · exact (plane_eq hd hp hf).symm.trans (plane_eq hd' hp h)
      exact he _ hj hd' h hLJ
    exact ⟨H,dvd_refl _,hh,fun _ _ _ h h' => (h' h).elim⟩

theorem charge {w : Coord → ℕ} {a b k : ℕ} (hQ : WeightCap w a Q) (hF : WeightCap w b F)
    (hne : (roll E 3 Q).resultant (roll E 3 F) ≠ 0)
    {L : MvPolynomial (Fin 3) E} (hl : L ∣ (roll E 3 Q).resultant (roll E 3 F))
    (ht : (roll E 3 Q).natDegree*b + (roll E 3 F).natDegree*a ≤ k) :
    WeightCap w k (Projection.lower E L) := by
  have hc := price (roll_cap hQ) (roll_cap hF)
  let u := fun i : Fin 3 => w i.castSucc
  have hu : weightedTotalDegree u ((roll E 3 Q).resultant (roll E 3 F)) ≤ k :=
    Finset.sup_le_iff.mpr (hc.mono ht)
  have h₁ : WeightCap u k L := Finset.sup_le_iff.mp
    ((weightedTotalDegree_le_of_dvd u hl hne).trans hu)
  refine h₁.substitute (Projection.lower E).toRingHom ?_ ?_
  · intro c
    change WeightCap w 0 (rename Fin.castSucc (C (σ:=Fin 3) c))
    rw [rename_C];exact WeightCap.const _
  intro i
  change WeightCap w (w i.castSucc) (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw [rename_X];exact WeightCap.var _

theorem separate [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 96 ≤ s) (hmax : s ≤ 420) (hv : 96 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 2*(b-1) ≤ s) (hb' : b ≤ 210) (hw : w ≤ 90) (hws : 33*v ≤ 20*s+19) (hwv : 2*(w-3)+1 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 7652) (hfw : WeightCap Fin.val 3284 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 1380 ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 3284 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1380 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 1380*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
