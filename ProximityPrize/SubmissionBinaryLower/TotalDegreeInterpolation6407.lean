import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open P64LineOrder
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

def TotalSurplus (F : ContactPoly (Polynomial K)) (w W s q T H m b J : ℕ) : Prop :=
  Fintype.card I*(Fintype.card (Seeds m s q T)+Fintype.card (Tests m s b J (T+s*H)))+
      Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-totalDegree F)) <
      Fintype.card (TotalSlots w W s q T J)+Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))

theorem interpolate_total {w W WF s q T H m b J : ℕ}
    (hw : 0<w) (hs : 1≤s) (hH : H≤T)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ i,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) := by
  classical
  let U := TotalSlots w W s q T J→K
  let V := Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H
  let L : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let primaryRows := (primary (fun _ : I => m) (fun _ => 2) x y fc).comp L
  let extraRows : (U×V)→ₗ[K](I→Tests m s b J (T+s*H)→K) :=
    LinearMap.pi (fun i => (equations F (x i) (y i) m b J (T+s*H)).comp
      ((extend w W s q T J).comp (LinearMap.fst K U V)))
  let rows := primaryRows.prod extraRows
  let out := LinearMap.fst K U V
  have hfc := heq ▸ height
  have unique : ∀ a,rows a=0 → out a=0 → a=0 := by
    rintro ⟨u,v⟩ hz hu
    have p : primary (fun _ : I => m) (fun _ => 2) x y fc (extend w W s q T J u,v)=0 := congrArg Prod.fst hz
    change u=0 at hu
    have zu : extend w W s q T J u=0 := by rw [hu,map_zero]
    have zv : v=0 := zero_aux (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc ord exactOrd
      (extend w W s q T J u,v) p zu
    simp [hu,zv]
  have sz :
      Module.finrank K (Rows K (fun _ : I => m) s q T × (I→Tests m s b J (T+s*H)→K))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (J-totalDegree F)→K) <
      Module.finrank K (U×V) := by
    simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slope]
    unfold TotalSurplus at surplus
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_multiples rows out (totalMultiples F w W s q T J) unique sz
  let a := extend w W s q T J u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (a,v)=0 := congrArg Prod.fst hz
  have proper := proper_total F w W s q T J hw hirr (by omega) inv hirrK u hout
  refine ⟨a,v, slope ▸ proper,total_source hw u,?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc (a,v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : equations F (x i) (y i) m b J (T+s*H) a=0 := congrFun he i
    exact tests_zero F (x i) (y i) m b J H hw (hy i) height a hu l j hl lo hi


/-- Proper resultant and the original-label capture furnished by the
total-degree source, with symbolic dimensions kept throughout interpolation. -/
theorem ordinary_total_equation [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hb : b≤m)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (f0 : (F.coeff 0).natDegree≤5) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (surplus : TotalSurplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧ E.card≤Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  obtain ⟨u,v,proper,total,primary,tests⟩ := interpolate_total (by omega : 0<w) hs hH x y hy fc F heq height
    hirr slope inv hirrK ord exactOrd surplus
  let G := source q T u
  have oCap : (resultant F G 1 s).natDegree≤J+4*s := by
    apply B6402MissedFibres.resultant_ordinate_degree F G s J f0 quart.le
    intro j _ ne
    exact totalCap_coeff (totalDegree_le.mp total) j ne
  obtain ⟨G',E,proper',gheight,cap,ce,roots⟩ := B6407RectangularRegular.equation_from_solution
    hw hs hb x y fc F heq height hirr slope inv quart ord regular u v proper oCap primary tests
  let Q : BiPoly (Polynomial K) := resultant F G' 1 s
  have wgt : P64Found.WtLE (F:=K) 0 q 1 (T+s*H) Q :=
    B6402RegularSystem.resultant_weight F G' q H T s height gheight
  have seed (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  exact ⟨Q,E,proper',cap,seed,ce,roots⟩

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
