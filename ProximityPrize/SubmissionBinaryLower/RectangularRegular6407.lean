import ProximityPrize.SubmissionBinaryLower.RectangularOrdinate6407
import ProximityPrize.SubmissionBinaryLower.RegularLocator
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
import ProximityPrize.SubmissionBinaryLower.WitnessRootLoad
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402RegularSystem B6402FibreSlice
open B6407RectangularOrdinate P64LineOrder
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

theorem ordinate_cap (F G : ContactPoly (Polynomial K)) (s J : ℕ)
    (hF : ydeg F≤4) (hG : ydeg G≤J) : (resultant F G 1 s).natDegree≤J+4*s := by
  rw [resultant_deg1_char2]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have small : j≤s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h0 := (ydeg_le_iff F 4).mp hF 0
  have h1 := (ydeg_le_iff F 4).mp hF 1
  have g := (ydeg_le_iff G J).mp hG j
  have x := natDegree_pow_le_of_le j h0
  have y := natDegree_pow_le_of_le (s-j) h1
  have gx := natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j)
  exact natDegree_mul_le.trans (by omega)

def Surplus (F : ContactPoly (Polynomial K)) (w W s q T H m b J : ℕ) : Prop :=
  Fintype.card I*(Fintype.card (Seeds m s q T)+Fintype.card (Tests m s b J (T+s*H)))+
      Fintype.card (CappedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-ydeg F)) <
      Fintype.card (CappedSlots w W s q T J)+Fintype.card I*Fintype.card (Seeds (m-2) (s-1) q (T-H))


theorem interpolate {w W WF s q T H m b J : ℕ}
    (hw : 0<w) (hs : 1≤s) (hH : H≤T)
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (surplus : Surplus (I:=I) F w W s q T H m b J) :
    ∃ (u : Global K w W s q T) (v : Aux K (fun _ : I => m) (fun _ => 2) s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ ydeg (source q T u)≤J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) m) ∧
      (∀ i,∀ l<b,∀ j,2*m+3*s≤2*l+j → j≤J+4*s →
        ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0) := by
  classical
  let U := CappedSlots w W s q T J→K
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
        Module.finrank K (CappedSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (J-ydeg F)→K) <
      Module.finrank K (U×V) := by
    simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slope]
    unfold Surplus at surplus
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨⟨u,v⟩,hz,hout⟩ := exists_outside_multiples rows out (cappedMultiples F w W s q T J) unique sz
  let a := extend w W s q T J u
  have hp : primary (fun _ : I => m) (fun _ => 2) x y fc (a,v)=0 := congrArg Prod.fst hz
  have proper := proper_capped F w W s q T J hw hirr (by omega) inv hirrK u hout
  refine ⟨a,v, slope ▸ proper,capped_source hw u,?_,?_⟩
  · exact kernel_contact (fun _ : I => m) (fun _ => 2) x y fc hw hs hH hy hfc (a,v) hp
  · have he : extraRows (u,v)=0 := congrArg Prod.snd hz
    intro i l hl j lo hi
    have hu : equations F (x i) (y i) m b J (T+s*H) a=0 := congrFun he i
    exact tests_zero F (x i) (y i) m b J H hw (hy i) height a hu l j hl lo hi

theorem equation [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hb : b≤m)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (yF : ydeg F≤4) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (surplus : Surplus (I:=I) F w W s q T H m b J) :
    ∃ (G : ContactPoly (Polynomial K)) (E : Finset K),
      resultant F G 1 s≠0 ∧ mixed q G≤T ∧ (resultant F G 1 s).natDegree≤J+4*s ∧
      E.card≤Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval (resultant F G 1 s) z P=0 := by
  classical
  have hw0 : 0<w := by omega
  obtain ⟨u,v,proper,yG,primary,tests⟩ :=
    interpolate hw0 hs hH x y hy fc F heq height hirr slope inv hirrK ord exactOrd surplus
  let G := source q T u
  obtain ⟨Gd,Gr,Gw,Gz⟩ := source_bounds hw0 u
  have qcap := ordinate_cap F G s J yF yG
  have top_ne : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have orders (i : I) : OrdGE (resultant F G 1 s) (x i) (y i) (2*m+3*s) := by
    rw [heq]
    have o := B6401ResLineOrd.ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ top_ne) (ord i) (primary i)
    simpa only [G,source,show (2:ℕ)≠0 by decide,ite_false,show 2*2-1=3 by decide,Nat.mul_comm 3 s] using o
  have form (i : I) : ordinateHom (x i) (y i) (F.coeff 1)=monomial 4 (B6402RegularWitness.quartic F (x i)) := by
    have h := B6402OrderTwoFibres.form hw0 (x i) (y i) fc F heq (ord i) slope inv quart.le
    simpa only [B6402RegularWitness.top F (x i) (y i) quart.le] using h
  obtain ⟨E,hE,safe⟩ := B6402RegularExceptions.excluded F q H height x Finset.univ
    (fun i _ => B6402RegularExceptions.nonzero_quartic F (x i) (y i) (regular i) (form i))
  have loc (i : I) : C ((X : (Polynomial K)[X])-C (C (x i)))^(2*b)∣resultant F G 1 s := by
    apply B6402RegularLocator.regular_locator F G (x i) (y i) m b s J
      slope.le Gr inv Gd _ qcap (orders i) (tests i)
    intro h
    obtain ⟨a,e⟩ := h
    exact regular i (by simp [evalXAt,e])
  refine ⟨G,E,proper,Gz,qcap,by simpa only [Finset.card_univ] using hE,?_⟩
  intro z hz P fits pd agree root load
  have primary' (i : I) := primary i
  have mm : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
      localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i)))
      (if i∈(Finset.univ : Finset I) then m else m-b) := by
    intro i
    simpa only [Finset.mem_univ,ite_true] using primary' i
  apply (B6402WitnessRootLoad.witness_vanish (d:=1) (by omega : 1≤w) x y z P pd fc (decode (width q T) u)
    (fun i => multiplier (decode (localWidth q (T-H)) (v i))) F G heq rfl slope le_rfl Gr Gw Finset.univ fits m b hb
    mm root (fun i hi => (agree i).mp hi) _ (by simpa only [Finset.card_univ] using load)).2
  intro i _ hm
  have miss : P.eval (x i)≠(y i).eval z := fun hit => hm ((agree i).mpr hit)
  exact B6402RegularWitness.regular_miss F G (x i) (y i) z P s b slope.le Gr root (form i)
    (safe z hz i (Finset.mem_univ _)) miss (loc i)

theorem ordinary_equation [DecidableEq I] {w W WF s q T H m b J : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hb : b≤m)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (yF : ydeg F≤4) (quart : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) 2)
    (exactOrd : ∀ i,∃ a b,a+b=2 ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (regular : ∀ i,evalXAt (F.coeff 1) (x i)≠0)
    (surplus : Surplus (I:=I) F w W s q T H m b J) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),
      Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧ E.card≤Fintype.card I*H ∧
      ∀ z∉E,∀ P : K[X],∀ fits : Finset I,P.natDegree≤w →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        W<2*((m-b)*fits.card+b*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  obtain ⟨G,E,proper,gheight,cap,ce,roots⟩ := equation hw hs hH hb x y hy fc F heq
    height hirr slope inv hirrK yF quart ord exactOrd regular surplus
  let Q : BiPoly (Polynomial K) := resultant F G 1 s
  have wgt : P64Found.WtLE (F:=K) 0 q 1 (T+s*H) Q :=
    B6402RegularSystem.resultant_weight F G q H T s height gheight
  have seed (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := wgt a j n ne
    simp only [zero_mul,zero_add,one_mul] at h
    omega
  exact ⟨Q,E,proper,cap,seed,ce,roots⟩

end ProximityPrize.SubmissionBinaryLower.B6407RectangularRegular
