import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section
private theorem slice_weight {F : ContactPoly (Polynomial K)} {q h : ℕ}
    (hf : mixed q F≤ h) (k : ℕ) : WtLE 0 q 1 h (F.coeff k) := by
  intro a b l hc
  let p := ((F.coeff k).coeff b).coeff a
  have hcoeff : p.coeff l ≠ 0 := hc
  have hp : p≠0 := fun e => hcoeff (by simp [e])
  have lo := le_natDegree_of_ne_zero hcoeff
  have hi := (mixed_le_iff q h F).mp hf k b a hp
  change p.natDegree + q*(b+k) ≤ _ at hi
  simp only [zero_mul,zero_add,one_mul]; rw [Nat.mul_add] at hi; omega


def fibre (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k:ℕ) : K[X] :=
  ((lineShiftHom x y (F.coeff k)).coeff 0).coeff 0

private theorem seedW {P:BiPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h P) (i j:ℕ) :
    (((lineShiftHom x y P).coeff j).coeff i).natDegree≤ h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=P64C6Weights.lineShift_weight P x y q h hp hy i j l hn
  simp only [zero_mul,zero_add,one_mul] at hh
  omega

theorem fibre_cap {F:ContactPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hf:mixed q F≤ h) (k:ℕ) : (fibre F x y k).natDegree≤ h :=
  seedW x y hy (slice_weight hf k) 0 0

variable {w W s q T H : ℕ}

theorem powerShear_cap (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hw:0< w) (hf:mixed q F≤ H)
    (u:Global K w W s q T) (i b:ℕ) :
    (powerShear (fibre F x y 0) (fibre F x y 1) (phi F x y u) i b).natDegree≤ T+(s+i)*H := by
  have fg:=resultant_weight F _ q H T s hf (source_bounds hw u).2.2.2
  unfold powerShear
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have le : j ≤ i := by rw [Finset.mem_range] at hj;omega
  have p := seedW x y hy fg (i-j) (j+b)
  have f0:=fibre_cap x y hy hf 0
  have f1:=fibre_cap x y hy hf 1
  unfold phi
  refine le_trans (b:=0+(T+s*H)+j*H+(i-j)*H) ?_ ?_
  · refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (natDegree_mul_le.trans (add_le_add ?_ p))
         (by rw [natDegree_pow]; exact Nat.mul_le_mul_left j f0)))
          (by rw [natDegree_pow]; exact Nat.mul_le_mul_left (i-j) f1))
    simp
  rw [Nat.add_mul,tsub_mul]
  have:=Nat.mul_le_mul_right H le
  omega

end
end
section
noncomputable section

variable {w W s q T H : ℕ}

abbrev Box (d cap : ℕ) := (Σ p : Fin d, Fin (p.val+1)) × Fin (cap+1)

theorem box_card (d cap:ℕ) : Fintype.card (Box d cap)=d*(d+1)/2*(cap+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  congr 1
  simp only [Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>i),Finset.sum_range_id]
  cases d
  · decide
  rename_i n
  rw [Nat.add_sub_cancel]
  have h : (n+1)*(n+1+1)=(n+1)*n+2*(n+1) := by ring
  omega

def equations47 (F : ContactPoly (Polynomial K)) (x:K) (y:K[X])
    (d cap:ℕ) : Global K w W s q T →ₗ[K] (Box d cap → K) where
  toFun u r := (powerShear (fibre F x y 0) (fibre F x y 1)
    (phi F x y u) (2*r.1.2.val) (r.1.1.val-r.1.2.val)).coeff r.2.val
  map_add' u v := by
    funext r
    simp only [phi_add,powerShear,coeff_add,mul_add,add_mul,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c u := by
    funext r
    simp only [phi_smul,powerShear,Polynomial.coeff_smul,mul_smul_comm,smul_mul_assoc,
      ←Finset.smul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

def TangentTests (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (s d:ℕ) : Prop :=
  ∀a b:ℕ,a+b< d→
    powerShear (fibre F x y 0) (fibre F x y 1)
      (lineShiftHom x y (resultant F G 1 s)) (2*a) b = 0

theorem equations_vanish (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (d H:ℕ)
    (hy:y.natDegree≤ q) (hw:0< w) (hf:mixed q F≤ H)
    (u:Global K w W s q T) (hu:equations47 F x y d (T+(s+2*d)*H) u=0) :
    TangentTests F (source q T u) x y s d := by
  intro a b hab
  ext l
  rw [coeff_zero]
  by_cases hl : l< T+(s+2*d)*H+1
  · have h := congrFun hu ⟨⟨⟨a+b,hab⟩,⟨a,by simp⟩⟩,⟨l,hl⟩⟩
    change (powerShear _ _ (phi F x y u) (2*a) (a+b-a)).coeff l = 0 at h
    simpa only [Nat.add_sub_cancel_left,phi] using h
  · apply coeff_eq_zero_of_natDegree_lt
    refine (powerShear_cap F x y hy hw hf u _ b).trans_lt ?_
    have h := Nat.mul_le_mul_right H (show s+2*a≤ s+2*d by omega)
    omega

end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open B6407MixedGradedShear P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R]



section
def PowerLaw (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (s d:ℕ) : Prop :=
  (fibre F x y 1 ≠ 0 → OrdGE (resultant F G 1 s) x y d) ∧
  ∀ z:K,∀ P:K[X],evalContact (evalZContact F z) P=0 → P.eval x=y.eval z →
    (fibre F x y 1).eval z ≠ 0 → (X-C x)^(2*d)∣evalContact (evalZContact G z) P

def payOrder (m k s d:ℕ) : ℕ := if k=0 then d else resultantOrder m k s
def fitOrder (m k d:ℕ) : ℕ := if k=0 then d else m

theorem cleared47 {w W WF s q T H J d : ℕ}
    (hw : 1< w) (hs : 1≤ s)
    (x : I↪K) (y : I→ K[X]) (reg : R→ I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      ∃ r : R,reg r=i ∧ br r=b i)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤ WF) (hwf : w-1≤ WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤ J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j → j≤ J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (pow : ∀ i,k i=0 → PowerLaw F (source q T u) (x i) (y i) s d) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤ J+4*s ∧
      excluded.card≤ Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
      (∀ i,(k i=0 → fibre F (x i) (y i) 1 ≠ 0) → payOrder (m i) (k i) s d≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤ w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        (∀i,k i=0 → i∈fits → (fibre F (x i) (y i) 1).eval z ≠ 0) →
        W<(∑ i,if i∈fits then 2*fitOrder (m i) (k i) d else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  classical
  let G := source q T u
  let Q := resultant F G 1 s
  have hw0 : 0< w := by omega
  obtain ⟨Gi,Gs,Gw,Gz⟩ := source_bounds hw0 u
  have Ftop : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have ordR (i : I) : OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s) := by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    have p := ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
    simpa only [G,source,resultantOrder] using p
  have regOrd (r : R) : OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s) := by
    simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
      show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
  have loc (i : I) (hi : i∈regularSites) :
      C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q := by
    obtain ⟨r,hr,hb⟩ := cover i hi
    rw [←hr,←hb]
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have locAll (r : R) : C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q := by
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  have regForm (r : R) : ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic F (x (reg r))) := by
    have h := ord (reg r)
    rw [kreg r] at h
    simpa only [B6402RegularWitness.top F _ _ quartic.le] using
      B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
  obtain ⟨excluded,count,safe⟩ := B6402RegularExceptions.excluded F q H height
    (fun r : R => x (reg r)) Finset.univ
    (fun r _ => B6402RegularExceptions.nonzero_quartic F _ _ (regF r) (regForm r))
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra ne
    have h := B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
    omega

  have loss : excluded.card ≤ Fintype.card R*H := by simpa only [Finset.card_univ] using count
  obtain ⟨Q',qn,eq⟩ := factored x regularSites depth Q proper loc
  have ln := loc_ne x regularSites depth
  have qp : Q'.natDegree≤ J+4*s := by
    change Q.natDegree≤ J+4*s at qcap
    rw [eq,natDegree_mul ln qn] at qcap
    omega
  have weight : weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) := by
    have h : weightedSupportDegree Q w≤ W+s*(WF-(w-1)) := by
      simpa only [one_mul] using
        weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
    rw [eq,weightedSupportDegree_mul _ _ _ ln qn,weighted_locator,add_comm] at h
    exact h
  refine ⟨Q',excluded,qn,qp,loss,quotient_seed Q _ Q' proper eq _ zcap,weight,?_,?_⟩

  · intro i fhn
    have hr := residual_line x regularSites depth i (y i) Q Q' qn eq
    have ho : payOrder (m i) (k i) s d ≤ lineOrd Q (x i) (y i) := by
      apply (ordGE_iff proper _ _ _).mp
      by_cases hk:k i=0
      · rw [payOrder,ite_eq_left hk]
        exact (pow i hk).1 (fhn hk)
      rw [payOrder,ite_eq_right hk]
      exact ordR i
    omega
  · intro z hz P fits pd onF agree unitfit load
    let n (i : I) := if i∈fits then 2*fitOrder (m i) (k i) d else 2*b i
    have div (i:I) : (X-C (x i))^(n i)∣evalContact (evalZContact G z) P := by
      by_cases h : i∈fits
      · rw [show n i=2*fitOrder (m i) (k i) d by simp only [n,ite_eq_left h]]
        by_cases hk:k i=0
        · rw [fitOrder,ite_eq_left hk]
          exact (pow i hk).2 z P onF ((agree i).mp h) (unitfit i hk h)
        rw [fitOrder,ite_eq_right hk]
        exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
          (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) ((agree i).mp h)
      simp only [n,ite_eq_right h]
      by_cases b0:b i=0
      · simp [b0]
      obtain ⟨r,hr,dR⟩:=mark i b0
      have hh : ¬P.eval (x i)=(y i).eval z := fun eq => h ((agree i).mpr eq)
      have dep : br r=b (reg r) := dR.trans (congrArg b hr).symm
      rw [←hr,←dep]
      exact B6402RegularWitness.regular_miss F G (x (reg r)) (y (reg r)) z P s (br r)
        slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
    have dG := natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
      (B6402WitnessRootLoad.specialize_degree w W G Gw z)
    have vanish := B6407MixedRegular.zero_of_root_orders x _ n div (dG.trans_lt load)
    have root : BCHKSSubstitutionVanish.triEval Q z P=0 :=
      triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish
    rw [eq,P64Cofactor.triEval_mul] at root
    exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
theorem capture47
    {K' : Type} [Field K'] [CharP K' 2]
    {I' R' : Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
    {w W WF s q T H J d : ℕ} (hw : 1 < w) (hs : 1 ≤ s) (hH : H ≤ T)
    (x : I' ↪ K') (y : I' → K'[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (k m b : I' → ℕ) (reg : R' → I') (br : R' → ℕ)
    (R₀ : Finset I') (extra : ℕ)
    (cover : ∀ i ∈ R₀, ∃ r, reg r = i ∧ br r = extra)
    (marks : ∀ i, b i ≠ 0 → ∃ r, reg r = i ∧ br r = b i)
    (fc : KerDIdx w WF 1 → K'[X]) (F : ContactPoly (Polynomial K'))
    (heq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1) (height : mixed q F ≤ H)
    (hirr : Irreducible F) (slope : F.natDegree = 1) (inv : contactDeriv F = 0)
    (fweight : wdeg w F ≤ WF) (hwf : w - 1 ≤ WF)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F = 5)
    (quartic : (F.coeff 1).natDegree = 4) (fdeg : ∀ j, (F.coeff j).natDegree ≤ 5)
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i, ∃ a b, a + b = k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (kreg : ∀ r, k (reg r) = 2) (regF : ∀ r, evalXAt (F.coeff 1) (x (reg r)) ≠ 0)
    (law : ∀ i,k i=0 → ∀ G:ContactPoly (Polynomial K'),G.natDegree≤ s → contactDeriv G=0 →
      mixed q G≤ T → TangentTests F G (x i) (y i) s d → PowerLaw F G (x i) (y i) s d)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card ({i : I' // k i = 0} × Box d (T+(s+2*d)*H)) +
        Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
      Fintype.card (TotalSlots w W s q T J) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H)))) :
    ∃ (Q : BiPoly (Polynomial K')) (E : Finset K'), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ Fintype.card R' * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q w + 2 * extra * R₀.card ≤ W + s * (WF - (w - 1)) ∧
      (∀ i,(k i=0 → fibre F (x i) (y i) 1 ≠ 0) → payOrder (m i) (k i) s d ≤ lineOrd Q (x i) (y i) + (if i ∈ R₀ then 2 * extra else 0)) ∧
      ∀ z ∉ E, ∀ (P : K'[X]) (Az : Finset I'), P.natDegree ≤ w → evalContact (evalZContact F z) P = 0 →
        (∀ i, i ∈ Az ↔ P.eval (x i) = (y i).eval z) →
        (∀i,k i=0 → i∈Az → (fibre F (x i) (y i) 1).eval z ≠ 0) →
        W < (∑ i, if i ∈ Az then 2 * fitOrder (m i) (k i) d else 2 * b i) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  let JB := W / (w - 1)
  have exRows : Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) = 0 := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.sum_empty]
  have exCols : Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) = 0 := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.sum_empty]
  have hae :
      (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
        Fintype.card ({i : I' // k i = 0} × Box d (T+(s+2*d)*H)) +
        Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
      Fintype.card (TotalSlots w W s q T J) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) := by
    rw [exRows, exCols, add_zero, add_zero]
    exact surplus
  let e : Global K' w W s q T →ₗ[K'] (({i : I' // k i = 0} × Box d (T+(s+2*d)*H)) → K') :=
    LinearMap.pi (fun r => (LinearMap.proj r.2).comp
      (equations47 F (x r.1.val) (y r.1.val) d (T+(s+2*d)*H)))
  obtain ⟨u, v, n, td, pr, re, _, ez⟩ := B6407MixedTotal.interpolate47 hw hs hH (le_refl JB) x y hy k m reg
    (Empty.elim : Empty → I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
    Empty.elim Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) e hae
  have deg := B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td

  refine cleared47 hw hs x y reg R₀ extra k m b br cover marks
    fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
    u v n deg pr re ?_
  intro i hi
  obtain ⟨gi,gs,_,gz⟩:=source_bounds (show 0< w by omega) u
  apply law i hi _ gs gi gz
  apply equations_vanish F _ _ d H (hy i) (by omega) height
  funext r
  exact congrFun ez (⟨i,hi⟩,r)

end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end
