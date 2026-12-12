import ProximityPrize.SubmissionBinaryLower.ExteriorNativeFactor6412Wide
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeUnits6411
import ProximityPrize.SubmissionBinaryLower.ExteriorNativePackage6412Wide
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407GradedShear B6407ZeroMiddleHybrid B6402MixedDegree
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BetaKernel.Table.ZeroMiddle.FinalFive
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

/-- Full large-family exterior interpolation package, including a common algebraic locator,
native even-jet vanishing, and a single bounded exceptional set for all roots. -/
theorem native_exterior_package6412Wide {u₀ u₁ : I→K} {q : ℕ} (hq:q=1 ∨ q=2) (f:Model u₀ u₁ q)
    (window:ResidualWindow f) (geom:B6407SmallGateOrdinary.Geometry f)
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
    (native:∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
    {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
    (mid:d.D.gj 1=0) (clean:MiddleStable f z) (den:K[X][X])
    (red:IsReduced ((f.F.coeff 1).coeff 4) den) (large:1000000<S.card) :
    NativeExteriorPackage6412Wide f den S P d := by
  classical
  let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t) :=
    if eq : t=z then eq ▸ d else (native t ht).some
  have anchor : use z hz=d:=by simp [use]
  have low' : LowRepresentative (use z hz):=anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1=0:=anchor.symm ▸ mid
  obtain ⟨z₁,h₁,sep⟩ := Finset.exists_mem_ne (s:=S) (by omega) z
  have upper:=window.weightCap
  have ht:=window.height
  have qsmall:q≤2:=by omega
  have big:2*(f.WF-5242874)<S.card:=by omega
  have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by omega
  obtain ⟨r,mon,degree,simple,count,points⟩ :=
    native_exterior_family6411 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree count points
  have gm:=d.generic_middle_zero clean mid
  obtain ⟨bad,price,units⟩ := native_exterior_units6411 S P Az use z d gm r mon
    (fun x hx => ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
  have dmax:=d.D.natDegree_gj_le 2
  change (d.D.gj 2).natDegree ≤ d.D.W_F+1-5242875 at dmax
  rw [d.weight] at dmax
  have dr:r.natDegree ≤ 301625:=by omega
  have cm:r.natDegree*mixed q f.F ≤ 301625*(40*q):=Nat.mul_le_mul dr ht.le
  have reserve:301625*(40*q) ≤ 10000000000000000*q:=by
    rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
  refine ⟨r,mon.ne_zero,?_,count,bad,price.trans (cm.trans reserve),units,?_⟩
  · intro i zeros
    have mapped : (r.map jK).eval (jK (BinaryIRSProfile.domain i))=0 :=by rw [eval_map_apply,zeros,map_zero]
    exact (points _ mapped).1 i rfl
  · intro tag
    exact native_exterior_factor641112Wide (selectedPlan12Wide tag) f den red gm r mon simple
      (fun x hx => (points x hx).2.2)

#print axioms native_exterior_package6412Wide
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
