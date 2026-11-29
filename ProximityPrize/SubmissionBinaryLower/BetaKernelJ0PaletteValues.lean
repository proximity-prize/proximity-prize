import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PoleLedger
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodePacking
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaTowerDegrees6407
set_option Elab.async false

-- merged module BetaKernelJ0Coordinates
section Merged_BetaKernelJ0Coordinates
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common B6407Table4K BetaKernel.Table
open B6407ScaledShearPullback ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

/-- Exact finite data for the level-zero model. The small-pole tables record
the native pole order exactly and use prescribed lower values of the other
orders. Their total missing leading degree is assigned to the residual slot. -/
structure J0Ledger (data : NativeFlatBetaData S p q r) where
  inputs : PlaceInputs D p q r
  cap : ∀ i, D.k i≤4
  node : NodeRootAssignment data (nodeRoots data)
  exterior : ExteriorRootAssignment data (exteriorRoots data)
  nodeSmall : NodeAssignment data (nodePoles data true)
  exteriorSmall : ExteriorAssignment data (exteriorPoles data true)

noncomputable def J0Ledger.native (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i, D.k i≤4) : J0Ledger data :=
  ⟨G,cap,nativeNodeRoots data G cap,nativeExteriorRoots data G,
    nativeNodeSmall data G cap,nativeExteriorSmall data G⟩

namespace J0Ledger

variable {data : NativeFlatBetaData S p q r} (B : J0Ledger data)

noncomputable def representedLeading : ℤ :=
  (∑ j,(B.exterior.totals j).leading)+(∑ k,∑ c,(B.node.totals k c).leading)+
    (∑ i,(exteriorPalette i).leading*(count (exteriorPoles data true) B.exteriorSmall.tag i:ℤ))+
    (exteriorBigTotals data).leading+
    (∑ i,(nodePalette.get i).leading*(count (nodePoles data true) B.nodeSmall.tag i:ℤ))+
    (∑ k,(nodeBigTotals data k).leading)

theorem representedLeading_le : B.representedLeading≤(D.gj 2).natDegree :=
  leading_totals_le data B.exterior B.node B.exteriorSmall B.nodeSmall

noncomputable def leftoverLeading : ℤ := ((D.gj 2).natDegree:ℤ)-B.representedLeading

theorem leftoverLeading_nonnegative : 0≤B.leftoverLeading := sub_nonneg.mpr B.representedLeading_le

theorem leading_balance : ((D.gj 2).natDegree : ℤ)=B.representedLeading+B.leftoverLeading := by
  unfold leftoverLeading
  ring

noncomputable def finiteOneCount (D : KerD45Data) : ℕ := (nativeFiniteOneSites D).card

noncomputable def exceptionalCount (D : KerD45Data) : ℕ := B6407H16Total.nativeExceptional D

noncomputable def taxDegree (D : KerD45Data) : ℕ := (denominator (D.gj 2)).natDegree

noncomputable def scalarCoordinates : ℕ → ℚ
  | 1 => (D.W_F:ℚ)-5242874
  | 2 => (D.gj 2).natDegree
  | 3 => ((D.gj 1).natDegree:ℚ)-2097152
  | 4 => data.e.natDegree
  | 5 => (data.source.natDegree:ℚ)-8*data.e.natDegree
  | 6 => (betaFirstDegree data:ℚ)
  | 8 => ((∑ x∈offRootZeros data,ROrder data x):ℤ)
  | 9 => (B.leftoverLeading:ℚ)
  | 10 => (D.n0:ℚ)+D.n1
  | 11 => (spatialDegree data.R:ℚ)
  | 63 => ((exteriorBigTotals data).leading:ℚ)
  | 64 => ((exteriorBigTotals data).middle:ℚ)
  | 65 => ((exteriorBigTotals data).pole:ℚ)
  | 66 => ((exteriorBigTotals data).count:ℚ)
  | 203 => ((nodeBigTotals data 0).count:ℚ)
  | 204 => ((nodeBigTotals data 0).leading:ℚ)
  | 205 => ((nodeBigTotals data 0).middle:ℚ)
  | 206 => ((nodeBigTotals data 0).pole:ℚ)
  | 344 => ((nodeBigTotals data 1).count:ℚ)
  | 345 => ((nodeBigTotals data 1).leading:ℚ)
  | 346 => ((nodeBigTotals data 1).middle:ℚ)
  | 347 => ((nodeBigTotals data 1).pole:ℚ)
  | 484 => ((nodeBigTotals data 2).count:ℚ)
  | 485 => ((nodeBigTotals data 2).leading:ℚ)
  | 486 => ((nodeBigTotals data 2).middle:ℚ)
  | 487 => ((nodeBigTotals data 2).pole:ℚ)
  | 489 => D.n0
  | 490 => D.n3
  | 491 => finiteOneCount D
  | 492 => exceptionalCount D
  | 493 => D.W_F
  | 494 => D.n0
  | 495 => D.n1
  | 496 => D.n3
  | 497 => exceptionalCount D
  | 498 => taxDegree D
  | 499 => finiteOneCount D
  | _ => 0

noncomputable def assignment (kd : KerD45KData S) : ℕ → ℚ :=
  j0Coordinates kd B.exterior B.exteriorSmall B.nodeSmall (installNodeRoots B.node B.scalarCoordinates)

theorem assignment_constant (kd : KerD45KData S) : B.assignment kd 0=1 :=
  j0Coordinates_zero kd B.exterior B.exteriorSmall B.nodeSmall (installNodeRoots B.node B.scalarCoordinates)

theorem assignment_scalar (kd : KerD45KData S) (i : ℕ)
    (hi : (0 < i ∧ i < 13) ∨ (63 ≤ i ∧ i < 67) ∨ (203 ≤ i ∧ i < 207) ∨
      (344 ≤ i ∧ i < 349) ∨ (484 ≤ i ∧ i < 500)) :
    B.assignment kd i=B.scalarCoordinates i := by
  unfold assignment
  rw [j0Coordinates_other _ _ _ _ _ _ (by omega) (by omega)]
  · unfold installNodeRoots
    split_ifs <;> first | rfl | omega
  · intro j
    have jj := j.isLt
    unfold poleSlot
    split_ifs <;> omega
  · intro j
    have jj := j.isLt
    unfold Table.j0.tableSlot
    omega

theorem assignment_exteriorRoot (kd : KerD45KData S) (i : ℕ) (hi : 13 ≤ i ∧ i < 31) :
    B.assignment kd i=exteriorRootCoordinates B.exterior (fun _ => 0) i := by
  simp only [assignment,j0Coordinates,withSmallBatches,exteriorRootCoordinates,dite_eq_left hi]



theorem assignment_table (kd : KerD45KData S) (i : Fin 49) :
    B.assignment kd (Table.j0.tableSlot i)=pointB S kd i := by
  have ir : 500 ≤ Table.j0.tableSlot i := by unfold Table.j0.tableSlot; omega
  have e : ¬(13 ≤ Table.j0.tableSlot i ∧ Table.j0.tableSlot i < 31) := by omega
  have nz : Table.j0.tableSlot i≠0 := by omega
  have np : ¬ ∃ j, poleSlot j=Table.j0.tableSlot i := by
    rintro ⟨j,h⟩
    have jj := j.isLt
    unfold poleSlot at h
    split_ifs at h <;> omega
  simp only [assignment,j0Coordinates,withSmallBatches,exteriorRootCoordinates,dite_eq_right e]
  rw [show overlay poleSlot (poleCounts B.exteriorSmall B.nodeSmall)
      (Table.j0.withTableB S kd (installNodeRoots B.node B.scalarCoordinates)) (Table.j0.tableSlot i)=
        Table.j0.withTableB S kd (installNodeRoots B.node B.scalarCoordinates) (Table.j0.tableSlot i) by
          simp only [overlay,ite_eq_right nz,dite_eq_right np]]
  exact Table.j0.withTableB_coord S kd _ i

end J0Ledger


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0Coordinates

-- merged module BetaKernelJ0GenericPack
section Merged_BetaKernelJ0GenericPack
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common B6407Table4K BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

local notation "Fld" => BinaryIRSProfile.Field

set_option maxRecDepth 5500

def nodePaletteIndex (i : Fin 66) : Fin nodePalette.length :=
  ⟨i.val, by rw [nodePalette_length]; exact i.isLt⟩

theorem sum_nodePalette {M : Type*} [AddCommMonoid M] (f : Fin nodePalette.length → M) :
    (∑ i,f i)=(∑ i : Fin 66,f (nodePaletteIndex i)) := by
  apply Fintype.sum_equiv (finCongr nodePalette_length)
  intro i
  apply congrArg f
  apply Fin.ext
  rfl

noncomputable def packExterior (A : Fin 3 → ExteriorRootTotals) (other : ℕ → ℚ) (i : ℕ) : ℚ :=
  if h : (13 ≤ i ∧ i < 31) then
    let t := A ⟨(i-13)/6,by omega⟩
    match (i-13)%6 with
    | 0 => t.tau
    | 1 => t.count
    | 2 => t.leading
    | 3 => t.middle
    | 4 => t.planePole
    | _ => t.ROrder
  else other i

noncomputable def packOneNode (A : Fin 3 → Fin 7 → NodeRootTotals) (k : Fin 3) (i : ℕ) : ℚ :=
  let c := (i-nodeRootStart k)/6
  let j := (i-nodeRootStart k)%6
  if c=0 then ((A k 0).coordinate j:ℚ)
  else if (c-1)%3=0 then ((A k ⟨((c-1)/3+1)%7,Nat.mod_lt _ (by decide)⟩).coordinate j:ℚ)
  else 0

noncomputable def packNodes (A : Fin 3 → Fin 7 → NodeRootTotals) (other : ℕ → ℚ) (i : ℕ) : ℚ :=
  if 67 ≤ i ∧ i < 181 then packOneNode A 0 i
  else if 207 ≤ i ∧ i < 321 then packOneNode A 1 i
  else if 349 ≤ i ∧ i < 463 then packOneNode A 2 i
  else other i

noncomputable def packPoles (pc : Fin 32 → ℕ) (nc : Fin nodePalette.length → ℕ) (i : Fin 98) : ℚ :=
  if hi : i.val<32 then pc ⟨i.val,hi⟩
  else nc ⟨i.val-32,by rw [nodePalette_length]; have := i.isLt; omega⟩

noncomputable def packJ0 (E : Fin 3 → ExteriorRootTotals) (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ) (nc : Fin nodePalette.length → ℕ) (table : Fin 49 → ℚ) (scalar : ℕ → ℚ) : ℕ → ℚ :=
  packExterior E (overlay poleSlot (packPoles pc nc)
    (overlay Table.j0.tableSlot table (packNodes A scalar)))

theorem J0Ledger.assignment_packed {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data) (kd : KerD45KData S) :
    B.assignment kd=packJ0 B.exterior.totals B.node.totals
      (count (exteriorPoles data true) B.exteriorSmall.tag)
      (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates := by
  rfl

section

variable (E : Fin 3 → ExteriorRootTotals) (A : Fin 3 → Fin 7 → NodeRootTotals)
  (pc : Fin 32 → ℕ) (nc : Fin nodePalette.length → ℕ) (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)

theorem packJ0_zero : packJ0 E A pc nc table scalar 0=1 := by
  simp only [packJ0,packExterior,dite_eq_right (by decide : ¬(13 ≤ (0:ℕ) ∧ 0 < 31)),overlay_zero]

theorem packJ0_elsewhere (i : ℕ) (nz : i ≠ 0) (ne : ¬(13 ≤ i ∧ i < 31))
    (np : ∀ j, poleSlot j≠i) (nt : ∀ j, Table.j0.tableSlot j≠i) :
    packJ0 E A pc nc table scalar i=packNodes A scalar i := by
  have hp : ¬∃ j, poleSlot j=i := fun ⟨j,h⟩ => np j h
  have ht : ¬∃ j, Table.j0.tableSlot j=i := fun ⟨j,h⟩ => nt j h
  simp only [packJ0,packExterior,dite_eq_right ne,overlay,ite_eq_right nz,dite_eq_right hp,dite_eq_right ht]

theorem packJ0_scalar (i : ℕ)
    (hi : (0 < i ∧ i < 13) ∨ (63 ≤ i ∧ i < 67) ∨ (203 ≤ i ∧ i < 207) ∨
      (344 ≤ i ∧ i < 349) ∨ (484 ≤ i ∧ i < 500)) :
    packJ0 E A pc nc table scalar i=scalar i := by
  rw [packJ0_elsewhere _ _ _ _ _ _ _ (by omega) (by omega)]
  · unfold packNodes
    split_ifs <;> first | rfl | omega
  · intro j
    have h := j.isLt
    unfold poleSlot
    split_ifs <;> omega
  · intro j
    have h := j.isLt
    unfold Table.j0.tableSlot
    omega

theorem packJ0_node (i : ℕ) (hi : (67 ≤ i ∧ i < 181) ∨ (207 ≤ i ∧ i < 321) ∨ (349 ≤ i ∧ i < 463)) :
    packJ0 E A pc nc table scalar i=packNodes A scalar i := by
  apply packJ0_elsewhere
  · omega
  · omega
  · intro j
    have h := j.isLt
    unfold poleSlot
    split_ifs <;> omega
  · intro j
    have h := j.isLt
    unfold Table.j0.tableSlot
    omega

theorem packJ0_exterior (i : ℕ) (hi : 13 ≤ i ∧ i < 31) :
    packJ0 E A pc nc table scalar i=packExterior E (fun _ => 0) i := by
  simp only [packJ0,packExterior,dite_eq_left hi]

theorem packJ0_pole (i : Fin 98) : packJ0 E A pc nc table scalar (poleSlot i)=packPoles pc nc i := by
  have b := poleSlot_range i
  have e : ¬(13 ≤ poleSlot i ∧ poleSlot i < 31) := by omega
  simp only [packJ0,packExterior,dite_eq_right e]
  exact overlay_slot poleSlot poleSlot_injective (fun j h => by have b := poleSlot_range j; omega) _ _ i

end


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0GenericPack

-- merged module BetaKernelJ0PaletteValues
section Merged_BetaKernelJ0PaletteValues
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
set_option maxRecDepth 8500

@[simp] theorem j0PaletteLeading0 : (exteriorPalette 0).leading = 3 := by decide +kernel
@[simp] theorem j0PaletteOrder0 : (exteriorPalette 0).order = 1 := by decide +kernel
@[simp] theorem j0PaletteSourceorder0 : (exteriorPalette 0).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading1 : (exteriorPalette 1).leading = 4 := by decide +kernel
@[simp] theorem j0PaletteOrder1 : (exteriorPalette 1).order = 1 := by decide +kernel
@[simp] theorem j0PaletteSourceorder1 : (exteriorPalette 1).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading2 : (exteriorPalette 2).leading = 3 := by decide +kernel
@[simp] theorem j0PaletteOrder2 : (exteriorPalette 2).order = 1 := by decide +kernel
@[simp] theorem j0PaletteSourceorder2 : (exteriorPalette 2).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading3 : (exteriorPalette 3).leading = 6 := by decide +kernel
@[simp] theorem j0PaletteOrder3 : (exteriorPalette 3).order = 2 := by decide +kernel
@[simp] theorem j0PaletteSourceorder3 : (exteriorPalette 3).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading4 : (exteriorPalette 4).leading = 6 := by decide +kernel
@[simp] theorem j0PaletteOrder4 : (exteriorPalette 4).order = 2 := by decide +kernel
@[simp] theorem j0PaletteSourceorder4 : (exteriorPalette 4).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading5 : (exteriorPalette 5).leading = 7 := by decide +kernel
@[simp] theorem j0PaletteOrder5 : (exteriorPalette 5).order = 2 := by decide +kernel
@[simp] theorem j0PaletteSourceorder5 : (exteriorPalette 5).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading6 : (exteriorPalette 6).leading = 9 := by decide +kernel
@[simp] theorem j0PaletteOrder6 : (exteriorPalette 6).order = 3 := by decide +kernel
@[simp] theorem j0PaletteSourceorder6 : (exteriorPalette 6).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading7 : (exteriorPalette 7).leading = 10 := by decide +kernel
@[simp] theorem j0PaletteOrder7 : (exteriorPalette 7).order = 3 := by decide +kernel
@[simp] theorem j0PaletteSourceorder7 : (exteriorPalette 7).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading8 : (exteriorPalette 8).leading = 9 := by decide +kernel
@[simp] theorem j0PaletteOrder8 : (exteriorPalette 8).order = 3 := by decide +kernel
@[simp] theorem j0PaletteSourceorder8 : (exteriorPalette 8).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading9 : (exteriorPalette 9).leading = 12 := by decide +kernel
@[simp] theorem j0PaletteOrder9 : (exteriorPalette 9).order = 4 := by decide +kernel
@[simp] theorem j0PaletteSourceorder9 : (exteriorPalette 9).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading10 : (exteriorPalette 10).leading = 11 := by decide +kernel
@[simp] theorem j0PaletteOrder10 : (exteriorPalette 10).order = 4 := by decide +kernel
@[simp] theorem j0PaletteSourceorder10 : (exteriorPalette 10).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading11 : (exteriorPalette 11).leading = 15 := by decide +kernel
@[simp] theorem j0PaletteOrder11 : (exteriorPalette 11).order = 5 := by decide +kernel
@[simp] theorem j0PaletteSourceorder11 : (exteriorPalette 11).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading12 : (exteriorPalette 12).leading = 16 := by decide +kernel
@[simp] theorem j0PaletteOrder12 : (exteriorPalette 12).order = 5 := by decide +kernel
@[simp] theorem j0PaletteSourceorder12 : (exteriorPalette 12).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading13 : (exteriorPalette 13).leading = 15 := by decide +kernel
@[simp] theorem j0PaletteOrder13 : (exteriorPalette 13).order = 5 := by decide +kernel
@[simp] theorem j0PaletteSourceorder13 : (exteriorPalette 13).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading14 : (exteriorPalette 14).leading = 18 := by decide +kernel
@[simp] theorem j0PaletteOrder14 : (exteriorPalette 14).order = 6 := by decide +kernel
@[simp] theorem j0PaletteSourceorder14 : (exteriorPalette 14).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading15 : (exteriorPalette 15).leading = 17 := by decide +kernel
@[simp] theorem j0PaletteOrder15 : (exteriorPalette 15).order = 6 := by decide +kernel
@[simp] theorem j0PaletteSourceorder15 : (exteriorPalette 15).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading16 : (exteriorPalette 16).leading = 20 := by decide +kernel
@[simp] theorem j0PaletteOrder16 : (exteriorPalette 16).order = 7 := by decide +kernel
@[simp] theorem j0PaletteSourceorder16 : (exteriorPalette 16).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading17 : (exteriorPalette 17).leading = 20 := by decide +kernel
@[simp] theorem j0PaletteOrder17 : (exteriorPalette 17).order = 7 := by decide +kernel
@[simp] theorem j0PaletteSourceorder17 : (exteriorPalette 17).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading18 : (exteriorPalette 18).leading = 21 := by decide +kernel
@[simp] theorem j0PaletteOrder18 : (exteriorPalette 18).order = 7 := by decide +kernel
@[simp] theorem j0PaletteSourceorder18 : (exteriorPalette 18).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading19 : (exteriorPalette 19).leading = 24 := by decide +kernel
@[simp] theorem j0PaletteOrder19 : (exteriorPalette 19).order = 8 := by decide +kernel
@[simp] theorem j0PaletteSourceorder19 : (exteriorPalette 19).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading20 : (exteriorPalette 20).leading = 23 := by decide +kernel
@[simp] theorem j0PaletteOrder20 : (exteriorPalette 20).order = 8 := by decide +kernel
@[simp] theorem j0PaletteSourceorder20 : (exteriorPalette 20).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading21 : (exteriorPalette 21).leading = 26 := by decide +kernel
@[simp] theorem j0PaletteOrder21 : (exteriorPalette 21).order = 9 := by decide +kernel
@[simp] theorem j0PaletteSourceorder21 : (exteriorPalette 21).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading22 : (exteriorPalette 22).leading = 26 := by decide +kernel
@[simp] theorem j0PaletteOrder22 : (exteriorPalette 22).order = 9 := by decide +kernel
@[simp] theorem j0PaletteSourceorder22 : (exteriorPalette 22).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading23 : (exteriorPalette 23).leading = 27 := by decide +kernel
@[simp] theorem j0PaletteOrder23 : (exteriorPalette 23).order = 9 := by decide +kernel
@[simp] theorem j0PaletteSourceorder23 : (exteriorPalette 23).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading24 : (exteriorPalette 24).leading = 29 := by decide +kernel
@[simp] theorem j0PaletteOrder24 : (exteriorPalette 24).order = 10 := by decide +kernel
@[simp] theorem j0PaletteSourceorder24 : (exteriorPalette 24).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading25 : (exteriorPalette 25).leading = 30 := by decide +kernel
@[simp] theorem j0PaletteOrder25 : (exteriorPalette 25).order = 10 := by decide +kernel
@[simp] theorem j0PaletteSourceorder25 : (exteriorPalette 25).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading26 : (exteriorPalette 26).leading = 29 := by decide +kernel
@[simp] theorem j0PaletteOrder26 : (exteriorPalette 26).order = 10 := by decide +kernel
@[simp] theorem j0PaletteSourceorder26 : (exteriorPalette 26).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading27 : (exteriorPalette 27).leading = 32 := by decide +kernel
@[simp] theorem j0PaletteOrder27 : (exteriorPalette 27).order = 11 := by decide +kernel
@[simp] theorem j0PaletteSourceorder27 : (exteriorPalette 27).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading28 : (exteriorPalette 28).leading = 31 := by decide +kernel
@[simp] theorem j0PaletteOrder28 : (exteriorPalette 28).order = 11 := by decide +kernel
@[simp] theorem j0PaletteSourceorder28 : (exteriorPalette 28).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteLeading29 : (exteriorPalette 29).leading = 35 := by decide +kernel
@[simp] theorem j0PaletteOrder29 : (exteriorPalette 29).order = 12 := by decide +kernel
@[simp] theorem j0PaletteSourceorder29 : (exteriorPalette 29).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading30 : (exteriorPalette 30).leading = 36 := by decide +kernel
@[simp] theorem j0PaletteOrder30 : (exteriorPalette 30).order = 12 := by decide +kernel
@[simp] theorem j0PaletteSourceorder30 : (exteriorPalette 30).sourceOrder = 0 := by decide +kernel
@[simp] theorem j0PaletteLeading31 : (exteriorPalette 31).leading = 35 := by decide +kernel
@[simp] theorem j0PaletteOrder31 : (exteriorPalette 31).order = 12 := by decide +kernel
@[simp] theorem j0PaletteSourceorder31 : (exteriorPalette 31).sourceOrder = 1 := by decide +kernel
@[simp] theorem j0PaletteKind32 : (nodePalette.get (nodePaletteIndex 0)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho32 : NodePole.rho (nodePalette.get (nodePaletteIndex 0)).pole = -1 := by decide +kernel
@[simp] theorem j0PaletteLeading32 : (nodePalette.get (nodePaletteIndex 0)).leading = 4 := by decide +kernel
@[simp] theorem j0PaletteKind33 : (nodePalette.get (nodePaletteIndex 1)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho33 : NodePole.rho (nodePalette.get (nodePaletteIndex 1)).pole = -2 := by decide +kernel
@[simp] theorem j0PaletteLeading33 : (nodePalette.get (nodePaletteIndex 1)).leading = 7 := by decide +kernel
@[simp] theorem j0PaletteKind34 : (nodePalette.get (nodePaletteIndex 2)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho34 : NodePole.rho (nodePalette.get (nodePaletteIndex 2)).pole = -2 := by decide +kernel
@[simp] theorem j0PaletteLeading34 : (nodePalette.get (nodePaletteIndex 2)).leading = 8 := by decide +kernel
@[simp] theorem j0PaletteKind35 : (nodePalette.get (nodePaletteIndex 3)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho35 : NodePole.rho (nodePalette.get (nodePaletteIndex 3)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading35 : (nodePalette.get (nodePaletteIndex 3)).leading = 10 := by decide +kernel
@[simp] theorem j0PaletteKind36 : (nodePalette.get (nodePaletteIndex 4)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho36 : NodePole.rho (nodePalette.get (nodePaletteIndex 4)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading36 : (nodePalette.get (nodePaletteIndex 4)).leading = 11 := by decide +kernel
@[simp] theorem j0PaletteKind37 : (nodePalette.get (nodePaletteIndex 5)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho37 : NodePole.rho (nodePalette.get (nodePaletteIndex 5)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading37 : (nodePalette.get (nodePaletteIndex 5)).leading = 12 := by decide +kernel
@[simp] theorem j0PaletteKind38 : (nodePalette.get (nodePaletteIndex 6)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho38 : NodePole.rho (nodePalette.get (nodePaletteIndex 6)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading38 : (nodePalette.get (nodePaletteIndex 6)).leading = 12 := by decide +kernel
@[simp] theorem j0PaletteKind39 : (nodePalette.get (nodePaletteIndex 7)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho39 : NodePole.rho (nodePalette.get (nodePaletteIndex 7)).pole = -5 := by decide +kernel
@[simp] theorem j0PaletteLeading39 : (nodePalette.get (nodePaletteIndex 7)).leading = 15 := by decide +kernel
@[simp] theorem j0PaletteKind40 : (nodePalette.get (nodePaletteIndex 8)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho40 : NodePole.rho (nodePalette.get (nodePaletteIndex 8)).pole = -5 := by decide +kernel
@[simp] theorem j0PaletteLeading40 : (nodePalette.get (nodePaletteIndex 8)).leading = 16 := by decide +kernel
@[simp] theorem j0PaletteKind41 : (nodePalette.get (nodePaletteIndex 9)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho41 : NodePole.rho (nodePalette.get (nodePaletteIndex 9)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading41 : (nodePalette.get (nodePaletteIndex 9)).leading = 18 := by decide +kernel
@[simp] theorem j0PaletteKind42 : (nodePalette.get (nodePaletteIndex 10)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho42 : NodePole.rho (nodePalette.get (nodePaletteIndex 10)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading42 : (nodePalette.get (nodePaletteIndex 10)).leading = 19 := by decide +kernel
@[simp] theorem j0PaletteKind43 : (nodePalette.get (nodePaletteIndex 11)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho43 : NodePole.rho (nodePalette.get (nodePaletteIndex 11)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading43 : (nodePalette.get (nodePaletteIndex 11)).leading = 20 := by decide +kernel
@[simp] theorem j0PaletteKind44 : (nodePalette.get (nodePaletteIndex 12)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho44 : NodePole.rho (nodePalette.get (nodePaletteIndex 12)).pole = -7 := by decide +kernel
@[simp] theorem j0PaletteLeading44 : (nodePalette.get (nodePaletteIndex 12)).leading = 20 := by decide +kernel
@[simp] theorem j0PaletteKind45 : (nodePalette.get (nodePaletteIndex 13)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho45 : NodePole.rho (nodePalette.get (nodePaletteIndex 13)).pole = -8 := by decide +kernel
@[simp] theorem j0PaletteLeading45 : (nodePalette.get (nodePaletteIndex 13)).leading = 24 := by decide +kernel
@[simp] theorem j0PaletteKind46 : (nodePalette.get (nodePaletteIndex 14)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho46 : NodePole.rho (nodePalette.get (nodePaletteIndex 14)).pole = -9 := by decide +kernel
@[simp] theorem j0PaletteLeading46 : (nodePalette.get (nodePaletteIndex 14)).leading = 27 := by decide +kernel
@[simp] theorem j0PaletteKind47 : (nodePalette.get (nodePaletteIndex 15)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho47 : NodePole.rho (nodePalette.get (nodePaletteIndex 15)).pole = -9 := by decide +kernel
@[simp] theorem j0PaletteLeading47 : (nodePalette.get (nodePaletteIndex 15)).leading = 28 := by decide +kernel
@[simp] theorem j0PaletteKind48 : (nodePalette.get (nodePaletteIndex 16)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho48 : NodePole.rho (nodePalette.get (nodePaletteIndex 16)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading48 : (nodePalette.get (nodePaletteIndex 16)).leading = 30 := by decide +kernel
@[simp] theorem j0PaletteKind49 : (nodePalette.get (nodePaletteIndex 17)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho49 : NodePole.rho (nodePalette.get (nodePaletteIndex 17)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading49 : (nodePalette.get (nodePaletteIndex 17)).leading = 31 := by decide +kernel
@[simp] theorem j0PaletteKind50 : (nodePalette.get (nodePaletteIndex 18)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho50 : NodePole.rho (nodePalette.get (nodePaletteIndex 18)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading50 : (nodePalette.get (nodePaletteIndex 18)).leading = 32 := by decide +kernel
@[simp] theorem j0PaletteKind51 : (nodePalette.get (nodePaletteIndex 19)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho51 : NodePole.rho (nodePalette.get (nodePaletteIndex 19)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading51 : (nodePalette.get (nodePaletteIndex 19)).leading = 32 := by decide +kernel
@[simp] theorem j0PaletteKind52 : (nodePalette.get (nodePaletteIndex 20)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho52 : NodePole.rho (nodePalette.get (nodePaletteIndex 20)).pole = -12 := by decide +kernel
@[simp] theorem j0PaletteLeading52 : (nodePalette.get (nodePaletteIndex 20)).leading = 35 := by decide +kernel
@[simp] theorem j0PaletteKind53 : (nodePalette.get (nodePaletteIndex 21)).kind = NodePole.Kind.H := by rfl
@[simp] theorem j0PaletteRho53 : NodePole.rho (nodePalette.get (nodePaletteIndex 21)).pole = -12 := by decide +kernel
@[simp] theorem j0PaletteLeading53 : (nodePalette.get (nodePaletteIndex 21)).leading = 36 := by decide +kernel
@[simp] theorem j0PaletteKind54 : (nodePalette.get (nodePaletteIndex 22)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho54 : NodePole.rho (nodePalette.get (nodePaletteIndex 22)).pole = -1 := by decide +kernel
@[simp] theorem j0PaletteLeading54 : (nodePalette.get (nodePaletteIndex 22)).leading = 2 := by decide +kernel
@[simp] theorem j0PaletteKind55 : (nodePalette.get (nodePaletteIndex 23)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho55 : NodePole.rho (nodePalette.get (nodePaletteIndex 23)).pole = -1 := by decide +kernel
@[simp] theorem j0PaletteLeading55 : (nodePalette.get (nodePaletteIndex 23)).leading = 3 := by decide +kernel
@[simp] theorem j0PaletteKind56 : (nodePalette.get (nodePaletteIndex 24)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho56 : NodePole.rho (nodePalette.get (nodePaletteIndex 24)).pole = -2 := by decide +kernel
@[simp] theorem j0PaletteLeading56 : (nodePalette.get (nodePaletteIndex 24)).leading = 5 := by decide +kernel
@[simp] theorem j0PaletteKind57 : (nodePalette.get (nodePaletteIndex 25)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho57 : NodePole.rho (nodePalette.get (nodePaletteIndex 25)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading57 : (nodePalette.get (nodePaletteIndex 25)).leading = 8 := by decide +kernel
@[simp] theorem j0PaletteKind58 : (nodePalette.get (nodePaletteIndex 26)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho58 : NodePole.rho (nodePalette.get (nodePaletteIndex 26)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading58 : (nodePalette.get (nodePaletteIndex 26)).leading = 9 := by decide +kernel
@[simp] theorem j0PaletteKind59 : (nodePalette.get (nodePaletteIndex 27)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho59 : NodePole.rho (nodePalette.get (nodePaletteIndex 27)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading59 : (nodePalette.get (nodePaletteIndex 27)).leading = 11 := by decide +kernel
@[simp] theorem j0PaletteKind60 : (nodePalette.get (nodePaletteIndex 28)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho60 : NodePole.rho (nodePalette.get (nodePaletteIndex 28)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading60 : (nodePalette.get (nodePaletteIndex 28)).leading = 12 := by decide +kernel
@[simp] theorem j0PaletteKind61 : (nodePalette.get (nodePaletteIndex 29)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho61 : NodePole.rho (nodePalette.get (nodePaletteIndex 29)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading61 : (nodePalette.get (nodePaletteIndex 29)).leading = 13 := by decide +kernel
@[simp] theorem j0PaletteKind62 : (nodePalette.get (nodePaletteIndex 30)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho62 : NodePole.rho (nodePalette.get (nodePaletteIndex 30)).pole = -5 := by decide +kernel
@[simp] theorem j0PaletteLeading62 : (nodePalette.get (nodePaletteIndex 30)).leading = 13 := by decide +kernel
@[simp] theorem j0PaletteKind63 : (nodePalette.get (nodePaletteIndex 31)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho63 : NodePole.rho (nodePalette.get (nodePaletteIndex 31)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading63 : (nodePalette.get (nodePaletteIndex 31)).leading = 16 := by decide +kernel
@[simp] theorem j0PaletteKind64 : (nodePalette.get (nodePaletteIndex 32)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho64 : NodePole.rho (nodePalette.get (nodePaletteIndex 32)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading64 : (nodePalette.get (nodePaletteIndex 32)).leading = 17 := by decide +kernel
@[simp] theorem j0PaletteKind65 : (nodePalette.get (nodePaletteIndex 33)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho65 : NodePole.rho (nodePalette.get (nodePaletteIndex 33)).pole = -7 := by decide +kernel
@[simp] theorem j0PaletteLeading65 : (nodePalette.get (nodePaletteIndex 33)).leading = 20 := by decide +kernel
@[simp] theorem j0PaletteKind66 : (nodePalette.get (nodePaletteIndex 34)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho66 : NodePole.rho (nodePalette.get (nodePaletteIndex 34)).pole = -7 := by decide +kernel
@[simp] theorem j0PaletteLeading66 : (nodePalette.get (nodePaletteIndex 34)).leading = 21 := by decide +kernel
@[simp] theorem j0PaletteKind67 : (nodePalette.get (nodePaletteIndex 35)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho67 : NodePole.rho (nodePalette.get (nodePaletteIndex 35)).pole = -8 := by decide +kernel
@[simp] theorem j0PaletteLeading67 : (nodePalette.get (nodePaletteIndex 35)).leading = 23 := by decide +kernel
@[simp] theorem j0PaletteKind68 : (nodePalette.get (nodePaletteIndex 36)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho68 : NodePole.rho (nodePalette.get (nodePaletteIndex 36)).pole = -8 := by decide +kernel
@[simp] theorem j0PaletteLeading68 : (nodePalette.get (nodePaletteIndex 36)).leading = 24 := by decide +kernel
@[simp] theorem j0PaletteKind69 : (nodePalette.get (nodePaletteIndex 37)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho69 : NodePole.rho (nodePalette.get (nodePaletteIndex 37)).pole = -8 := by decide +kernel
@[simp] theorem j0PaletteLeading69 : (nodePalette.get (nodePaletteIndex 37)).leading = 25 := by decide +kernel
@[simp] theorem j0PaletteKind70 : (nodePalette.get (nodePaletteIndex 38)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho70 : NodePole.rho (nodePalette.get (nodePaletteIndex 38)).pole = -9 := by decide +kernel
@[simp] theorem j0PaletteLeading70 : (nodePalette.get (nodePaletteIndex 38)).leading = 25 := by decide +kernel
@[simp] theorem j0PaletteKind71 : (nodePalette.get (nodePaletteIndex 39)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho71 : NodePole.rho (nodePalette.get (nodePaletteIndex 39)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading71 : (nodePalette.get (nodePaletteIndex 39)).leading = 28 := by decide +kernel
@[simp] theorem j0PaletteKind72 : (nodePalette.get (nodePaletteIndex 40)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho72 : NodePole.rho (nodePalette.get (nodePaletteIndex 40)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading72 : (nodePalette.get (nodePaletteIndex 40)).leading = 29 := by decide +kernel
@[simp] theorem j0PaletteKind73 : (nodePalette.get (nodePaletteIndex 41)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho73 : NodePole.rho (nodePalette.get (nodePaletteIndex 41)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading73 : (nodePalette.get (nodePaletteIndex 41)).leading = 31 := by decide +kernel
@[simp] theorem j0PaletteKind74 : (nodePalette.get (nodePaletteIndex 42)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho74 : NodePole.rho (nodePalette.get (nodePaletteIndex 42)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading74 : (nodePalette.get (nodePaletteIndex 42)).leading = 32 := by decide +kernel
@[simp] theorem j0PaletteKind75 : (nodePalette.get (nodePaletteIndex 43)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho75 : NodePole.rho (nodePalette.get (nodePaletteIndex 43)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading75 : (nodePalette.get (nodePaletteIndex 43)).leading = 33 := by decide +kernel
@[simp] theorem j0PaletteKind76 : (nodePalette.get (nodePaletteIndex 44)).kind = NodePole.Kind.T := by rfl
@[simp] theorem j0PaletteRho76 : NodePole.rho (nodePalette.get (nodePaletteIndex 44)).pole = -12 := by decide +kernel
@[simp] theorem j0PaletteLeading76 : (nodePalette.get (nodePaletteIndex 44)).leading = 33 := by decide +kernel
@[simp] theorem j0PaletteKind77 : (nodePalette.get (nodePaletteIndex 45)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho77 : NodePole.rho (nodePalette.get (nodePaletteIndex 45)).pole = -1 := by decide +kernel
@[simp] theorem j0PaletteLeading77 : (nodePalette.get (nodePaletteIndex 45)).leading = 1 := by decide +kernel
@[simp] theorem j0PaletteKind78 : (nodePalette.get (nodePaletteIndex 46)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho78 : NodePole.rho (nodePalette.get (nodePaletteIndex 46)).pole = -2 := by decide +kernel
@[simp] theorem j0PaletteLeading78 : (nodePalette.get (nodePaletteIndex 46)).leading = 5 := by decide +kernel
@[simp] theorem j0PaletteKind79 : (nodePalette.get (nodePaletteIndex 47)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho79 : NodePole.rho (nodePalette.get (nodePaletteIndex 47)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading79 : (nodePalette.get (nodePaletteIndex 47)).leading = 8 := by decide +kernel
@[simp] theorem j0PaletteKind80 : (nodePalette.get (nodePaletteIndex 48)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho80 : NodePole.rho (nodePalette.get (nodePaletteIndex 48)).pole = -3 := by decide +kernel
@[simp] theorem j0PaletteLeading80 : (nodePalette.get (nodePaletteIndex 48)).leading = 9 := by decide +kernel
@[simp] theorem j0PaletteKind81 : (nodePalette.get (nodePaletteIndex 49)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho81 : NodePole.rho (nodePalette.get (nodePaletteIndex 49)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading81 : (nodePalette.get (nodePaletteIndex 49)).leading = 11 := by decide +kernel
@[simp] theorem j0PaletteKind82 : (nodePalette.get (nodePaletteIndex 50)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho82 : NodePole.rho (nodePalette.get (nodePaletteIndex 50)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading82 : (nodePalette.get (nodePaletteIndex 50)).leading = 12 := by decide +kernel
@[simp] theorem j0PaletteKind83 : (nodePalette.get (nodePaletteIndex 51)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho83 : NodePole.rho (nodePalette.get (nodePaletteIndex 51)).pole = -4 := by decide +kernel
@[simp] theorem j0PaletteLeading83 : (nodePalette.get (nodePaletteIndex 51)).leading = 13 := by decide +kernel
@[simp] theorem j0PaletteKind84 : (nodePalette.get (nodePaletteIndex 52)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho84 : NodePole.rho (nodePalette.get (nodePaletteIndex 52)).pole = -5 := by decide +kernel
@[simp] theorem j0PaletteLeading84 : (nodePalette.get (nodePaletteIndex 52)).leading = 13 := by decide +kernel
@[simp] theorem j0PaletteKind85 : (nodePalette.get (nodePaletteIndex 53)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho85 : NodePole.rho (nodePalette.get (nodePaletteIndex 53)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading85 : (nodePalette.get (nodePaletteIndex 53)).leading = 16 := by decide +kernel
@[simp] theorem j0PaletteKind86 : (nodePalette.get (nodePaletteIndex 54)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho86 : NodePole.rho (nodePalette.get (nodePaletteIndex 54)).pole = -6 := by decide +kernel
@[simp] theorem j0PaletteLeading86 : (nodePalette.get (nodePaletteIndex 54)).leading = 17 := by decide +kernel
@[simp] theorem j0PaletteKind87 : (nodePalette.get (nodePaletteIndex 55)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho87 : NodePole.rho (nodePalette.get (nodePaletteIndex 55)).pole = -7 := by decide +kernel
@[simp] theorem j0PaletteLeading87 : (nodePalette.get (nodePaletteIndex 55)).leading = 19 := by decide +kernel
@[simp] theorem j0PaletteKind88 : (nodePalette.get (nodePaletteIndex 56)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho88 : NodePole.rho (nodePalette.get (nodePaletteIndex 56)).pole = -7 := by decide +kernel
@[simp] theorem j0PaletteLeading88 : (nodePalette.get (nodePaletteIndex 56)).leading = 20 := by decide +kernel
@[simp] theorem j0PaletteKind89 : (nodePalette.get (nodePaletteIndex 57)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho89 : NodePole.rho (nodePalette.get (nodePaletteIndex 57)).pole = -7 := by decide +kernel
@[simp] theorem j0PaletteLeading89 : (nodePalette.get (nodePaletteIndex 57)).leading = 21 := by decide +kernel
@[simp] theorem j0PaletteKind90 : (nodePalette.get (nodePaletteIndex 58)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho90 : NodePole.rho (nodePalette.get (nodePaletteIndex 58)).pole = -8 := by decide +kernel
@[simp] theorem j0PaletteLeading90 : (nodePalette.get (nodePaletteIndex 58)).leading = 21 := by decide +kernel
@[simp] theorem j0PaletteKind91 : (nodePalette.get (nodePaletteIndex 59)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho91 : NodePole.rho (nodePalette.get (nodePaletteIndex 59)).pole = -9 := by decide +kernel
@[simp] theorem j0PaletteLeading91 : (nodePalette.get (nodePaletteIndex 59)).leading = 25 := by decide +kernel
@[simp] theorem j0PaletteKind92 : (nodePalette.get (nodePaletteIndex 60)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho92 : NodePole.rho (nodePalette.get (nodePaletteIndex 60)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading92 : (nodePalette.get (nodePaletteIndex 60)).leading = 28 := by decide +kernel
@[simp] theorem j0PaletteKind93 : (nodePalette.get (nodePaletteIndex 61)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho93 : NodePole.rho (nodePalette.get (nodePaletteIndex 61)).pole = -10 := by decide +kernel
@[simp] theorem j0PaletteLeading93 : (nodePalette.get (nodePaletteIndex 61)).leading = 29 := by decide +kernel
@[simp] theorem j0PaletteKind94 : (nodePalette.get (nodePaletteIndex 62)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho94 : NodePole.rho (nodePalette.get (nodePaletteIndex 62)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading94 : (nodePalette.get (nodePaletteIndex 62)).leading = 31 := by decide +kernel
@[simp] theorem j0PaletteKind95 : (nodePalette.get (nodePaletteIndex 63)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho95 : NodePole.rho (nodePalette.get (nodePaletteIndex 63)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading95 : (nodePalette.get (nodePaletteIndex 63)).leading = 32 := by decide +kernel
@[simp] theorem j0PaletteKind96 : (nodePalette.get (nodePaletteIndex 64)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho96 : NodePole.rho (nodePalette.get (nodePaletteIndex 64)).pole = -11 := by decide +kernel
@[simp] theorem j0PaletteLeading96 : (nodePalette.get (nodePaletteIndex 64)).leading = 33 := by decide +kernel
@[simp] theorem j0PaletteKind97 : (nodePalette.get (nodePaletteIndex 65)).kind = NodePole.Kind.B := by rfl
@[simp] theorem j0PaletteRho97 : NodePole.rho (nodePalette.get (nodePaletteIndex 65)).pole = -12 := by decide +kernel
@[simp] theorem j0PaletteLeading97 : (nodePalette.get (nodePaletteIndex 65)).leading = 33 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0PaletteValues
