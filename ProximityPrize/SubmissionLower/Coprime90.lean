import ProximityPrize.SubmissionLower.Tangent87
/-! Seed polynomials of prime degree remain irreducible on a head of smaller top degree.
The argument uses the tower law and does not assume separability. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6990
open Polynomial Module
open scoped Polynomial

section Fields
variable {K E:Type} [Field K] [Field E] [Algebra K E]

theorem coprimeExtension (f:K[X]) (hf:Irreducible f)
    (cop:f.natDegree.Coprime (finrank K E)) :
    Irreducible (f.map (algebraMap K E)) := by
  classical
  have hn : f.map (algebraMap K E) ≠ 0 := map_ne_zero hf.ne_zero
  have hdeg : (f.map (algebraMap K E)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap K E).injective f
  obtain ⟨r,ir,hr⟩ := exists_irreducible_of_natDegree_pos (hf.natDegree_pos.trans_eq hdeg.symm)
  letI : Fact (Irreducible r) := ⟨ir⟩
  let L := AdjoinRoot r
  let x : L := AdjoinRoot.root r
  have hx : aeval x f = 0 := by
    rw [← eval_map_algebraMap,AdjoinRoot.algebraMap_eq',← map_map,eval_map]
    obtain ⟨u,hu⟩:=hr
    rw [hu,eval₂_mul,AdjoinRoot.eval₂_root,zero_mul]
  have dvd : f.natDegree ∣ finrank K L := by
    have H := minpoly.Irreducible.eq_minpoly hf hx
    have nz:=hf.ne_zero
    rw [H,natDegree_C_mul (leadingCoeff_ne_zero.mpr nz)]
    apply minpoly.degree_dvd
    rw [← minpoly.ne_zero_iff]
    intro h
    exact nz (by rwa [H,h,mul_zero])
  have eq : finrank E L = r.natDegree := (AdjoinRoot.powerBasis ir.ne_zero).finrank
  have tower : finrank K E * finrank E L = finrank K L :=
    finrank_mul_finrank K E L
  rw [← tower,eq] at dvd
  have high := Nat.le_of_dvd ir.natDegree_pos (cop.dvd_of_dvd_mul_left dvd)
  exact (associated_of_dvd_of_natDegree_le hr hn (hdeg.trans_le high)).irreducible_iff.mp ir

end Fields
end Koala6990
end
