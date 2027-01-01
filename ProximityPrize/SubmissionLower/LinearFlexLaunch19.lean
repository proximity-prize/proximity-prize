import ProximityPrize.SubmissionLower.OrchardTwin19
import ProximityPrize.SubmissionLower.LinearFlexSumG19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowF_3:matchF 3:=by decide+kernel
theorem rowF_4:matchF 4:=by decide+kernel
theorem rowF_5:matchF 5:=by decide+kernel
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowF_6:matchF 6:=by decide+kernel
theorem rowF_7:matchF 7:=by decide+kernel
theorem rowF_8:matchF 8:=by decide+kernel
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowF_9:matchF 9:=by decide+kernel
theorem nz5B:matchF 10:=by decide+kernel
theorem nz5C:matchF 11:=by decide+kernel
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz5D:matchF 12 :=Kq
theorem nz5E:matchF 13 :=Kq
theorem nz5F:matchF 14 :=Kq
theorem nz5G:matchF 15 :=Kq
theorem nz5H:matchF 16 :=Kq
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz5I:matchF 17 :=Kq
theorem nz5J:matchF 18 :=Kq
theorem nz5K:matchF 19 :=Kq
theorem nz5L:matchF 20 :=Kq
theorem nz5M:matchF 21 :=Kq
theorem nz5N:matchF 22 :=Kq
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz5O:matchF 23 :=Kq
theorem nz5P:matchF 24 :=Kq
theorem nz5Q:matchF 25 :=Kq
theorem nz5R:matchF 26 :=Kq
theorem nz5S:matchF 27 :=Kq
theorem nz5T:matchF 28 :=Kq
theorem nz5U:matchF 29 :=Kq
theorem nz5V:matchF 30 :=Kq
theorem nz5W:matchF 31 :=Kq
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowF_0:matchF 0:=by decide+kernel
theorem rowF_1:matchF 1:=by decide+kernel
theorem rowF_2:matchF 2:=by decide+kernel
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem checkedF(d:ℕ)(hd:d<32):matchF d:=by
 interval_cases d
 · exact rowF_0
 · exact rowF_1
 · exact rowF_2
 · exact rowF_3
 · exact rowF_4
 · exact rowF_5
 · exact rowF_6
 · exact rowF_7
 · exact rowF_8
 · exact rowF_9
 · exact nz5B
 · exact nz5C
 · exact nz5D
 · exact nz5E
 · exact nz5F
 · exact nz5G
 · exact nz5H
 · exact nz5I
 · exact nz5J
 · exact nz5K
 · exact nz5L
 · exact nz5M
 · exact nz5N
 · exact nz5O
 · exact nz5P
 · exact nz5Q
 · exact nz5R
 · exact nz5S
 · exact nz5T
 · exact nz5U
 · exact nz5V
 · exact nz5W
theorem base_count:spanSize base 132178 (158*178286)=50349504109930∧base.bill 0≤192618437:=by
 refine⟨?_,(bill_rows base tabF1 (fun d hd=>(checkedF d hd).2)).trans (by decide+kernel)⟩
 rw[area_rows base _ tabF0 (fun d hd=>(checkedF d hd).1)]
 decide+kernel
end Aster71.Contact.LinearFlex19
end
end
section
set_option maxHeartbeats 15400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem surplus:262144*debit<capacity 178286 132178:=inequality base_count side_count
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
open ProximityPrize.Benchmark Koala73.Protocol
variable{k:Type} [Field k][CharP k 2130706433]
/-- A simultaneous ninth-order relation with the four primary variables. -/
theorem exists_equation(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃(F:Form k) (G:Fin 6→Form k),Result ρ fam F G:=
 from_capacity ρ fam fit surplus
/-- The same relation over the rational function field, with natural number
    indices and all entries after the sixth extended by zero. -/
theorem exists_linear(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178)
  (E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP E 2130706433]:
  ∃(P:MvPolynomial (Fin 4) E) (Q:ℕ→MvPolynomial (Fin 4) E),
   LinearData k E (fieldJet E ρ fam) fam.labels P Q:=by
 obtain⟨F,G,h⟩:=exists_equation ρ fam fit
 exact⟨_,_,h.toField⟩
end Aster71.Contact.LinearFlex19
end
end
