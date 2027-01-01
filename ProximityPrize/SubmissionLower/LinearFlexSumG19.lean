import ProximityPrize.SubmissionLower.OrchardTwin19
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_2:matchG 2:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_3:matchG 3:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_4:matchG 4:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_5:matchG 5:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_0:matchG 0:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem rowG_1:matchG 1:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem nz5X:matchG 10:=Sea19.collect (by decide+kernel)
theorem nz5Y:matchG 11:=Sea19.collect (by decide+kernel)
end Aster71.Contact.LinearFlex19
end
end
section
noncomputable section
namespace Aster71.Contact.LinearFlex19
theorem checkedG(d:ℕ)(hd:d<31):matchG d:=by
 interval_cases d
 · exact rowG_0
 · exact rowG_1
 · exact rowG_2
 · exact rowG_3
 · exact rowG_4
 · exact rowG_5
 · exact rowG_6
 · exact rowG_7
 · exact rowG_8
 · exact rowG_9
 · exact nz5X
 · exact nz5Y
 · exact nz5Z
 · exact nz50
 · exact nz51
 · exact nz52
 · exact nz53
 · exact nz54
 · exact nz55
 · exact nz56
 · exact nz57
 · exact nz58
 · exact nz59
 · exact nz6a
 · exact nz6b
 · exact nz6c
 · exact nz6d
 · exact nz6e
 · exact nz6f
 · exact nz6g
 · exact nz6h
theorem side_count:spanSize (side 158) 132178 (158*178286-132178)=42938878718870 ∧
   (side 158).bill 0≤166158143∧(side 148).bill 0≤141654813 ∧
   pairCost=9796953:=by
 refine⟨?_,(bill_rows (side 158) tabG1 (fun d hd=>(checkedG d hd).2.1)).trans (by decide+kernel),
  (bill_rows (side 148) tabG2 (fun d hd=>(checkedG d hd).2.2.1)).trans (by decide+kernel), ?_⟩
 · rw[area_rows (side 158) _ tabG0 (fun d hd=>(checkedG d hd).1)]
   decide+kernel
 · rw[low_rows tabG3 (fun d hd=>(checkedG d hd).2.2.2)]
   decide+kernel
end Aster71.Contact.LinearFlex19
end
end
