import ProximityPrize.SubmissionBinaryLower.LinePayer77
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
theorem mkWork77 {t n m v db dt du ix back boost j l0 k0 kb:ℚ}
 (hl0:0<=l0) (hLine:40*k0-27*l0<=40*kb)
 (hp:PaymentRows t n m v db dt du ix back j l0 k0 boost)
 (hc:CenterRows t n m v db dt du ix back j 0 kb boost)
 (ht2:Tier2Rows t n m v db dt du ix back j 0 kb boost)
 (ht3:Tier3Rows t n m v db dt du ix back j 0 kb boost)
 (htap:TaperRows t n m v db dt du ix back j 0 kb boost) :
 ucl.Work77 t n m v db dt du ix back boost j l0 k0:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact hp.g5D81
 ·exact hp.g5D82
 ·exact hp.g5D83
 ·exact hp.g5D84
 ·exact hp.g5D85
 ·exact hp.g5D86
 ·exact hp.g5D87
 ·exact hp.g5D88
 ·exact hp.g5D89
 ·exact hp.g5D90
 ·exact hp.g5D91
 ·exact hp.g5D92
 ·exact hp.g5D93
 ·exact hp.g5D94
 ·exact hp.g5D95
 ·exact hp.g5D96
 ·exact hp.g5D97
 ·exact hp.g5D98
 ·exact hp.g5D99
 ·exact hp.g5D100
 ·exact hp.g5D101
 ·exact hp.g5D102
 ·exact hp.g5D103
 ·exact hp.g5D104
 ·exact hp.uCeS41
 ·exact hp.uCeS42
 ·exact hp.uCeS43
 ·exact hp.uCeS44
 ·exact hp.uCeS45
 ·exact hp.uCeS46
 ·exact hp.g5D67
 ·exact (by linear_combination hc.gG2center10+112000*hLine)
 ·exact (by linear_combination hc.gG2center11+11120000*hLine)
 ·exact (by linear_combination hc.gG2center12+690000*hLine)
 ·exact (by linear_combination hc.gG2center13+10960000*hLine)
 ·exact (by linear_combination hc.gG2center14+2720000*hLine)
 ·exact (by linear_combination hc.gG2center15+432000*hLine)
 ·exact (by linear_combination hc.gG2center16+670000*hLine)
 ·exact (by linear_combination hc.gG2center17+10640000*hLine)
 ·exact (by linear_combination hc.gG2center18+2640000*hLine)
 ·exact (by linear_combination hc.gG2center19+10480000*hLine)
 ·exact (by linear_combination hc.gG2center20+26000*hLine)
 ·exact (by linear_combination hc.gG2center21+10320000*hLine)
 ·exact (by linear_combination hc.gG2center22+2560000*hLine)
 ·exact (by linear_combination hc.gG2center5+464000*hLine)
 ·exact (by linear_combination hc.gG2center6+2880000*hLine)
 ·exact (by linear_combination hc.gG2center8+710000*hLine)
 ·exact (by linear_combination hc.gG2center9+11280000*hLine)
 ·exact (by linear_combination hc.gG2phi1110+11120000*hLine+23760000*hl0)
 ·exact (by linear_combination hc.gG2phi1410+2720000*hLine+7560000*hl0)
 ·exact (by linear_combination hc.gG2phi1710+10640000*hLine+36720000*hl0)
 ·exact (by linear_combination hc.gG2phi2010+26000*hLine+108000*hl0)
 ·exact (by linear_combination hc.gG2phi2210+2560000*hLine+11880000*hl0)
 ·exact (by linear_combination hc.uCeN12+690000*hLine)
 ·exact (by linear_combination hc.uCeS34+112000*hLine)
 ·exact (by linear_combination hc.uCeS36+11280000*hLine)
 ·exact Or.imp (fun h => ⟨⟨⟨⟨(by linear_combination h.1.1.1.1+11120000*hLine),(by linear_combination h.1.1.1.2+464000*hLine)⟩,⟨(by linear_combination h.1.1.2.1+710000*hLine),(by linear_combination h.1.1.2.2+2720000*hLine)⟩⟩,⟨⟨(by linear_combination h.1.2.1.1+10640000*hLine),(by linear_combination h.1.2.1.2+26000*hLine)⟩,⟨(by linear_combination h.1.2.2.1+2560000*hLine),⟨(by linear_combination h.1.2.2.2.1+2960000*hLine),(by linear_combination h.1.2.2.2.2+730000*hLine)⟩⟩⟩⟩,⟨⟨⟨(by linear_combination h.2.1.1.1+2880000*hLine),(by linear_combination h.2.1.1.2+11280000*hLine)⟩,⟨(by linear_combination h.2.1.2.1+112000*hLine),⟨(by linear_combination h.2.1.2.2.1+690000*hLine),(by linear_combination h.2.1.2.2.2+10960000*hLine)⟩⟩⟩,⟨⟨(by linear_combination h.2.2.1.1+432000*hLine),(by linear_combination h.2.2.1.2+670000*hLine)⟩,⟨(by linear_combination h.2.2.2.1+2640000*hLine),⟨(by linear_combination h.2.2.2.2.1+10480000*hLine),(by linear_combination h.2.2.2.2.2+10320000*hLine)⟩⟩⟩⟩⟩) (fun h => h) ht2.g5D107
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+1370000*hLine),⟨(by linear_combination h.2.1+680000*hLine),(by linear_combination h.2.2+1350000*hLine)⟩⟩) (fun h => h) ht3.g5D53
 ·exact Or.imp (fun h => (by linear_combination h+680000*hLine)) (fun h => h) ht3.g5D54
 ·exact Or.imp (fun h => (by linear_combination h+1330000*hLine)) (fun h => h) ht3.g5D55
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+1310000*hLine),(by linear_combination h.2+650000*hLine)⟩) (fun h => h) ht3.g5D56
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+1310000*hLine),⟨(by linear_combination h.2.1+650000*hLine),(by linear_combination h.2.2+1290000*hLine)⟩⟩) (fun h => h) ht3.g5D57
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+1310000*hLine),(by linear_combination h.2+650000*hLine)⟩) (fun h => h) ht3.g5D58
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+1310000*hLine),⟨(by linear_combination h.2.1+650000*hLine),(by linear_combination h.2.2+1290000*hLine)⟩⟩) (fun h => h) ht3.g5D59
 ·exact Or.imp (fun h => (by linear_combination h+650000*hLine)) (fun h => h) ht3.g5D60
 ·exact Or.imp (fun h => (by linear_combination h+650000*hLine)) (fun h => h) ht3.g5D61
 ·exact Or.imp (fun h => (by linear_combination h+640000*hLine)) (fun h => h) ht3.g5D62
 ·exact Or.imp (fun h => (by linear_combination h+640000*hLine)) (fun h => h) ht3.g5D63
 ·exact Or.imp (fun h => ⟨⟨⟨⟨⟨(by linear_combination h.1.1.1.1.1+1430000*hLine),(by linear_combination h.1.1.1.1.2+1430000*hLine)⟩,⟨(by linear_combination h.1.1.1.2.1+710000*hLine),(by linear_combination h.1.1.1.2.2+710000*hLine)⟩⟩,⟨⟨(by linear_combination h.1.1.2.1.1+1410000*hLine),(by linear_combination h.1.1.2.1.2+1410000*hLine)⟩,⟨(by linear_combination h.1.1.2.2.1+28000*hLine),(by linear_combination h.1.1.2.2.2+700000*hLine)⟩⟩⟩,⟨⟨⟨(by linear_combination h.1.2.1.1.1+1390000*hLine),(by linear_combination h.1.2.1.1.2+1390000*hLine)⟩,⟨(by linear_combination h.1.2.1.2.1+690000*hLine),(by linear_combination h.1.2.1.2.2+690000*hLine)⟩⟩,⟨⟨(by linear_combination h.1.2.2.1.1+1370000*hLine),(by linear_combination h.1.2.2.1.2+1370000*hLine)⟩,⟨(by linear_combination h.1.2.2.2.1+680000*hLine),(by linear_combination h.1.2.2.2.2+680000*hLine)⟩⟩⟩⟩,⟨⟨⟨⟨(by linear_combination h.2.1.1.1.1+54000*hLine),(by linear_combination h.2.1.1.1.2+1350000*hLine)⟩,⟨(by linear_combination h.2.1.1.2.1+670000*hLine),(by linear_combination h.2.1.1.2.2+670000*hLine)⟩⟩,⟨⟨(by linear_combination h.2.1.2.1.1+1330000*hLine),(by linear_combination h.2.1.2.1.2+1330000*hLine)⟩,⟨(by linear_combination h.2.1.2.2.1+660000*hLine),(by linear_combination h.2.1.2.2.2+660000*hLine)⟩⟩⟩,⟨⟨⟨(by linear_combination h.2.2.1.1.1+1310000*hLine),(by linear_combination h.2.2.1.1.2+1310000*hLine)⟩,⟨(by linear_combination h.2.2.1.2.1+26000*hLine),(by linear_combination h.2.2.1.2.2+650000*hLine)⟩⟩,⟨⟨(by linear_combination h.2.2.2.1.1+1290000*hLine),(by linear_combination h.2.2.2.1.2+1290000*hLine)⟩,⟨(by linear_combination h.2.2.2.2.1+640000*hLine),(by linear_combination h.2.2.2.2.2+640000*hLine)⟩⟩⟩⟩⟩) (fun h => h) ht3.g5D64
 ·exact Or.imp (fun h => (by linear_combination h+5400000*hLine)) (fun h => h) htap.g5D69
 ·exact Or.imp (fun h => (by linear_combination h+650000*hLine)) (fun h => h) htap.g5D70
 ·exact Or.imp (fun h => (by linear_combination h+5160000*hLine)) (fun h => h) htap.g5D71
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+5320000*hLine),(by linear_combination h.2+650000*hLine)⟩) (fun h => h) htap.g5D72
 ·exact Or.imp (fun h => ⟨(by linear_combination h.1+5240000*hLine),(by linear_combination h.2+650000*hLine)⟩) (fun h => h) htap.g5D73
 ·exact Or.imp (fun h => (by linear_combination h+650000*hLine)) (fun h => h) htap.g5D74
 ·exact Or.imp (fun h => (by linear_combination h+5160000*hLine)) (fun h => h) htap.g5D75
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
