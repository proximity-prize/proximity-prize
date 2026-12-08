import ProximityPrize.SubmissionBinaryLower.ScalarLargeGap6407
set_option Elab.async false

section Sec_sc_b1a_0
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers1a slab target
private theorem sc_b1a_0_src : varsKerDExact 1048575 1802241907 105=76879491288986 ∧ gMoment 1048575 1802241907 105=46640916642969676 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_cof : varsKerDExact 1048575 1796999032 104=75739858388193 ∧ gMoment 1048575 1796999032 104=45798959210362958 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_0_qL : B6402ProfileSecant.vquotLbQ 1802241907 1 600 105 (5242874/1048575) = (88517138546505309/58640564224000000) := by
  change ((varsKerDExact 1048575 1802241907 105:ℚ)-varsKerDUpperQ 1048575 ((1802241907:ℚ)-(5242874/1048575)*1048575) 104) / _ = _
  rw [sc_b1a_0_src.1, show ((1802241907:ℚ)-(5242874/1048575)*1048575)=(((1796999033:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 1796999033 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 1796999033 1=635351449663765386228 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_0_qR : B6402ProfileSecant.vquotLbQ 1802241907 1 600 105 5 = (34763097060747701/23029748858880000) := by
  change ((varsKerDExact 1048575 1802241907 105:ℚ)-varsKerDUpperQ 1048575 ((1802241907:ℚ)-5*1048575) 104) / _ = _
  rw [sc_b1a_0_src.1, show ((1802241907:ℚ)-5*1048575)=(((1796999032:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 1796999032 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 1796999032 1=635351448935082341825 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_0 : Ticket := ⟨⟨1802241907,5242875,600,105,0,0,1,4382430868,(5242874/1048575),5⟩,86,2242643512,2138,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_0_valid : soundScalarTicket 20972 sc_b1a_0=true := by decide +kernel
private theorem sc_b1a_0_slope : B6402EndpointBudget.slope sc_b1a_0.plan=(728683044403/6039797760000) := by
  change (B6402ProfileSecant.vquotLbQ 1802241907 1 600 105 5-B6402ProfileSecant.vquotLbQ 1802241907 1 600 105 (5242874/1048575))/(_-_)=_
  rw [sc_b1a_0_qR,sc_b1a_0_qL]; decide +kernel
private def sc_b1a_0w : Weights := [(0,(2556214716177/1000000)),(1,(1278107358089/1000000)),(2,(1/1000000)),(4,(1917161037133/1000000)),(5,(159763419761/250000)),(6,(3716376063378299/562500)),(8,(398934101162609538151/754974720000))]
private def sc_b1a_0r : Row := ⟨[(0,(228392985302327/36000)),(1,(792673520637733/120000)),(2,(2378480680562111/360000)),(3,(31740419474047/5000)),(22,(-399175335618750820579/754974720000))],(11433076886329967270975069/2878718607360000)⟩
private theorem sc_b1a_0c0 : weightedCost sc_b1a_0.plan sc_b1a_0.d 0 4382430343 5=2283929853023270 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430343+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_0_l0.1,sc_b1a_0_l1.1,sc_b1a_0_l0.2,sc_b1a_0_l1.2]; decide +kernel
private theorem sc_b1a_0c1 : weightedCost sc_b1a_0.plan sc_b1a_0.d 1 4382430343 5=2378020561913199 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430343+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_0_l2.1,sc_b1a_0_l3.1,sc_b1a_0_l2.2,sc_b1a_0_l3.2]; decide +kernel
private theorem sc_b1a_0c2 : weightedCost sc_b1a_0.plan sc_b1a_0.d 2 4382430343 5=2378480680562111 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430343+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_0_l4.1,sc_b1a_0_l5.1,sc_b1a_0_l4.2,sc_b1a_0_l5.2]; decide +kernel
private theorem sc_b1a_0c3 : weightedCost sc_b1a_0.plan sc_b1a_0.d 3 4382430343 5=2285310202131384 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430343+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_0_l6.1,sc_b1a_0_l7.1,sc_b1a_0_l6.2,sc_b1a_0_l7.2]; decide +kernel
private theorem sc_b1a_0T : (sc_b1a_0.plan.cap:ℚ)-sc_b1a_0.plan.s*5=4382430343 := by decide +kernel
private theorem sc_b1a_0bound : B6402EndpointBudget.rhs sc_b1a_0.plan 5=(11433076886329967270975069/2878718607360000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_0T]
  change (B6402ProfileSecant.vquotLbQ 1802241907 1 600 105 (5242874/1048575)-B6402EndpointBudget.slope sc_b1a_0.plan*(5242874/1048575))*(4382430343+1)+
    (5*(varsKerDExact 1048575 1796999032 104:ℚ)-1*((gMoment 1048575 1802241907 105:ℚ)-gMoment 1048575 1796999032 104))/_=_
  rw [sc_b1a_0_qL,sc_b1a_0_slope,sc_b1a_0_cof.1,sc_b1a_0_src.2,sc_b1a_0_cof.2]; decide +kernel
private theorem sc_b1a_0_val : target sc_b1a_0.plan sc_b1a_0.d 5=sc_b1a_0r := by
  unfold target; dsimp only
  rw [sc_b1a_0T,sc_b1a_0bound,sc_b1a_0_slope,sc_b1a_0c0,sc_b1a_0c1,sc_b1a_0c2,sc_b1a_0c3]; decide +kernel
private theorem sc_b1a_0_prf : certifies 23 (slab (5242874/1048575) 5) sc_b1a_0w sc_b1a_0r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_0 : Covers1a (5242874/1048575) 5 := leaf1a sc_b1a_0 sc_b1a_0_valid sc_b1a_0w (BinaryRowFive.checked_as _ _ sc_b1a_0_val sc_b1a_0_prf)
private theorem sc_b1a_1_src : varsKerDExact 1048575 1801114619 105=76780396702557 ∧ gMoment 1048575 1801114619 105=46553248037766950 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_cof : varsKerDExact 1048575 1795858636 104=75640830359475 ∧ gMoment 1048575 1795858636 104=45711621766868894 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_1_qL : B6402ProfileSecant.vquotLbQ 1801114619 1 600 105 5 = (3183252300953190317/2111060312064000000) := by
  change ((varsKerDExact 1048575 1801114619 105:ℚ)-varsKerDUpperQ 1048575 ((1801114619:ℚ)-5*1048575) 104) / _ = _
  rw [sc_b1a_1_src.1, show ((1801114619:ℚ)-5*1048575)=(((1795871744:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 1795871744 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 1795871744 1=634530278876210079249 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_1_qR : B6402ProfileSecant.vquotLbQ 1801114619 1 600 105 (401/80) = (815727076356403891277/540431439888384000000) := by
  change ((varsKerDExact 1048575 1801114619 105:ℚ)-varsKerDUpperQ 1048575 ((1801114619:ℚ)-(401/80)*1048575) 104) / _ = _
  rw [sc_b1a_1_src.1, show ((1801114619:ℚ)-(401/80)*1048575)=(((28733738189:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28733738189 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28733738189 16=162437307930372618777369 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_1 : Ticket := ⟨⟨1801114619,5255983,600,105,0,0,1,4382430868,5,(401/80)⟩,86,2242892564,2138,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_1_valid : soundScalarTicket 20972 sc_b1a_1=true := by decide +kernel
private theorem sc_b1a_1_slope : B6402EndpointBudget.slope sc_b1a_1.plan=(51783758109/429496729600) := by
  change (B6402ProfileSecant.vquotLbQ 1801114619 1 600 105 (401/80)-B6402ProfileSecant.vquotLbQ 1801114619 1 600 105 5)/(_-_)=_
  rw [sc_b1a_1_qR,sc_b1a_1_qL]; decide +kernel
private def sc_b1a_1w : Weights := [(0,(2556214716177/1000000)),(1,(1278107358089/1000000)),(2,(1/1000000)),(4,(1917161037133/1000000)),(5,(159763419761/250000)),(6,(3716376063378299/562500)),(8,(708754616442255406053/1342177280000))]
private def sc_b1a_1r : Row := ⟨[(0,(228392985302327/36000)),(1,(792673520637733/120000)),(2,(2378480680562111/360000)),(3,(31740419474047/5000)),(22,(-28367339107904707437/53687091200))],(16746279384066611903725030571/4222120624128000000)⟩
private theorem sc_b1a_1c0 : weightedCost sc_b1a_1.plan sc_b1a_1.d 0 4382430343 5=2283929853023270 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430343+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_1_l0.1,sc_b1a_1_l1.1,sc_b1a_1_l0.2,sc_b1a_1_l1.2]; decide +kernel
private theorem sc_b1a_1c1 : weightedCost sc_b1a_1.plan sc_b1a_1.d 1 4382430343 5=2378020561913199 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430343+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_1_l2.1,sc_b1a_1_l3.1,sc_b1a_1_l2.2,sc_b1a_1_l3.2]; decide +kernel
private theorem sc_b1a_1c2 : weightedCost sc_b1a_1.plan sc_b1a_1.d 2 4382430343 5=2378480680562111 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430343+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_1_l4.1,sc_b1a_1_l5.1,sc_b1a_1_l4.2,sc_b1a_1_l5.2]; decide +kernel
private theorem sc_b1a_1c3 : weightedCost sc_b1a_1.plan sc_b1a_1.d 3 4382430343 5=2285310202131384 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430343+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_1_l6.1,sc_b1a_1_l7.1,sc_b1a_1_l6.2,sc_b1a_1_l7.2]; decide +kernel
private theorem sc_b1a_1T : (sc_b1a_1.plan.cap:ℚ)-sc_b1a_1.plan.s*5=4382430343 := by decide +kernel
private theorem sc_b1a_1bound : B6402EndpointBudget.rhs sc_b1a_1.plan 5=(16746279384066611903725030571/4222120624128000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_1T]
  change (B6402ProfileSecant.vquotLbQ 1801114619 1 600 105 5-B6402EndpointBudget.slope sc_b1a_1.plan*5)*(4382430343+1)+
    (5*(varsKerDExact 1048575 1795858636 104:ℚ)-1*((gMoment 1048575 1801114619 105:ℚ)-gMoment 1048575 1795858636 104))/_=_
  rw [sc_b1a_1_qL,sc_b1a_1_slope,sc_b1a_1_cof.1,sc_b1a_1_src.2,sc_b1a_1_cof.2]; decide +kernel
private theorem sc_b1a_1_val : target sc_b1a_1.plan sc_b1a_1.d 5=sc_b1a_1r := by
  unfold target; dsimp only
  rw [sc_b1a_1T,sc_b1a_1bound,sc_b1a_1_slope,sc_b1a_1c0,sc_b1a_1c1,sc_b1a_1c2,sc_b1a_1c3]; decide +kernel
private theorem sc_b1a_1_prf : certifies 23 (slab 5 (401/80)) sc_b1a_1w sc_b1a_1r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_1 : Covers1a 5 (401/80) := leaf1a sc_b1a_1 sc_b1a_1_valid sc_b1a_1w (BinaryRowFive.checked_as _ _ sc_b1a_1_val sc_b1a_1_prf)
private theorem sc_b1a_2_src : varsKerDExact 1048575 1799987417 105=76681373191232 ∧ gMoment 1048575 1799987417 105=46465695217899022 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_cof : varsKerDExact 1048575 1794718327 104=75541874173716 ∧ gMoment 1048575 1794718327 104=45624401089101720 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_2_qL : B6402ProfileSecant.vquotLbQ 1799987417 1 600 105 (401/80) = (54324355760956709411/36028762659225600000) := by
  change ((varsKerDExact 1048575 1799987417 105:ℚ)-varsKerDUpperQ 1048575 ((1799987417:ℚ)-(401/80)*1048575) 104) / _ = _
  rw [sc_b1a_2_src.1, show ((1799987417:ℚ)-(401/80)*1048575)=(((28715702957:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28715702957 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28715702957 16=162227241981660949407705 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_2_qR : B6402ProfileSecant.vquotLbQ 1799987417 1 600 105 (201/40) = (13594654843401590611/9007190664806400000) := by
  change ((varsKerDExact 1048575 1799987417 105:ℚ)-varsKerDUpperQ 1048575 ((1799987417:ℚ)-(201/40)*1048575) 104) / _ = _
  rw [sc_b1a_2_src.1, show ((1799987417:ℚ)-(201/40)*1048575)=(((14357746621:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 14357746621 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 14357746621 8=40556200029772928755305 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_2 : Ticket := ⟨⟨1799987417,5269090,600,105,0,0,1,4382430796,(401/80),(201/40)⟩,86,2243141597,2139,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_2_valid : soundScalarTicket 20972 sc_b1a_2=true := by decide +kernel
private theorem sc_b1a_2_slope : B6402EndpointBudget.slope sc_b1a_2.plan=(3881239728893/32212254720000) := by
  change (B6402ProfileSecant.vquotLbQ 1799987417 1 600 105 (201/40)-B6402ProfileSecant.vquotLbQ 1799987417 1 600 105 (401/80))/(_-_)=_
  rw [sc_b1a_2_qR,sc_b1a_2_qL]; decide +kernel
private def sc_b1a_2w : Weights := [(0,(2556214674177/1000000)),(1,(1278107337089/1000000)),(2,(1/1000000)),(4,(1917161005633/1000000)),(5,(9985213571/15625)),(6,(7432752004642123/1125000)),(8,(265608903294221495437/503316480000))]
private def sc_b1a_2r : Row := ⟨[(0,(1141964907750019/180000)),(1,(792673507614709/120000)),(2,(2378480641485479/360000)),(3,(3967552369072/625)),(22,(-265769726262339941389/503316480000))],(304074445470802079239007021/76765829529600000)⟩
private theorem sc_b1a_2c0 : weightedCost sc_b1a_2.plan sc_b1a_2.d 0 4382430271 5=2283929815500038 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430271+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_2_l0.1,sc_b1a_2_l1.1,sc_b1a_2_l0.2,sc_b1a_2_l1.2]; decide +kernel
private theorem sc_b1a_2c1 : weightedCost sc_b1a_2.plan sc_b1a_2.d 1 4382430271 5=2378020522844127 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430271+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_2_l2.1,sc_b1a_2_l3.1,sc_b1a_2_l2.2,sc_b1a_2_l3.2]; decide +kernel
private theorem sc_b1a_2c2 : weightedCost sc_b1a_2.plan sc_b1a_2.d 2 4382430271 5=2378480641485479 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430271+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_2_l4.1,sc_b1a_2_l5.1,sc_b1a_2_l4.2,sc_b1a_2_l5.2]; decide +kernel
private theorem sc_b1a_2c3 : weightedCost sc_b1a_2.plan sc_b1a_2.d 3 4382430271 5=2285310164585472 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430271+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_2_l6.1,sc_b1a_2_l7.1,sc_b1a_2_l6.2,sc_b1a_2_l7.2]; decide +kernel
private theorem sc_b1a_2T : (sc_b1a_2.plan.cap:ℚ)-sc_b1a_2.plan.s*5=4382430271 := by decide +kernel
private theorem sc_b1a_2bound : B6402EndpointBudget.rhs sc_b1a_2.plan 5=(304074445470802079239007021/76765829529600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_2T]
  change (B6402ProfileSecant.vquotLbQ 1799987417 1 600 105 (401/80)-B6402EndpointBudget.slope sc_b1a_2.plan*(401/80))*(4382430271+1)+
    (5*(varsKerDExact 1048575 1794718327 104:ℚ)-1*((gMoment 1048575 1799987417 105:ℚ)-gMoment 1048575 1794718327 104))/_=_
  rw [sc_b1a_2_qL,sc_b1a_2_slope,sc_b1a_2_cof.1,sc_b1a_2_src.2,sc_b1a_2_cof.2]; decide +kernel
private theorem sc_b1a_2_val : target sc_b1a_2.plan sc_b1a_2.d 5=sc_b1a_2r := by
  unfold target; dsimp only
  rw [sc_b1a_2T,sc_b1a_2bound,sc_b1a_2_slope,sc_b1a_2c0,sc_b1a_2c1,sc_b1a_2c2,sc_b1a_2c3]; decide +kernel
private theorem sc_b1a_2_prf : certifies 23 (slab (401/80) (201/40)) sc_b1a_2w sc_b1a_2r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_2 : Covers1a (401/80) (201/40) := leaf1a sc_b1a_2 sc_b1a_2_valid sc_b1a_2w (BinaryRowFive.checked_as _ _ sc_b1a_2_val sc_b1a_2_prf)
private theorem sc_b1a_3_src : varsKerDExact 1048575 1798860215 105=76582413341655 ∧ gMoment 1048575 1798860215 105=46378251679294756 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_cof : varsKerDExact 1048575 1793578018 104=75442982404220 ∧ gMoment 1048575 1793578018 104=45537290663488002 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_3_qL : B6402ProfileSecant.vquotLbQ 1798860215 1 600 105 (201/40) = (203704318395371317181/135107859972096000000) := by
  change ((varsKerDExact 1048575 1798860215 105:ℚ)-varsKerDUpperQ 1048575 ((1798860215:ℚ)-(201/40)*1048575) 104) / _ = _
  rw [sc_b1a_3_src.1, show ((1798860215:ℚ)-(201/40)*1048575)=(((14348729005:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 14348729005 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 14348729005 8=40503717928513542560457 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_3_qR : B6402ProfileSecant.vquotLbQ 1798860215 1 600 105 (403/80) = (815630694648587689589/540431439888384000000) := by
  change ((varsKerDExact 1048575 1798860215 105:ℚ)-varsKerDUpperQ 1048575 ((1798860215:ℚ)-(403/80)*1048575) 104) / _ = _
  rw [sc_b1a_3_src.1, show ((1798860215:ℚ)-(403/80)*1048575)=(((28697248295:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28697248295 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28697248295 16=162012431450852862979233 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_3 : Ticket := ⟨⟨1798860215,5282197,600,105,0,0,1,4382430770,(201/40),(403/80)⟩,86,2243390630,2139,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_3_valid : soundScalarTicket 20972 sc_b1a_3=true := by decide +kernel
private theorem sc_b1a_3_slope : B6402EndpointBudget.slope sc_b1a_3.plan=(3878697599611/32212254720000) := by
  change (B6402ProfileSecant.vquotLbQ 1798860215 1 600 105 (403/80)-B6402ProfileSecant.vquotLbQ 1798860215 1 600 105 (201/40))/(_-_)=_
  rw [sc_b1a_3_qR,sc_b1a_3_qL]; decide +kernel
private def sc_b1a_3w : Weights := [(0,(639053664753/250000)),(1,(639053664753/500000)),(4,(1917160994259/1000000)),(5,(639053664753/1000000)),(6,(59462015684361829/9000000)),(8,(566260966857477398799/1073741824000))]
private def sc_b1a_3r : Row := ⟨[(0,(1141964900974991/180000)),(1,(2378020508735851/360000)),(2,(792826875791491/120000)),(3,(1142655075513613/180000)),(22,(-2833020279270474039051/5368709120000))],(178153797974081533539100362977/45035953324032000000)⟩
private theorem sc_b1a_3c0 : weightedCost sc_b1a_3.plan sc_b1a_3.d 0 4382430245 5=2283929801949982 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430245+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_3_l0.1,sc_b1a_3_l1.1,sc_b1a_3_l0.2,sc_b1a_3_l1.2]; decide +kernel
private theorem sc_b1a_3c1 : weightedCost sc_b1a_3.plan sc_b1a_3.d 1 4382430245 5=2378020508735851 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430245+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_3_l2.1,sc_b1a_3_l3.1,sc_b1a_3_l2.2,sc_b1a_3_l3.2]; decide +kernel
private theorem sc_b1a_3c2 : weightedCost sc_b1a_3.plan sc_b1a_3.d 2 4382430245 5=2378480627374473 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430245+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_3_l4.1,sc_b1a_3_l5.1,sc_b1a_3_l4.2,sc_b1a_3_l5.2]; decide +kernel
private theorem sc_b1a_3c3 : weightedCost sc_b1a_3.plan sc_b1a_3.d 3 4382430245 5=2285310151027226 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430245+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_3_l6.1,sc_b1a_3_l7.1,sc_b1a_3_l6.2,sc_b1a_3_l7.2]; decide +kernel
private theorem sc_b1a_3T : (sc_b1a_3.plan.cap:ℚ)-sc_b1a_3.plan.s*5=4382430245 := by decide +kernel
private theorem sc_b1a_3bound : B6402EndpointBudget.rhs sc_b1a_3.plan 5=(178153797974081533539100362977/45035953324032000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_3T]
  change (B6402ProfileSecant.vquotLbQ 1798860215 1 600 105 (201/40)-B6402EndpointBudget.slope sc_b1a_3.plan*(201/40))*(4382430245+1)+
    (5*(varsKerDExact 1048575 1793578018 104:ℚ)-1*((gMoment 1048575 1798860215 105:ℚ)-gMoment 1048575 1793578018 104))/_=_
  rw [sc_b1a_3_qL,sc_b1a_3_slope,sc_b1a_3_cof.1,sc_b1a_3_src.2,sc_b1a_3_cof.2]; decide +kernel
private theorem sc_b1a_3_val : target sc_b1a_3.plan sc_b1a_3.d 5=sc_b1a_3r := by
  unfold target; dsimp only
  rw [sc_b1a_3T,sc_b1a_3bound,sc_b1a_3_slope,sc_b1a_3c0,sc_b1a_3c1,sc_b1a_3c2,sc_b1a_3c3]; decide +kernel
private theorem sc_b1a_3_prf : certifies 23 (slab (201/40) (403/80)) sc_b1a_3w sc_b1a_3r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_3 : Covers1a (201/40) (403/80) := leaf1a sc_b1a_3 sc_b1a_3_valid sc_b1a_3w (BinaryRowFive.checked_as _ _ sc_b1a_3_val sc_b1a_3_prf)
private theorem sc_b1a_4_src : varsKerDExact 1048575 1797733013 105=76483517084603 ∧ gMoment 1048575 1797733013 105=46290917235091316 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_cof : varsKerDExact 1048575 1792437709 104=75344155012822 ∧ gMoment 1048575 1792437709 104=45450290356694604 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_4_qL : B6402ProfileSecant.vquotLbQ 1797733013 1 600 105 (403/80) = (271589450331238112743/180143813296128000000) := by
  change ((varsKerDExact 1048575 1797733013 105:ℚ)-varsKerDUpperQ 1048575 ((1797733013:ℚ)-(403/80)*1048575) 104) / _ = _
  rw [sc_b1a_4_src.1, show ((1797733013:ℚ)-(403/80)*1048575)=(((28679213063:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28679213063 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28679213063 16=161802640589489442790113 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_4_qR : B6402ProfileSecant.vquotLbQ 1797733013 1 600 105 (101/20) = (16991275811211966343/11258988331008000000) := by
  change ((varsKerDExact 1048575 1797733013 105:ℚ)-varsKerDUpperQ 1048575 ((1797733013:ℚ)-(101/20)*1048575) 104) / _ = _
  rw [sc_b1a_4_src.1, show ((1797733013:ℚ)-(101/20)*1048575)=(((7169750837:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 7169750837 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 7169750837 4=10112512620353503915713 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_4 : Ticket := ⟨⟨1797733013,5295304,600,105,0,0,1,4382430744,(403/80),(101/20)⟩,86,2243639663,2139,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_4_valid : soundScalarTicket 20972 sc_b1a_4=true := by decide +kernel
private theorem sc_b1a_4_slope : B6402EndpointBudget.slope sc_b1a_4.plan=(1292051823443/10737418240000) := by
  change (B6402ProfileSecant.vquotLbQ 1797733013 1 600 105 (101/20)-B6402ProfileSecant.vquotLbQ 1797733013 1 600 105 (403/80))/(_-_)=_
  rw [sc_b1a_4_qR,sc_b1a_4_qL]; decide +kernel
private def sc_b1a_4w : Weights := [(0,(639053660961/250000)),(1,(639053660961/500000)),(4,(1917160982883/1000000)),(5,(639053660961/1000000)),(6,(2378480613263467/360000)),(8,(1414724016729222920729/2684354560000))]
private def sc_b1a_4r : Row := ⟨[(0,(380654964733321/60000)),(1,(95120819785103/14400)),(2,(2378480613263467/360000)),(3,(114265506873449/18000)),(22,(-283116347843135382373/536870912000))],(8895866500949301202757667337/2251797666201600000)⟩
private theorem sc_b1a_4c0 : weightedCost sc_b1a_4.plan sc_b1a_4.d 0 4382430219 5=2283929788399926 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430219+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_4_l0.1,sc_b1a_4_l1.1,sc_b1a_4_l0.2,sc_b1a_4_l1.2]; decide +kernel
private theorem sc_b1a_4c1 : weightedCost sc_b1a_4.plan sc_b1a_4.d 1 4382430219 5=2378020494627575 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430219+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_4_l2.1,sc_b1a_4_l3.1,sc_b1a_4_l2.2,sc_b1a_4_l3.2]; decide +kernel
private theorem sc_b1a_4c2 : weightedCost sc_b1a_4.plan sc_b1a_4.d 2 4382430219 5=2378480613263467 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430219+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_4_l4.1,sc_b1a_4_l5.1,sc_b1a_4_l4.2,sc_b1a_4_l5.2]; decide +kernel
private theorem sc_b1a_4c3 : weightedCost sc_b1a_4.plan sc_b1a_4.d 3 4382430219 5=2285310137468980 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430219+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_4_l6.1,sc_b1a_4_l7.1,sc_b1a_4_l6.2,sc_b1a_4_l7.2]; decide +kernel
private theorem sc_b1a_4T : (sc_b1a_4.plan.cap:ℚ)-sc_b1a_4.plan.s*5=4382430219 := by decide +kernel
private theorem sc_b1a_4bound : B6402EndpointBudget.rhs sc_b1a_4.plan 5=(8895866500949301202757667337/2251797666201600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_4T]
  change (B6402ProfileSecant.vquotLbQ 1797733013 1 600 105 (403/80)-B6402EndpointBudget.slope sc_b1a_4.plan*(403/80))*(4382430219+1)+
    (5*(varsKerDExact 1048575 1792437709 104:ℚ)-1*((gMoment 1048575 1797733013 105:ℚ)-gMoment 1048575 1792437709 104))/_=_
  rw [sc_b1a_4_qL,sc_b1a_4_slope,sc_b1a_4_cof.1,sc_b1a_4_src.2,sc_b1a_4_cof.2]; decide +kernel
private theorem sc_b1a_4_val : target sc_b1a_4.plan sc_b1a_4.d 5=sc_b1a_4r := by
  unfold target; dsimp only
  rw [sc_b1a_4T,sc_b1a_4bound,sc_b1a_4_slope,sc_b1a_4c0,sc_b1a_4c1,sc_b1a_4c2,sc_b1a_4c3]; decide +kernel
private theorem sc_b1a_4_prf : certifies 23 (slab (403/80) (101/20)) sc_b1a_4w sc_b1a_4r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_4 : Covers1a (403/80) (101/20) := leaf1a sc_b1a_4 sc_b1a_4_valid sc_b1a_4w (BinaryRowFive.checked_as _ _ sc_b1a_4_val sc_b1a_4_prf)
private theorem sc_b1a_5_src : varsKerDExact 1048575 3593211623 210=609352796868623 ∧ gMoment 1048575 3593211623 210=737481857388710764 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_cof : varsKerDExact 1048575 3587903212 209=604792201408869 ∧ gMoment 1048575 3587903212 209=730747389756981885 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_5_qL : B6402ProfileSecant.vquotLbQ 3593211623 1 1200 210 (101/20) = (611498607975950552437/405323579916288000000) := by
  change ((varsKerDExact 1048575 3593211623 210:ℚ)-varsKerDUpperQ 1048575 ((3593211623:ℚ)-(101/20)*1048575) 209) / _ = _
  rw [sc_b1a_5_src.1, show ((3593211623:ℚ)-(101/20)*1048575)=(((14351665277:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 14351665277 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 14351665277 4=81174371341018143812363 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_5_qR : B6402ProfileSecant.vquotLbQ 3593211623 1 1200 210 (81/16) = (9793760523890747072797/6485177278660608000000) := by
  change ((varsKerDExact 1048575 3593211623 210:ℚ)-varsKerDUpperQ 1048575 ((3593211623:ℚ)-(81/16)*1048575) 209) / _ = _
  rw [sc_b1a_5_src.1, show ((3593211623:ℚ)-(81/16)*1048575)=(((57406451393:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 57406451393 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 57406451393 16=1298780158660014762764003 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_5 : Ticket := ⟨⟨3593211623,5308411,1200,210,0,0,1,2215746294,(101/20),(81/16)⟩,172,4487777393,4279,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_5_valid : soundScalarTicket 20972 sc_b1a_5=true := by decide +kernel
private theorem sc_b1a_5_slope : B6402EndpointBudget.slope sc_b1a_5.plan=(15549350746709/128849018880000) := by
  change (B6402ProfileSecant.vquotLbQ 3593211623 1 1200 210 (81/16)-B6402ProfileSecant.vquotLbQ 3593211623 1 1200 210 (101/20))/(_-_)=_
  rw [sc_b1a_5_qR,sc_b1a_5_qL]; decide +kernel
private def sc_b1a_5w : Weights := [(0,(1486293843451/250000)),(1,(1486293843451/500000)),(4,(4458881530353/1000000)),(5,(1486293843451/1000000)),(6,(4813563759328717/1440000)),(8,(34357646319427537058657/128849018880000))]
private def sc_b1a_5r : Row := ⟨[(0,(923161427895661/288000)),(1,(2404641616529789/720000)),(2,(4813563759328717/1440000)),(3,(1157162165958023/360000)),(22,(-6890679995971533229741/25769803776000))],(646080784472613511670430704987/324258863933030400000)⟩
private theorem sc_b1a_5c0 : weightedCost sc_b1a_5.plan sc_b1a_5.d 0 2215745244 5=4615807139478305 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215745244+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_5_l0.1,sc_b1a_5_l1.1,sc_b1a_5_l0.2,sc_b1a_5_l1.2]; decide +kernel
private theorem sc_b1a_5c1 : weightedCost sc_b1a_5.plan sc_b1a_5.d 1 2215745244 5=4809283233059578 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215745244+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_5_l2.1,sc_b1a_5_l3.1,sc_b1a_5_l2.2,sc_b1a_5_l3.2]; decide +kernel
private theorem sc_b1a_5c2 : weightedCost sc_b1a_5.plan sc_b1a_5.d 2 2215745244 5=4813563759328717 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215745244+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_5_l4.1,sc_b1a_5_l5.1,sc_b1a_5_l4.2,sc_b1a_5_l5.2]; decide +kernel
private theorem sc_b1a_5c3 : weightedCost sc_b1a_5.plan sc_b1a_5.d 3 2215745244 5=4628648663832092 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215745244+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_5_l6.1,sc_b1a_5_l7.1,sc_b1a_5_l6.2,sc_b1a_5_l7.2]; decide +kernel
private theorem sc_b1a_5T : (sc_b1a_5.plan.cap:ℚ)-sc_b1a_5.plan.s*5=2215745244 := by decide +kernel
private theorem sc_b1a_5bound : B6402EndpointBudget.rhs sc_b1a_5.plan 5=(646080784472613511670430704987/324258863933030400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_5T]
  change (B6402ProfileSecant.vquotLbQ 3593211623 1 1200 210 (101/20)-B6402EndpointBudget.slope sc_b1a_5.plan*(101/20))*(2215745244+1)+
    (5*(varsKerDExact 1048575 3587903212 209:ℚ)-1*((gMoment 1048575 3593211623 210:ℚ)-gMoment 1048575 3587903212 209))/_=_
  rw [sc_b1a_5_qL,sc_b1a_5_slope,sc_b1a_5_cof.1,sc_b1a_5_src.2,sc_b1a_5_cof.2]; decide +kernel
private theorem sc_b1a_5_val : target sc_b1a_5.plan sc_b1a_5.d 5=sc_b1a_5r := by
  unfold target; dsimp only
  rw [sc_b1a_5T,sc_b1a_5bound,sc_b1a_5_slope,sc_b1a_5c0,sc_b1a_5c1,sc_b1a_5c2,sc_b1a_5c3]; decide +kernel
private theorem sc_b1a_5_prf : certifies 23 (slab (101/20) (81/16)) sc_b1a_5w sc_b1a_5r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_5 : Covers1a (101/20) (81/16) := leaf1a sc_b1a_5 sc_b1a_5_valid sc_b1a_5w (BinaryRowFive.checked_as _ _ sc_b1a_5_val sc_b1a_5_prf)
private theorem sc_b1a_6_src : varsKerDExact 1048575 3590957047 210=608564643439772 ∧ gMoment 1048575 3590957047 210=736091236636888344 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_cof : varsKerDExact 1048575 3585635528 209=604004315920625 ∧ gMoment 1048575 3585635528 209=729359430319833670 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_6_qL : B6402ProfileSecant.vquotLbQ 3590957047 1 1200 210 (81/16) = (177880225401686103371/117912314157465600000) := by
  change ((varsKerDExact 1048575 3590957047 210:ℚ)-varsKerDUpperQ 1048575 ((3590957047:ℚ)-(81/16)*1048575) 209) / _ = _
  rw [sc_b1a_6_src.1, show ((3590957047:ℚ)-(81/16)*1048575)=(((57370378177:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 57370378177 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 57370378177 16=1297097961800378342509795 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_6_qR : B6402ProfileSecant.vquotLbQ 3590957047 1 1200 210 (203/40) = (44514494622561495227/29478078539366400000) := by
  change ((varsKerDExact 1048575 3590957047 210:ℚ)-varsKerDUpperQ 1048575 ((3590957047:ℚ)-(203/40)*1048575) 209) / _ = _
  rw [sc_b1a_6_src.1, show ((3590957047:ℚ)-(203/40)*1048575)=(((28685084231:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 28685084231 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 28685084231 8=324272046345126887311315 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_6 : Ticket := ⟨⟨3590957047,5321519,1200,210,0,0,1,2215746239,(81/16),(203/40)⟩,172,4488275497,4280,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_6_valid : soundScalarTicket 20972 sc_b1a_6=true := by decide +kernel
private theorem sc_b1a_6_slope : B6402EndpointBudget.slope sc_b1a_6.plan=(46617647143949/386547056640000) := by
  change (B6402ProfileSecant.vquotLbQ 3590957047 1 1200 210 (203/40)-B6402ProfileSecant.vquotLbQ 3590957047 1 1200 210 (81/16))/(_-_)=_
  rw [sc_b1a_6_qR,sc_b1a_6_qL]; decide +kernel
private def sc_b1a_6w : Weights := [(0,(5945175226221/1000000)),(1,(2972587613111/1000000)),(2,(1/1000000)),(4,(2229440709833/500000)),(5,(297258761311/200000)),(6,(13371010110679829/4000000)),(8,(1144506293935142893171/4294967296000))]
private def sc_b1a_6r : Row := ⟨[(0,(461580702490313/144000)),(1,(801547185613643/240000)),(2,(534840404427193/160000)),(3,(4628648548938137/1440000)),(22,(-1147698082536913715059/4294967296000))],(3910426845903721303886805791/1965205235957760000)⟩
private theorem sc_b1a_6c0 : weightedCost sc_b1a_6.plan sc_b1a_6.d 0 2215745189 5=4615807024903130 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215745189+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_6_l0.1,sc_b1a_6_l1.1,sc_b1a_6_l0.2,sc_b1a_6_l1.2]; decide +kernel
private theorem sc_b1a_6c1 : weightedCost sc_b1a_6.plan sc_b1a_6.d 1 2215745189 5=4809283113681858 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215745189+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_6_l2.1,sc_b1a_6_l3.1,sc_b1a_6_l2.2,sc_b1a_6_l3.2]; decide +kernel
private theorem sc_b1a_6c2 : weightedCost sc_b1a_6.plan sc_b1a_6.d 2 2215745189 5=4813563639844737 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215745189+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_6_l4.1,sc_b1a_6_l5.1,sc_b1a_6_l4.2,sc_b1a_6_l5.2]; decide +kernel
private theorem sc_b1a_6c3 : weightedCost sc_b1a_6.plan sc_b1a_6.d 3 2215745189 5=4628648548938137 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215745189+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_6_l6.1,sc_b1a_6_l7.1,sc_b1a_6_l6.2,sc_b1a_6_l7.2]; decide +kernel
private theorem sc_b1a_6T : (sc_b1a_6.plan.cap:ℚ)-sc_b1a_6.plan.s*5=2215745189 := by decide +kernel
private theorem sc_b1a_6bound : B6402EndpointBudget.rhs sc_b1a_6.plan 5=(3910426845903721303886805791/1965205235957760000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_6T]
  change (B6402ProfileSecant.vquotLbQ 3590957047 1 1200 210 (81/16)-B6402EndpointBudget.slope sc_b1a_6.plan*(81/16))*(2215745189+1)+
    (5*(varsKerDExact 1048575 3585635528 209:ℚ)-1*((gMoment 1048575 3590957047 210:ℚ)-gMoment 1048575 3585635528 209))/_=_
  rw [sc_b1a_6_qL,sc_b1a_6_slope,sc_b1a_6_cof.1,sc_b1a_6_src.2,sc_b1a_6_cof.2]; decide +kernel
private theorem sc_b1a_6_val : target sc_b1a_6.plan sc_b1a_6.d 5=sc_b1a_6r := by
  unfold target; dsimp only
  rw [sc_b1a_6T,sc_b1a_6bound,sc_b1a_6_slope,sc_b1a_6c0,sc_b1a_6c1,sc_b1a_6c2,sc_b1a_6c3]; decide +kernel
private theorem sc_b1a_6_prf : certifies 23 (slab (81/16) (203/40)) sc_b1a_6w sc_b1a_6r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_6 : Covers1a (81/16) (203/40) := leaf1a sc_b1a_6 sc_b1a_6_valid sc_b1a_6w (BinaryRowFive.checked_as _ _ sc_b1a_6_val sc_b1a_6_prf)
private theorem sc_b1a_7_src : varsKerDExact 1048575 5981413375 350=2810833554440364 ∧ gMoment 1048575 5981413375 350=5664225883776907278 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_cof : varsKerDExact 1048575 5976078749 349=2798162019685075 ∧ gMoment 1048575 5976078749 349=5633046634565830550 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l0 : rankKerD 2576 350=2175657351 ∧ localMoment 2576 350=3995020992025 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l1 : rankKerD 2576 349=2169859524 ∧ localMoment 2576 349=3983617168125 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l2 : rankKerD 2288 350=1702255191 ∧ localMoment 2288 350=2799516308953 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l3 : rankKerD 2287 349=1696219447 ∧ localMoment 2287 349=2787865702778 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l4 : rankKerD 2000 350=1286996775 ∧ localMoment 2000 350=1870077398425 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l5 : rankKerD 1998 349=1280960549 ∧ localMoment 1998 349=1859149750177 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l6 : rankKerD 1712 350=929882103 ∧ localMoment 1712 350=1173213463897 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_l7 : rankKerD 1709 349=924082830 ∧ localMoment 1709 349=1163724988860 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_7_qL : B6402ProfileSecant.vquotLbQ 5981413375 1 2000 350 (203/40) = (2265386993838688937671/1501198444134400000000) := by
  change ((varsKerDExact 1048575 5981413375 350:ℚ)-varsKerDUpperQ 1048575 ((5981413375:ℚ)-(203/40)*1048575) 349) / _ = _
  rw [sc_b1a_7_src.1, show ((5981413375:ℚ)-(203/40)*1048575)=(((47808734855:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 47808734855 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 47808734855 8=1502257173724303930012587 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_7_qR : B6402ProfileSecant.vquotLbQ 5981413375 1 2000 350 (407/80) = (9070607514077644843199/6004793776537600000000) := by
  change ((varsKerDExact 1048575 5981413375 350:ℚ)-varsKerDUpperQ 1048575 ((5981413375:ℚ)-(407/80)*1048575) 349) / _ = _
  rw [sc_b1a_7_src.1, show ((5981413375:ℚ)-(407/80)*1048575)=(((95617259995:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 95617259995 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 95617259995 16=6009001516281047052772803 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_7 : Ticket := ⟨⟨5981413375,5334626,2000,350,0,0,1,1728076763,(203/40),(407/80)⟩,288,7481531575,7134,9449650,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_7_valid : soundScalarTicket 20972 sc_b1a_7=true := by decide +kernel
private theorem sc_b1a_7_slope : B6402EndpointBudget.slope sc_b1a_7.plan=(129597864571763/1073741824000000) := by
  change (B6402ProfileSecant.vquotLbQ 5981413375 1 2000 350 (407/80)-B6402ProfileSecant.vquotLbQ 5981413375 1 2000 350 (203/40))/(_-_)=_
  rw [sc_b1a_7_qR,sc_b1a_7_qL]; decide +kernel
private def sc_b1a_7w : Weights := [(0,(415789410093/1000000)),(1,(207894705047/1000000)),(2,(1/1000000)),(4,(31184205757/100000)),(5,(103947352523/1000000)),(6,(2086209361322333/800000)),(8,(111949512688745743105241/536870912000000))]
private def sc_b1a_7r : Row := ⟨[(0,(5009539709834149/2000000)),(1,(2607553806947869/1000000)),(2,(10431046806611661/4000000)),(3,(2004314780520787/800000)),(22,(-111977415817109725114841/536870912000000))],(2325715990808053471948759000679/1501198444134400000000)⟩
private theorem sc_b1a_7c0 : weightedCost sc_b1a_7.plan sc_b1a_7.d 0 1728075013 5=10019079419668298 := by
  change ((rankKerD 2576 350:ℚ)-rankKerD 2576 349)*(1728075013+1)+5*(rankKerD 2576 349:ℚ)-1*((localMoment 2576 350:ℚ)-localMoment 2576 349)=_
  rw [sc_b1a_7_l0.1,sc_b1a_7_l1.1,sc_b1a_7_l0.2,sc_b1a_7_l1.2]; decide +kernel
private theorem sc_b1a_7c1 : weightedCost sc_b1a_7.plan sc_b1a_7.d 1 1728075013 5=10430215227791476 := by
  change ((rankKerD 2288 350:ℚ)-rankKerD 2287 349)*(1728075013+1)+5*(rankKerD 2287 349:ℚ)-1*((localMoment 2288 350:ℚ)-localMoment 2287 349)=_
  rw [sc_b1a_7_l2.1,sc_b1a_7_l3.1,sc_b1a_7_l2.2,sc_b1a_7_l3.2]; decide +kernel
private theorem sc_b1a_7c2 : weightedCost sc_b1a_7.plan sc_b1a_7.d 2 1728075013 5=10431046806611661 := by
  change ((rankKerD 2000 350:ℚ)-rankKerD 1998 349)*(1728075013+1)+5*(rankKerD 1998 349:ℚ)-1*((localMoment 2000 350:ℚ)-localMoment 1998 349)=_
  rw [sc_b1a_7_l4.1,sc_b1a_7_l5.1,sc_b1a_7_l4.2,sc_b1a_7_l5.2]; decide +kernel
private theorem sc_b1a_7c3 : weightedCost sc_b1a_7.plan sc_b1a_7.d 3 1728075013 5=10021573902603935 := by
  change ((rankKerD 1712 350:ℚ)-rankKerD 1709 349)*(1728075013+1)+5*(rankKerD 1709 349:ℚ)-1*((localMoment 1712 350:ℚ)-localMoment 1709 349)=_
  rw [sc_b1a_7_l6.1,sc_b1a_7_l7.1,sc_b1a_7_l6.2,sc_b1a_7_l7.2]; decide +kernel
private theorem sc_b1a_7T : (sc_b1a_7.plan.cap:ℚ)-sc_b1a_7.plan.s*5=1728075013 := by decide +kernel
private theorem sc_b1a_7bound : B6402EndpointBudget.rhs sc_b1a_7.plan 5=(2325715990808053471948759000679/1501198444134400000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_7T]
  change (B6402ProfileSecant.vquotLbQ 5981413375 1 2000 350 (203/40)-B6402EndpointBudget.slope sc_b1a_7.plan*(203/40))*(1728075013+1)+
    (5*(varsKerDExact 1048575 5976078749 349:ℚ)-1*((gMoment 1048575 5981413375 350:ℚ)-gMoment 1048575 5976078749 349))/_=_
  rw [sc_b1a_7_qL,sc_b1a_7_slope,sc_b1a_7_cof.1,sc_b1a_7_src.2,sc_b1a_7_cof.2]; decide +kernel
private theorem sc_b1a_7_val : target sc_b1a_7.plan sc_b1a_7.d 5=sc_b1a_7r := by
  unfold target; dsimp only
  rw [sc_b1a_7T,sc_b1a_7bound,sc_b1a_7_slope,sc_b1a_7c0,sc_b1a_7c1,sc_b1a_7c2,sc_b1a_7c3]; decide +kernel
private theorem sc_b1a_7_prf : certifies 23 (slab (203/40) (407/80)) sc_b1a_7w sc_b1a_7r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_7 : Covers1a (203/40) (407/80) := leaf1a sc_b1a_7 sc_b1a_7_valid sc_b1a_7w (BinaryRowFive.checked_as _ _ sc_b1a_7_val sc_b1a_7_prf)
private theorem sc_b1a_8_src : varsKerDExact 1048575 1793787763 105=76137878922544 ∧ gMoment 1048575 1793787763 105=45986104430227276 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_cof : varsKerDExact 1048575 1788446584 104=74998766441651 ∧ gMoment 1048575 1788446584 104=45146659121750814 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_8_qL : B6402ProfileSecant.vquotLbQ 1793787763 1 600 105 (407/80) = (2444991161563253650807/1621294319665152000000) := by
  change ((varsKerDExact 1048575 1793787763 105:ℚ)-varsKerDUpperQ 1048575 ((1793787763:ℚ)-(407/80)*1048575) 104) / _ = _
  rw [sc_b1a_8_src.1, show ((1793787763:ℚ)-(407/80)*1048575)=(((28615250203:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28615250203 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28615250203 16=161059702887627811539593 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_8_qR : B6402ProfileSecant.vquotLbQ 1793787763 1 600 105 (163/32) = (9784830769031763980263/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1793787763 105:ℚ)-varsKerDUpperQ 1048575 ((1793787763:ℚ)-(163/32)*1048575) 104) / _ = _
  rw [sc_b1a_8_src.1, show ((1793787763:ℚ)-(163/32)*1048575)=(((57230290691:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57230290691 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57230290691 32=644233945427732496781337 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_8 : Ticket := ⟨⟨1793787763,5341179,600,105,0,0,1,4382430595,(407/80),(163/32)⟩,86,2244511288,2140,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_8_valid : soundScalarTicket 20972 sc_b1a_8=true := by decide +kernel
private theorem sc_b1a_8_slope : B6402EndpointBudget.slope sc_b1a_8.plan=(23203503701449/193273528320000) := by
  change (B6402ProfileSecant.vquotLbQ 1793787763 1 600 105 (163/32)-B6402ProfileSecant.vquotLbQ 1793787763 1 600 105 (407/80))/(_-_)=_
  rw [sc_b1a_8_qR,sc_b1a_8_qL]; decide +kernel
private def sc_b1a_8w : Weights := [(0,(2556214556927/1000000)),(1,(1278107278463/1000000)),(4,(383432183539/200000)),(5,(9985213113/15625)),(6,(594620133099137/90000)),(8,(4065039054274601390279/7730941132800))]
private def sc_b1a_8r : Row := ⟨[(0,(1141964855373841/180000)),(1,(264224490419589/40000)),(2,(594620133099137/90000)),(3,(761770019923267/120000)),(22,(-101687732373789903872879/193273528320000))],(12750548367254920254056631921799/3242588639330304000000)⟩
private theorem sc_b1a_8c0 : weightedCost sc_b1a_8.plan sc_b1a_8.d 0 4382430070 5=2283929710747682 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430070+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_8_l0.1,sc_b1a_8_l1.1,sc_b1a_8_l0.2,sc_b1a_8_l1.2]; decide +kernel
private theorem sc_b1a_8c1 : weightedCost sc_b1a_8.plan sc_b1a_8.d 1 4382430070 5=2378020413776301 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430070+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_8_l2.1,sc_b1a_8_l3.1,sc_b1a_8_l2.2,sc_b1a_8_l3.2]; decide +kernel
private theorem sc_b1a_8c2 : weightedCost sc_b1a_8.plan sc_b1a_8.d 2 4382430070 5=2378480532396548 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430070+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_8_l4.1,sc_b1a_8_l5.1,sc_b1a_8_l4.2,sc_b1a_8_l5.2]; decide +kernel
private theorem sc_b1a_8c3 : weightedCost sc_b1a_8.plan sc_b1a_8.d 3 4382430070 5=2285310059769801 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430070+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_8_l6.1,sc_b1a_8_l7.1,sc_b1a_8_l6.2,sc_b1a_8_l7.2]; decide +kernel
private theorem sc_b1a_8T : (sc_b1a_8.plan.cap:ℚ)-sc_b1a_8.plan.s*5=4382430070 := by decide +kernel
private theorem sc_b1a_8bound : B6402EndpointBudget.rhs sc_b1a_8.plan 5=(12750548367254920254056631921799/3242588639330304000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_8T]
  change (B6402ProfileSecant.vquotLbQ 1793787763 1 600 105 (407/80)-B6402EndpointBudget.slope sc_b1a_8.plan*(407/80))*(4382430070+1)+
    (5*(varsKerDExact 1048575 1788446584 104:ℚ)-1*((gMoment 1048575 1793787763 105:ℚ)-gMoment 1048575 1788446584 104))/_=_
  rw [sc_b1a_8_qL,sc_b1a_8_slope,sc_b1a_8_cof.1,sc_b1a_8_src.2,sc_b1a_8_cof.2]; decide +kernel
private theorem sc_b1a_8_val : target sc_b1a_8.plan sc_b1a_8.d 5=sc_b1a_8r := by
  unfold target; dsimp only
  rw [sc_b1a_8T,sc_b1a_8bound,sc_b1a_8_slope,sc_b1a_8c0,sc_b1a_8c1,sc_b1a_8c2,sc_b1a_8c3]; decide +kernel
private theorem sc_b1a_8_prf : certifies 23 (slab (407/80) (163/32)) sc_b1a_8w sc_b1a_8r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_8 : Covers1a (407/80) (163/32) := leaf1a sc_b1a_8 sc_b1a_8_valid sc_b1a_8w (BinaryRowFive.checked_as _ _ sc_b1a_8_val sc_b1a_8_prf)
private theorem sc_b1a_9_src : varsKerDExact 1048575 1793224119 105=76088560636188 ∧ gMoment 1048575 1793224119 105=45942662728342984 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_cof : varsKerDExact 1048575 1787876386 104=74949481662620 ∧ gMoment 1048575 1787876386 104=45103382245350774 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_9_qL : B6402ProfileSecant.vquotLbQ 1793224119 1 600 105 (163/32) = (9779634037278127418599/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1793224119 105:ℚ)-varsKerDUpperQ 1048575 ((1793224119:ℚ)-(163/32)*1048575) 104) / _ = _
  rw [sc_b1a_9_src.1, show ((1793224119:ℚ)-(163/32)*1048575)=(((57212254083:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57212254083 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57212254083 32=643815501709513969144601 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_9_qR : B6402ProfileSecant.vquotLbQ 1793224119 1 600 105 (51/10) = (38220697502220032479/25332723744768000000) := by
  change ((varsKerDExact 1048575 1793224119 105:ℚ)-varsKerDUpperQ 1048575 ((1793224119:ℚ)-(51/10)*1048575) 104) / _ = _
  rw [sc_b1a_9_src.1, show ((1793224119:ℚ)-(51/10)*1048575)=(((3575752773:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 3575752773 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 3575752773 2=2514885301508686594721 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_9 : Ticket := ⟨⟨1793224119,5347733,600,105,0,0,1,4382430595,(163/32),(51/10)⟩,86,2244635814,2140,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_9_valid : soundScalarTicket 20972 sc_b1a_9=true := by decide +kernel
private theorem sc_b1a_9_slope : B6402EndpointBudget.slope sc_b1a_9.plan=(4639175347687/38654705664000) := by
  change (B6402ProfileSecant.vquotLbQ 1793224119 1 600 105 (51/10)-B6402ProfileSecant.vquotLbQ 1793224119 1 600 105 (163/32))/(_-_)=_
  rw [sc_b1a_9_qR,sc_b1a_9_qL]; decide +kernel
private def sc_b1a_9w : Weights := [(0,(2556214556927/1000000)),(1,(1278107278463/1000000)),(4,(383432183539/200000)),(5,(9985213113/15625)),(6,(594620133099137/90000)),(8,(101592551724802076362981/193273528320000))]
private def sc_b1a_9r : Row := ⟨[(0,(1141964855373841/180000)),(1,(264224490419589/40000)),(2,(594620133099137/90000)),(3,(761770019923267/120000)),(22,(-20330861548345389095777/38654705664000))],(1592752205148251352383080315619/405323579916288000000)⟩
private theorem sc_b1a_9c0 : weightedCost sc_b1a_9.plan sc_b1a_9.d 0 4382430070 5=2283929710747682 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430070+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_9_l0.1,sc_b1a_9_l1.1,sc_b1a_9_l0.2,sc_b1a_9_l1.2]; decide +kernel
private theorem sc_b1a_9c1 : weightedCost sc_b1a_9.plan sc_b1a_9.d 1 4382430070 5=2378020413776301 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430070+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_9_l2.1,sc_b1a_9_l3.1,sc_b1a_9_l2.2,sc_b1a_9_l3.2]; decide +kernel
private theorem sc_b1a_9c2 : weightedCost sc_b1a_9.plan sc_b1a_9.d 2 4382430070 5=2378480532396548 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430070+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_9_l4.1,sc_b1a_9_l5.1,sc_b1a_9_l4.2,sc_b1a_9_l5.2]; decide +kernel
private theorem sc_b1a_9c3 : weightedCost sc_b1a_9.plan sc_b1a_9.d 3 4382430070 5=2285310059769801 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430070+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_9_l6.1,sc_b1a_9_l7.1,sc_b1a_9_l6.2,sc_b1a_9_l7.2]; decide +kernel
private theorem sc_b1a_9T : (sc_b1a_9.plan.cap:ℚ)-sc_b1a_9.plan.s*5=4382430070 := by decide +kernel
private theorem sc_b1a_9bound : B6402EndpointBudget.rhs sc_b1a_9.plan 5=(1592752205148251352383080315619/405323579916288000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_9T]
  change (B6402ProfileSecant.vquotLbQ 1793224119 1 600 105 (163/32)-B6402EndpointBudget.slope sc_b1a_9.plan*(163/32))*(4382430070+1)+
    (5*(varsKerDExact 1048575 1787876386 104:ℚ)-1*((gMoment 1048575 1793224119 105:ℚ)-gMoment 1048575 1787876386 104))/_=_
  rw [sc_b1a_9_qL,sc_b1a_9_slope,sc_b1a_9_cof.1,sc_b1a_9_src.2,sc_b1a_9_cof.2]; decide +kernel
private theorem sc_b1a_9_val : target sc_b1a_9.plan sc_b1a_9.d 5=sc_b1a_9r := by
  unfold target; dsimp only
  rw [sc_b1a_9T,sc_b1a_9bound,sc_b1a_9_slope,sc_b1a_9c0,sc_b1a_9c1,sc_b1a_9c2,sc_b1a_9c3]; decide +kernel
private theorem sc_b1a_9_prf : certifies 23 (slab (163/32) (51/10)) sc_b1a_9w sc_b1a_9r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_9 : Covers1a (163/32) (51/10) := leaf1a sc_b1a_9 sc_b1a_9_valid sc_b1a_9w (BinaryRowFive.checked_as _ _ sc_b1a_9_val sc_b1a_9_prf)
private theorem sc_b1a_10_src : varsKerDExact 1048575 1792660475 105=76039263492711 ∧ gMoment 1048575 1792660475 105=45899257180781782 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_cof : varsKerDExact 1048575 1787306188 104=74900223618557 ∧ gMoment 1048575 1787306188 104=45060150952071174 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_10_qL : B6402ProfileSecant.vquotLbQ 1792660475 1 600 105 (51/10) = (12733523281311291461/8444241248256000000) := by
  change ((varsKerDExact 1048575 1792660475 105:ℚ)-varsKerDUpperQ 1048575 ((1792660475:ℚ)-(51/10)*1048575) 104) / _ = _
  rw [sc_b1a_10_src.1, show ((1792660475:ℚ)-(51/10)*1048575)=(((3574625485:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 3574625485 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 3574625485 2=2513251293095888104017 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_10_qR : B6402ProfileSecant.vquotLbQ 1792660475 1 600 105 (817/160) = (3261402934616241419021/2161725759553536000000) := by
  change ((varsKerDExact 1048575 1792660475 105:ℚ)-varsKerDUpperQ 1048575 ((1792660475:ℚ)-(817/160)*1048575) 104) / _ = _
  rw [sc_b1a_10_src.1, show ((1792660475:ℚ)-(817/160)*1048575)=(((57193798045:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57193798045 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57193798045 32=643387468108745702213337 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_10 : Ticket := ⟨⟨1792660475,5354287,600,105,0,0,1,4382430569,(51/10),(817/160)⟩,86,2244760340,2140,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_10_valid : soundScalarTicket 20972 sc_b1a_10=true := by decide +kernel
private theorem sc_b1a_10_slope : B6402EndpointBudget.slope sc_b1a_10.plan=(2576472197269/21474836480000) := by
  change (B6402ProfileSecant.vquotLbQ 1792660475 1 600 105 (817/160)-B6402ProfileSecant.vquotLbQ 1792660475 1 600 105 (51/10))/(_-_)=_
  rw [sc_b1a_10_qR,sc_b1a_10_qL]; decide +kernel
private def sc_b1a_10w : Weights := [(0,(7988170443/3125)),(1,(7988170443/6250)),(4,(23964511329/12500)),(5,(7988170443/12500)),(6,(132137806571419/20000)),(8,(2256869477560246001517/4294967296000))]
private def sc_b1a_10r : Row := ⟨[(0,(1141964848598813/180000)),(1,(95120815986721/14400)),(2,(132137806571419/20000)),(3,(457062009242311/72000)),(22,(-2258241833483766509421/4294967296000))],(35371074639329586652407956603/9007190664806400000)⟩
private theorem sc_b1a_10c0 : weightedCost sc_b1a_10.plan sc_b1a_10.d 0 4382430044 5=2283929697197626 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430044+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_10_l0.1,sc_b1a_10_l1.1,sc_b1a_10_l0.2,sc_b1a_10_l1.2]; decide +kernel
private theorem sc_b1a_10c1 : weightedCost sc_b1a_10.plan sc_b1a_10.d 1 4382430044 5=2378020399668025 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430044+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_10_l2.1,sc_b1a_10_l3.1,sc_b1a_10_l2.2,sc_b1a_10_l3.2]; decide +kernel
private theorem sc_b1a_10c2 : weightedCost sc_b1a_10.plan sc_b1a_10.d 2 4382430044 5=2378480518285542 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430044+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_10_l4.1,sc_b1a_10_l5.1,sc_b1a_10_l4.2,sc_b1a_10_l5.2]; decide +kernel
private theorem sc_b1a_10c3 : weightedCost sc_b1a_10.plan sc_b1a_10.d 3 4382430044 5=2285310046211555 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430044+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_10_l6.1,sc_b1a_10_l7.1,sc_b1a_10_l6.2,sc_b1a_10_l7.2]; decide +kernel
private theorem sc_b1a_10T : (sc_b1a_10.plan.cap:ℚ)-sc_b1a_10.plan.s*5=4382430044 := by decide +kernel
private theorem sc_b1a_10bound : B6402EndpointBudget.rhs sc_b1a_10.plan 5=(35371074639329586652407956603/9007190664806400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_10T]
  change (B6402ProfileSecant.vquotLbQ 1792660475 1 600 105 (51/10)-B6402EndpointBudget.slope sc_b1a_10.plan*(51/10))*(4382430044+1)+
    (5*(varsKerDExact 1048575 1787306188 104:ℚ)-1*((gMoment 1048575 1792660475 105:ℚ)-gMoment 1048575 1787306188 104))/_=_
  rw [sc_b1a_10_qL,sc_b1a_10_slope,sc_b1a_10_cof.1,sc_b1a_10_src.2,sc_b1a_10_cof.2]; decide +kernel
private theorem sc_b1a_10_val : target sc_b1a_10.plan sc_b1a_10.d 5=sc_b1a_10r := by
  unfold target; dsimp only
  rw [sc_b1a_10T,sc_b1a_10bound,sc_b1a_10_slope,sc_b1a_10c0,sc_b1a_10c1,sc_b1a_10c2,sc_b1a_10c3]; decide +kernel
private theorem sc_b1a_10_prf : certifies 23 (slab (51/10) (817/160)) sc_b1a_10w sc_b1a_10r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_10 : Covers1a (51/10) (817/160) := leaf1a sc_b1a_10 sc_b1a_10_valid sc_b1a_10w (BinaryRowFive.checked_as _ _ sc_b1a_10_val sc_b1a_10_prf)
private theorem sc_b1a_11_src : varsKerDExact 1048575 1792096917 105=75989982318064 ∧ gMoment 1048575 1792096917 105=45855872700590038 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_cof : varsKerDExact 1048575 1786736077 104=74850977877322 ∧ gMoment 1048575 1786736077 104=45016934415467172 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_11_qL : B6402ProfileSecant.vquotLbQ 1792096917 1 600 105 (817/160) = (1955798387332712783291/1297035455732121600000) := by
  change ((varsKerDExact 1048575 1792096917 105:ℚ)-varsKerDUpperQ 1048575 ((1792096917:ℚ)-(817/160)*1048575) 104) / _ = _
  rw [sc_b1a_11_src.1, show ((1792096917:ℚ)-(817/160)*1048575)=(((57175764189:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57175764189 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57175764189 32=642969363312807586573145 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_11_qR : B6402ProfileSecant.vquotLbQ 1792096917 1 600 105 (409/80) = (97838532612179105647/64851772786606080000) := by
  change ((varsKerDExact 1048575 1792096917 105:ℚ)-varsKerDUpperQ 1048575 ((1792096917:ℚ)-(409/80)*1048575) 104) / _ = _
  rw [sc_b1a_11_src.1, show ((1792096917:ℚ)-(409/80)*1048575)=(((28587777237:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28587777237 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28587777237 16=160741125497063309981225 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_11 : Ticket := ⟨⟨1792096917,5360840,600,105,0,0,1,4382430569,(817/160),(409/80)⟩,86,2244884847,2140,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_11_valid : soundScalarTicket 20972 sc_b1a_11=true := by decide +kernel
private theorem sc_b1a_11_slope : B6402EndpointBudget.slope sc_b1a_11.plan=(23180623962743/193273528320000) := by
  change (B6402ProfileSecant.vquotLbQ 1792096917 1 600 105 (409/80)-B6402ProfileSecant.vquotLbQ 1792096917 1 600 105 (817/160))/(_-_)=_
  rw [sc_b1a_11_qR,sc_b1a_11_qL]; decide +kernel
private def sc_b1a_11w : Weights := [(0,(7988170443/3125)),(1,(7988170443/6250)),(4,(23964511329/12500)),(5,(7988170443/12500)),(6,(132137806571419/20000)),(8,(6768380459974230730517/12884901888000))]
private def sc_b1a_11r : Row := ⟨[(0,(1141964848598813/180000)),(1,(95120815986721/14400)),(2,(132137806571419/20000)),(3,(457062009242311/72000)),(22,(-6772497527744792254229/12884901888000))],(169666914678173845494352711031/43234515191070720000)⟩
private theorem sc_b1a_11c0 : weightedCost sc_b1a_11.plan sc_b1a_11.d 0 4382430044 5=2283929697197626 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382430044+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_11_l0.1,sc_b1a_11_l1.1,sc_b1a_11_l0.2,sc_b1a_11_l1.2]; decide +kernel
private theorem sc_b1a_11c1 : weightedCost sc_b1a_11.plan sc_b1a_11.d 1 4382430044 5=2378020399668025 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382430044+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_11_l2.1,sc_b1a_11_l3.1,sc_b1a_11_l2.2,sc_b1a_11_l3.2]; decide +kernel
private theorem sc_b1a_11c2 : weightedCost sc_b1a_11.plan sc_b1a_11.d 2 4382430044 5=2378480518285542 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382430044+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_11_l4.1,sc_b1a_11_l5.1,sc_b1a_11_l4.2,sc_b1a_11_l5.2]; decide +kernel
private theorem sc_b1a_11c3 : weightedCost sc_b1a_11.plan sc_b1a_11.d 3 4382430044 5=2285310046211555 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382430044+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_11_l6.1,sc_b1a_11_l7.1,sc_b1a_11_l6.2,sc_b1a_11_l7.2]; decide +kernel
private theorem sc_b1a_11T : (sc_b1a_11.plan.cap:ℚ)-sc_b1a_11.plan.s*5=4382430044 := by decide +kernel
private theorem sc_b1a_11bound : B6402EndpointBudget.rhs sc_b1a_11.plan 5=(169666914678173845494352711031/43234515191070720000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_11T]
  change (B6402ProfileSecant.vquotLbQ 1792096917 1 600 105 (817/160)-B6402EndpointBudget.slope sc_b1a_11.plan*(817/160))*(4382430044+1)+
    (5*(varsKerDExact 1048575 1786736077 104:ℚ)-1*((gMoment 1048575 1792096917 105:ℚ)-gMoment 1048575 1786736077 104))/_=_
  rw [sc_b1a_11_qL,sc_b1a_11_slope,sc_b1a_11_cof.1,sc_b1a_11_src.2,sc_b1a_11_cof.2]; decide +kernel
private theorem sc_b1a_11_val : target sc_b1a_11.plan sc_b1a_11.d 5=sc_b1a_11r := by
  unfold target; dsimp only
  rw [sc_b1a_11T,sc_b1a_11bound,sc_b1a_11_slope,sc_b1a_11c0,sc_b1a_11c1,sc_b1a_11c2,sc_b1a_11c3]; decide +kernel
private theorem sc_b1a_11_prf : certifies 23 (slab (817/160) (409/80)) sc_b1a_11w sc_b1a_11r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_11 : Covers1a (817/160) (409/80) := leaf1a sc_b1a_11 sc_b1a_11_valid sc_b1a_11w (BinaryRowFive.checked_as _ _ sc_b1a_11_val sc_b1a_11_prf)
private theorem sc_b1a_12_src : varsKerDExact 1048575 1791533273 105=75940719134462 ∧ gMoment 1048575 1791533273 105=45812525198903642 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_cof : varsKerDExact 1048575 1786165879 104=74801752683982 ∧ gMoment 1048575 1786165879 104=44973759102734892 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_12_qL : B6402ProfileSecant.vquotLbQ 1791533273 1 600 105 (409/80) = (271631032921871909983/180143813296128000000) := by
  change ((varsKerDExact 1048575 1791533273 105:ℚ)-varsKerDUpperQ 1048575 ((1791533273:ℚ)-(409/80)*1048575) 104) / _ = _
  rw [sc_b1a_12_src.1, show ((1791533273:ℚ)-(409/80)*1048575)=(((28578758933:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28578758933 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28578758933 16=160636617735728223709353 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_12_qR : B6402ProfileSecant.vquotLbQ 1791533273 1 600 105 (819/160) = (362354700379747663949/240191751061504000000) := by
  change ((varsKerDExact 1048575 1791533273 105:ℚ)-varsKerDUpperQ 1048575 ((1791533273:ℚ)-(819/160)*1048575) 104) / _ = _
  rw [sc_b1a_12_src.1, show ((1791533273:ℚ)-(819/160)*1048575)=(((57157308151:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57157308151 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57157308151 32=642541611217847096670177 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_12 : Ticket := ⟨⟨1791533273,5367394,600,105,0,0,1,4382430497,(409/80),(819/160)⟩,86,2245009373,2141,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_12_valid : soundScalarTicket 20972 sc_b1a_12=true := by decide +kernel
private theorem sc_b1a_12_slope : B6402EndpointBudget.slope sc_b1a_12.plan=(7724332333243/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1791533273 1 600 105 (819/160)-B6402ProfileSecant.vquotLbQ 1791533273 1 600 105 (409/80))/(_-_)=_
  rw [sc_b1a_12_qR,sc_b1a_12_qL]; decide +kernel
private def sc_b1a_12w : Weights := [(0,(31952681247/12500)),(1,(31952681247/25000)),(4,(95858043741/50000)),(5,(31952681247/50000)),(6,(26427560880099/4000)),(8,(11276920066700856075293/21474836480000))]
private def sc_b1a_12r : Row := ⟨[(0,(1141964829837197/180000)),(1,(2378020360598953/360000)),(2,(26427560880099/4000)),(3,(2285310008665643/360000)),(22,(-11283781846205715830813/21474836480000))],(470986336672396566776503585421/120095875530752000000)⟩
private theorem sc_b1a_12c0 : weightedCost sc_b1a_12.plan sc_b1a_12.d 0 4382429972 5=2283929659674394 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429972+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_12_l0.1,sc_b1a_12_l1.1,sc_b1a_12_l0.2,sc_b1a_12_l1.2]; decide +kernel
private theorem sc_b1a_12c1 : weightedCost sc_b1a_12.plan sc_b1a_12.d 1 4382429972 5=2378020360598953 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429972+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_12_l2.1,sc_b1a_12_l3.1,sc_b1a_12_l2.2,sc_b1a_12_l3.2]; decide +kernel
private theorem sc_b1a_12c2 : weightedCost sc_b1a_12.plan sc_b1a_12.d 2 4382429972 5=2378480479208910 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429972+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_12_l4.1,sc_b1a_12_l5.1,sc_b1a_12_l4.2,sc_b1a_12_l5.2]; decide +kernel
private theorem sc_b1a_12c3 : weightedCost sc_b1a_12.plan sc_b1a_12.d 3 4382429972 5=2285310008665643 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429972+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_12_l6.1,sc_b1a_12_l7.1,sc_b1a_12_l6.2,sc_b1a_12_l7.2]; decide +kernel
private theorem sc_b1a_12T : (sc_b1a_12.plan.cap:ℚ)-sc_b1a_12.plan.s*5=4382429972 := by decide +kernel
private theorem sc_b1a_12bound : B6402EndpointBudget.rhs sc_b1a_12.plan 5=(470986336672396566776503585421/120095875530752000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_12T]
  change (B6402ProfileSecant.vquotLbQ 1791533273 1 600 105 (409/80)-B6402EndpointBudget.slope sc_b1a_12.plan*(409/80))*(4382429972+1)+
    (5*(varsKerDExact 1048575 1786165879 104:ℚ)-1*((gMoment 1048575 1791533273 105:ℚ)-gMoment 1048575 1786165879 104))/_=_
  rw [sc_b1a_12_qL,sc_b1a_12_slope,sc_b1a_12_cof.1,sc_b1a_12_src.2,sc_b1a_12_cof.2]; decide +kernel
private theorem sc_b1a_12_val : target sc_b1a_12.plan sc_b1a_12.d 5=sc_b1a_12r := by
  unfold target; dsimp only
  rw [sc_b1a_12T,sc_b1a_12bound,sc_b1a_12_slope,sc_b1a_12c0,sc_b1a_12c1,sc_b1a_12c2,sc_b1a_12c3]; decide +kernel
private theorem sc_b1a_12_prf : certifies 23 (slab (409/80) (819/160)) sc_b1a_12w sc_b1a_12r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_12 : Covers1a (409/80) (819/160) := leaf1a sc_b1a_12 sc_b1a_12_valid sc_b1a_12w (BinaryRowFive.checked_as _ _ sc_b1a_12_val sc_b1a_12_prf)
private theorem sc_b1a_13_src : varsKerDExact 1048575 1790969715 105=75891467828389 ∧ gMoment 1048575 1790969715 105=45769191764104864 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_cof : varsKerDExact 1048575 1785595768 104=74752541626786 ∧ gMoment 1048575 1785595768 104=44930601660381582 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_13_qL : B6402ProfileSecant.vquotLbQ 1790969715 1 600 105 (819/160) = (9778341545559929711263/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1790969715 105:ℚ)-varsKerDUpperQ 1048575 ((1790969715:ℚ)-(819/160)*1048575) 104) / _ = _
  rw [sc_b1a_13_src.1, show ((1790969715:ℚ)-(819/160)*1048575)=(((57139274295:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57139274295 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57139274295 32=642123781488269410858337 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_13_qR : B6402ProfileSecant.vquotLbQ 1790969715 1 600 105 (41/8) = (611449979461151381983/405323579916288000000) := by
  change ((varsKerDExact 1048575 1790969715 105:ℚ)-varsKerDUpperQ 1048575 ((1790969715:ℚ)-(41/8)*1048575) 104) / _ = _
  rw [sc_b1a_13_src.1, show ((1790969715:ℚ)-(41/8)*1048575)=(((14284766145:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 14284766145 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 14284766145 8=40132432710153182403617 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_13 : Ticket := ⟨⟨1790969715,5373947,600,105,0,0,1,4382430497,(819/160),(41/8)⟩,86,2245133880,2141,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_13_valid : soundScalarTicket 20972 sc_b1a_13=true := by decide +kernel
private theorem sc_b1a_13_slope : B6402EndpointBudget.slope sc_b1a_13.plan=(23165371187051/193273528320000) := by
  change (B6402ProfileSecant.vquotLbQ 1790969715 1 600 105 (41/8)-B6402ProfileSecant.vquotLbQ 1790969715 1 600 105 (819/160))/(_-_)=_
  rw [sc_b1a_13_qR,sc_b1a_13_qL]; decide +kernel
private def sc_b1a_13w : Weights := [(0,(31952681247/12500)),(1,(31952681247/25000)),(4,(95858043741/50000)),(5,(31952681247/50000)),(6,(26427560880099/4000)),(8,(33819620336753051359981/64424509440000))]
private def sc_b1a_13r : Row := ⟨[(0,(1141964829837197/180000)),(1,(2378020360598953/360000)),(2,(26427560880099/4000)),(3,(2285310008665643/360000)),(22,(-33840205675267630626541/64424509440000))],(2118004882934591885485468802137/540431439888384000000)⟩
private theorem sc_b1a_13c0 : weightedCost sc_b1a_13.plan sc_b1a_13.d 0 4382429972 5=2283929659674394 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429972+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_13_l0.1,sc_b1a_13_l1.1,sc_b1a_13_l0.2,sc_b1a_13_l1.2]; decide +kernel
private theorem sc_b1a_13c1 : weightedCost sc_b1a_13.plan sc_b1a_13.d 1 4382429972 5=2378020360598953 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429972+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_13_l2.1,sc_b1a_13_l3.1,sc_b1a_13_l2.2,sc_b1a_13_l3.2]; decide +kernel
private theorem sc_b1a_13c2 : weightedCost sc_b1a_13.plan sc_b1a_13.d 2 4382429972 5=2378480479208910 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429972+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_13_l4.1,sc_b1a_13_l5.1,sc_b1a_13_l4.2,sc_b1a_13_l5.2]; decide +kernel
private theorem sc_b1a_13c3 : weightedCost sc_b1a_13.plan sc_b1a_13.d 3 4382429972 5=2285310008665643 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429972+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_13_l6.1,sc_b1a_13_l7.1,sc_b1a_13_l6.2,sc_b1a_13_l7.2]; decide +kernel
private theorem sc_b1a_13T : (sc_b1a_13.plan.cap:ℚ)-sc_b1a_13.plan.s*5=4382429972 := by decide +kernel
private theorem sc_b1a_13bound : B6402EndpointBudget.rhs sc_b1a_13.plan 5=(2118004882934591885485468802137/540431439888384000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_13T]
  change (B6402ProfileSecant.vquotLbQ 1790969715 1 600 105 (819/160)-B6402EndpointBudget.slope sc_b1a_13.plan*(819/160))*(4382429972+1)+
    (5*(varsKerDExact 1048575 1785595768 104:ℚ)-1*((gMoment 1048575 1790969715 105:ℚ)-gMoment 1048575 1785595768 104))/_=_
  rw [sc_b1a_13_qL,sc_b1a_13_slope,sc_b1a_13_cof.1,sc_b1a_13_src.2,sc_b1a_13_cof.2]; decide +kernel
private theorem sc_b1a_13_val : target sc_b1a_13.plan sc_b1a_13.d 5=sc_b1a_13r := by
  unfold target; dsimp only
  rw [sc_b1a_13T,sc_b1a_13bound,sc_b1a_13_slope,sc_b1a_13c0,sc_b1a_13c1,sc_b1a_13c2,sc_b1a_13c3]; decide +kernel
private theorem sc_b1a_13_prf : certifies 23 (slab (819/160) (41/8)) sc_b1a_13w sc_b1a_13r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_13 : Covers1a (819/160) (41/8) := leaf1a sc_b1a_13 sc_b1a_13_valid sc_b1a_13w (BinaryRowFive.checked_as _ _ sc_b1a_13_val sc_b1a_13_prf)
private theorem sc_b1a_14_src : varsKerDExact 1048575 1790406071 105=75842238405189 ∧ gMoment 1048575 1790406071 105=45725901929546772 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_cof : varsKerDExact 1048575 1785025570 104=74703346083742 ∧ gMoment 1048575 1785025570 104=44887476842103390 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_14_qL : B6402ProfileSecant.vquotLbQ 1790406071 1 600 105 (41/8) = (40741993693251025777/27021571994419200000) := by
  change ((varsKerDExact 1048575 1790406071 105:ℚ)-varsKerDUpperQ 1048575 ((1790406071:ℚ)-(41/8)*1048575) 104) / _ = _
  rw [sc_b1a_14_src.1, show ((1790406071:ℚ)-(41/8)*1048575)=(((14280256993:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 14280256993 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 14280256993 8=40106322964090415118945 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_14_qR : B6402ProfileSecant.vquotLbQ 1790406071 1 600 105 (821/160) = (652195667514012673729/432345151910707200000) := by
  change ((varsKerDExact 1048575 1790406071 105:ℚ)-varsKerDUpperQ 1048575 ((1790406071:ℚ)-(821/160)*1048575) 104) / _ = _
  rw [sc_b1a_14_src.1, show ((1790406071:ℚ)-(821/160)*1048575)=(((57120818257:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57120818257 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57120818257 32=641696310899116697983665 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_14 : Ticket := ⟨⟨1790406071,5380501,600,105,0,0,1,4382430497,(41/8),(821/160)⟩,86,2245258406,2141,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_14_valid : soundScalarTicket 20972 sc_b1a_14=true := by decide +kernel
private theorem sc_b1a_14_slope : B6402EndpointBudget.slope sc_b1a_14.plan=(7719248074679/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1790406071 1 600 105 (821/160)-B6402ProfileSecant.vquotLbQ 1790406071 1 600 105 (41/8))/(_-_)=_
  rw [sc_b1a_14_qR,sc_b1a_14_qL]; decide +kernel
private def sc_b1a_14w : Weights := [(0,(31952681247/12500)),(1,(31952681247/25000)),(4,(95858043741/50000)),(5,(31952681247/50000)),(6,(26427560880099/4000)),(8,(11269492930993737562369/21474836480000))]
private def sc_b1a_14r : Row := ⟨[(0,(1141964829837197/180000)),(1,(2378020360598953/360000)),(2,(26427560880099/4000)),(3,(2285310008665643/360000)),(22,(-11276354710498597317889/21474836480000))],(423322721167709319206129649299/108086287977676800000)⟩
private theorem sc_b1a_14c0 : weightedCost sc_b1a_14.plan sc_b1a_14.d 0 4382429972 5=2283929659674394 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429972+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_14_l0.1,sc_b1a_14_l1.1,sc_b1a_14_l0.2,sc_b1a_14_l1.2]; decide +kernel
private theorem sc_b1a_14c1 : weightedCost sc_b1a_14.plan sc_b1a_14.d 1 4382429972 5=2378020360598953 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429972+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_14_l2.1,sc_b1a_14_l3.1,sc_b1a_14_l2.2,sc_b1a_14_l3.2]; decide +kernel
private theorem sc_b1a_14c2 : weightedCost sc_b1a_14.plan sc_b1a_14.d 2 4382429972 5=2378480479208910 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429972+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_14_l4.1,sc_b1a_14_l5.1,sc_b1a_14_l4.2,sc_b1a_14_l5.2]; decide +kernel
private theorem sc_b1a_14c3 : weightedCost sc_b1a_14.plan sc_b1a_14.d 3 4382429972 5=2285310008665643 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429972+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_14_l6.1,sc_b1a_14_l7.1,sc_b1a_14_l6.2,sc_b1a_14_l7.2]; decide +kernel
private theorem sc_b1a_14T : (sc_b1a_14.plan.cap:ℚ)-sc_b1a_14.plan.s*5=4382429972 := by decide +kernel
private theorem sc_b1a_14bound : B6402EndpointBudget.rhs sc_b1a_14.plan 5=(423322721167709319206129649299/108086287977676800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_14T]
  change (B6402ProfileSecant.vquotLbQ 1790406071 1 600 105 (41/8)-B6402EndpointBudget.slope sc_b1a_14.plan*(41/8))*(4382429972+1)+
    (5*(varsKerDExact 1048575 1785025570 104:ℚ)-1*((gMoment 1048575 1790406071 105:ℚ)-gMoment 1048575 1785025570 104))/_=_
  rw [sc_b1a_14_qL,sc_b1a_14_slope,sc_b1a_14_cof.1,sc_b1a_14_src.2,sc_b1a_14_cof.2]; decide +kernel
private theorem sc_b1a_14_val : target sc_b1a_14.plan sc_b1a_14.d 5=sc_b1a_14r := by
  unfold target; dsimp only
  rw [sc_b1a_14T,sc_b1a_14bound,sc_b1a_14_slope,sc_b1a_14c0,sc_b1a_14c1,sc_b1a_14c2,sc_b1a_14c3]; decide +kernel
private theorem sc_b1a_14_prf : certifies 23 (slab (41/8) (821/160)) sc_b1a_14w sc_b1a_14r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_14 : Covers1a (41/8) (821/160) := leaf1a sc_b1a_14 sc_b1a_14_valid sc_b1a_14w (BinaryRowFive.checked_as _ _ sc_b1a_14_val sc_b1a_14_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b1a_0

section Sec_sc_b1a_15
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers1a slab target
private theorem sc_b1a_15_src : varsKerDExact 1048575 1789842427 105=75793013151917 ∧ gMoment 1048575 1789842427 105=45682619213248372 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_cof : varsKerDExact 1048575 1784455372 104=74654162049984 ∧ gMoment 1048575 1784455372 104=44844371612629970 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_15_qL : B6402ProfileSecant.vquotLbQ 1789842427 1 600 105 (821/160) = (78221696660356107707/51881418229284864000) := by
  change ((varsKerDExact 1048575 1789842427 105:ℚ)-varsKerDUpperQ 1048575 ((1789842427:ℚ)-(821/160)*1048575) 104) / _ = _
  rw [sc_b1a_15_src.1, show ((1789842427:ℚ)-(821/160)*1048575)=(((57102781649:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57102781649 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57102781649 32=641278692526654535445425 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_15_qR : B6402ProfileSecant.vquotLbQ 1789842427 1 600 105 (411/80) = (489128350469295445091/324258863933030400000) := by
  change ((varsKerDExact 1048575 1789842427 105:ℚ)-varsKerDUpperQ 1048575 ((1789842427:ℚ)-(411/80)*1048575) 104) / _ = _
  rw [sc_b1a_15_src.1, show ((1789842427:ℚ)-(411/80)*1048575)=(((28551285967:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28551285967 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28551285967 16=160318459399953285001745 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_15 : Ticket := ⟨⟨1789842427,5387055,600,105,0,0,1,4382430471,(821/160),(411/80)⟩,86,2245382932,2141,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_15_valid : soundScalarTicket 20972 sc_b1a_15=true := by decide +kernel
private theorem sc_b1a_15_slope : B6402EndpointBudget.slope sc_b1a_15.plan=(23150117261023/193273528320000) := by
  change (B6402ProfileSecant.vquotLbQ 1789842427 1 600 105 (411/80)-B6402ProfileSecant.vquotLbQ 1789842427 1 600 105 (821/160))/(_-_)=_
  rw [sc_b1a_15_qR,sc_b1a_15_qL]; decide +kernel
private def sc_b1a_15w : Weights := [(0,(511242896919/200000)),(1,(1278107242297/1000000)),(4,(958580431723/500000)),(5,(639053621149/1000000)),(6,(148655029068619/22500)),(8,(101392011146091422879653/193273528320000))]
private def sc_b1a_15r : Row := ⟨[(0,(126884980340241/20000)),(1,(2378020346490677/360000)),(2,(148655029068619/22500)),(3,(2285309995107397/360000)),(22,(-101453767161268811055781/193273528320000))],(2538222891300527855757771267361/648517727866060800000)⟩
private theorem sc_b1a_15c0 : weightedCost sc_b1a_15.plan sc_b1a_15.d 0 4382429946 5=2283929646124338 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429946+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_15_l0.1,sc_b1a_15_l1.1,sc_b1a_15_l0.2,sc_b1a_15_l1.2]; decide +kernel
private theorem sc_b1a_15c1 : weightedCost sc_b1a_15.plan sc_b1a_15.d 1 4382429946 5=2378020346490677 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429946+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_15_l2.1,sc_b1a_15_l3.1,sc_b1a_15_l2.2,sc_b1a_15_l3.2]; decide +kernel
private theorem sc_b1a_15c2 : weightedCost sc_b1a_15.plan sc_b1a_15.d 2 4382429946 5=2378480465097904 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429946+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_15_l4.1,sc_b1a_15_l5.1,sc_b1a_15_l4.2,sc_b1a_15_l5.2]; decide +kernel
private theorem sc_b1a_15c3 : weightedCost sc_b1a_15.plan sc_b1a_15.d 3 4382429946 5=2285309995107397 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429946+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_15_l6.1,sc_b1a_15_l7.1,sc_b1a_15_l6.2,sc_b1a_15_l7.2]; decide +kernel
private theorem sc_b1a_15T : (sc_b1a_15.plan.cap:ℚ)-sc_b1a_15.plan.s*5=4382429946 := by decide +kernel
private theorem sc_b1a_15bound : B6402EndpointBudget.rhs sc_b1a_15.plan 5=(2538222891300527855757771267361/648517727866060800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_15T]
  change (B6402ProfileSecant.vquotLbQ 1789842427 1 600 105 (821/160)-B6402EndpointBudget.slope sc_b1a_15.plan*(821/160))*(4382429946+1)+
    (5*(varsKerDExact 1048575 1784455372 104:ℚ)-1*((gMoment 1048575 1789842427 105:ℚ)-gMoment 1048575 1784455372 104))/_=_
  rw [sc_b1a_15_qL,sc_b1a_15_slope,sc_b1a_15_cof.1,sc_b1a_15_src.2,sc_b1a_15_cof.2]; decide +kernel
private theorem sc_b1a_15_val : target sc_b1a_15.plan sc_b1a_15.d 5=sc_b1a_15r := by
  unfold target; dsimp only
  rw [sc_b1a_15T,sc_b1a_15bound,sc_b1a_15_slope,sc_b1a_15c0,sc_b1a_15c1,sc_b1a_15c2,sc_b1a_15c3]; decide +kernel
private theorem sc_b1a_15_prf : certifies 23 (slab (821/160) (411/80)) sc_b1a_15w sc_b1a_15r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_15 : Covers1a (821/160) (411/80) := leaf1a sc_b1a_15 sc_b1a_15_valid sc_b1a_15w (BinaryRowFive.checked_as _ _ sc_b1a_15_val sc_b1a_15_prf)
private theorem sc_b1a_16_src : varsKerDExact 1048575 1789278869 105=75743821301213 ∧ gMoment 1048575 1789278869 105=45639387298351272 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_cof : varsKerDExact 1048575 1783885261 104=74605003943528 ∧ gMoment 1048575 1783885261 104=44801304316181956 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_16_qL : B6402ProfileSecant.vquotLbQ 1789278869 1 600 105 (411/80) = (8230159723925340823/5458903433216000000) := by
  change ((varsKerDExact 1048575 1789278869 105:ℚ)-varsKerDUpperQ 1048575 ((1789278869:ℚ)-(411/80)*1048575) 104) / _ = _
  rw [sc_b1a_16_src.1, show ((1789278869:ℚ)-(411/80)*1048575)=(((28542269039:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28542269039 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28542269039 16=160214105120037148956369 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_16_qR : B6402ProfileSecant.vquotLbQ 1789278869 1 600 105 (823/160) = (32936980066051833567/21835613732864000000) := by
  change ((varsKerDExact 1048575 1789278869 105:ℚ)-varsKerDUpperQ 1048575 ((1789278869:ℚ)-(823/160)*1048575) 104) / _ = _
  rw [sc_b1a_16_src.1, show ((1789278869:ℚ)-(823/160)*1048575)=(((57084328363:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57084328363 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57084328363 32=640851567152554506153801 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_16 : Ticket := ⟨⟨1789278869,5393608,600,105,0,0,1,4382430471,(411/80),(823/160)⟩,86,2245507439,2141,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_16_valid : soundScalarTicket 20972 sc_b1a_16=true := by decide +kernel
private theorem sc_b1a_16_slope : B6402EndpointBudget.slope sc_b1a_16.plan=(514277587741/4294967296000) := by
  change (B6402ProfileSecant.vquotLbQ 1789278869 1 600 105 (823/160)-B6402ProfileSecant.vquotLbQ 1789278869 1 600 105 (411/80))/(_-_)=_
  rw [sc_b1a_16_qR,sc_b1a_16_qL]; decide +kernel
private def sc_b1a_16w : Weights := [(0,(511242896919/200000)),(1,(1278107242297/1000000)),(4,(958580431723/500000)),(5,(639053621149/1000000)),(6,(148655029068619/22500)),(8,(11262065728471238156843/21474836480000))]
private def sc_b1a_16r : Row := ⟨[(0,(126884980340241/20000)),(1,(2378020346490677/360000)),(2,(148655029068619/22500)),(3,(2285309995107397/360000)),(22,(-2253785501587078479727/4294967296000))],(384325398518020232250920057383/98260261797888000000)⟩
private theorem sc_b1a_16c0 : weightedCost sc_b1a_16.plan sc_b1a_16.d 0 4382429946 5=2283929646124338 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429946+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_16_l0.1,sc_b1a_16_l1.1,sc_b1a_16_l0.2,sc_b1a_16_l1.2]; decide +kernel
private theorem sc_b1a_16c1 : weightedCost sc_b1a_16.plan sc_b1a_16.d 1 4382429946 5=2378020346490677 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429946+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_16_l2.1,sc_b1a_16_l3.1,sc_b1a_16_l2.2,sc_b1a_16_l3.2]; decide +kernel
private theorem sc_b1a_16c2 : weightedCost sc_b1a_16.plan sc_b1a_16.d 2 4382429946 5=2378480465097904 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429946+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_16_l4.1,sc_b1a_16_l5.1,sc_b1a_16_l4.2,sc_b1a_16_l5.2]; decide +kernel
private theorem sc_b1a_16c3 : weightedCost sc_b1a_16.plan sc_b1a_16.d 3 4382429946 5=2285309995107397 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429946+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_16_l6.1,sc_b1a_16_l7.1,sc_b1a_16_l6.2,sc_b1a_16_l7.2]; decide +kernel
private theorem sc_b1a_16T : (sc_b1a_16.plan.cap:ℚ)-sc_b1a_16.plan.s*5=4382429946 := by decide +kernel
private theorem sc_b1a_16bound : B6402EndpointBudget.rhs sc_b1a_16.plan 5=(384325398518020232250920057383/98260261797888000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_16T]
  change (B6402ProfileSecant.vquotLbQ 1789278869 1 600 105 (411/80)-B6402EndpointBudget.slope sc_b1a_16.plan*(411/80))*(4382429946+1)+
    (5*(varsKerDExact 1048575 1783885261 104:ℚ)-1*((gMoment 1048575 1789278869 105:ℚ)-gMoment 1048575 1783885261 104))/_=_
  rw [sc_b1a_16_qL,sc_b1a_16_slope,sc_b1a_16_cof.1,sc_b1a_16_src.2,sc_b1a_16_cof.2]; decide +kernel
private theorem sc_b1a_16_val : target sc_b1a_16.plan sc_b1a_16.d 5=sc_b1a_16r := by
  unfold target; dsimp only
  rw [sc_b1a_16T,sc_b1a_16bound,sc_b1a_16_slope,sc_b1a_16c0,sc_b1a_16c1,sc_b1a_16c2,sc_b1a_16c3]; decide +kernel
private theorem sc_b1a_16_prf : certifies 23 (slab (411/80) (823/160)) sc_b1a_16w sc_b1a_16r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_16 : Covers1a (411/80) (823/160) := leaf1a sc_b1a_16 sc_b1a_16_valid sc_b1a_16w (BinaryRowFive.checked_as _ _ sc_b1a_16_val sc_b1a_16_prf)
private theorem sc_b1a_17_src : varsKerDExact 1048575 1788715225 105=75694630011495 ∧ gMoment 1048575 1788715225 105=45596162549771796 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_cof : varsKerDExact 1048575 1783315063 104=74555854505747 ∧ gMoment 1048575 1783315063 104=44758257952891522 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_17_qL : B6402ProfileSecant.vquotLbQ 1788715225 1 600 105 (823/160) = (9777076785544791819703/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1788715225 105:ℚ)-varsKerDUpperQ 1048575 ((1788715225:ℚ)-(823/160)*1048575) 104) / _ = _
  rw [sc_b1a_17_src.1, show ((1788715225:ℚ)-(823/160)*1048575)=(((57066291755:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 57066291755 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 57066291755 32=640434223888428412148297 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_17_qR : B6402ProfileSecant.vquotLbQ 1788715225 1 600 105 (103/20) = (152842633025786453287/101330894979072000000) := by
  change ((varsKerDExact 1048575 1788715225 105:ℚ)-varsKerDUpperQ 1048575 ((1788715225:ℚ)-(103/20)*1048575) 104) / _ = _
  rw [sc_b1a_17_src.1, show ((1788715225:ℚ)-(103/20)*1048575)=(((7133260255:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 7133260255 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 7133260255 4=10006708940005044858713 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_17 : Ticket := ⟨⟨1788715225,5400162,600,105,0,0,1,4382430445,(823/160),(103/20)⟩,86,2245631965,2141,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_17_valid : soundScalarTicket 20972 sc_b1a_17=true := by decide +kernel
private theorem sc_b1a_17_slope : B6402EndpointBudget.slope sc_b1a_17.plan=(23134864485331/193273528320000) := by
  change (B6402ProfileSecant.vquotLbQ 1788715225 1 600 105 (103/20)-B6402ProfileSecant.vquotLbQ 1788715225 1 600 105 (823/160))/(_-_)=_
  rw [sc_b1a_17_qR,sc_b1a_17_qL]; decide +kernel
private def sc_b1a_17w : Weights := [(0,(2556214469427/1000000)),(1,(1278107234713/1000000)),(4,(191716085207/100000)),(5,(639053617357/1000000)),(6,(1189240225493449/180000)),(8,(101325166323983898072947/193273528320000))]
private def sc_b1a_17r : Row := ⟨[(0,(1141964816287141/180000)),(1,(792673444127467/120000)),(2,(1189240225493449/180000)),(3,(253923331283239/40000)),(22,(-101386922338794839988851/193273528320000))],(3168553608906119603619399302521/810647159832576000000)⟩
private theorem sc_b1a_17c0 : weightedCost sc_b1a_17.plan sc_b1a_17.d 0 4382429920 5=2283929632574282 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429920+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_17_l0.1,sc_b1a_17_l1.1,sc_b1a_17_l0.2,sc_b1a_17_l1.2]; decide +kernel
private theorem sc_b1a_17c1 : weightedCost sc_b1a_17.plan sc_b1a_17.d 1 4382429920 5=2378020332382401 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429920+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_17_l2.1,sc_b1a_17_l3.1,sc_b1a_17_l2.2,sc_b1a_17_l3.2]; decide +kernel
private theorem sc_b1a_17c2 : weightedCost sc_b1a_17.plan sc_b1a_17.d 2 4382429920 5=2378480450986898 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429920+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_17_l4.1,sc_b1a_17_l5.1,sc_b1a_17_l4.2,sc_b1a_17_l5.2]; decide +kernel
private theorem sc_b1a_17c3 : weightedCost sc_b1a_17.plan sc_b1a_17.d 3 4382429920 5=2285309981549151 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429920+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_17_l6.1,sc_b1a_17_l7.1,sc_b1a_17_l6.2,sc_b1a_17_l7.2]; decide +kernel
private theorem sc_b1a_17T : (sc_b1a_17.plan.cap:ℚ)-sc_b1a_17.plan.s*5=4382429920 := by decide +kernel
private theorem sc_b1a_17bound : B6402EndpointBudget.rhs sc_b1a_17.plan 5=(3168553608906119603619399302521/810647159832576000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_17T]
  change (B6402ProfileSecant.vquotLbQ 1788715225 1 600 105 (823/160)-B6402EndpointBudget.slope sc_b1a_17.plan*(823/160))*(4382429920+1)+
    (5*(varsKerDExact 1048575 1783315063 104:ℚ)-1*((gMoment 1048575 1788715225 105:ℚ)-gMoment 1048575 1783315063 104))/_=_
  rw [sc_b1a_17_qL,sc_b1a_17_slope,sc_b1a_17_cof.1,sc_b1a_17_src.2,sc_b1a_17_cof.2]; decide +kernel
private theorem sc_b1a_17_val : target sc_b1a_17.plan sc_b1a_17.d 5=sc_b1a_17r := by
  unfold target; dsimp only
  rw [sc_b1a_17T,sc_b1a_17bound,sc_b1a_17_slope,sc_b1a_17c0,sc_b1a_17c1,sc_b1a_17c2,sc_b1a_17c3]; decide +kernel
private theorem sc_b1a_17_prf : certifies 23 (slab (823/160) (103/20)) sc_b1a_17w sc_b1a_17r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_17 : Covers1a (823/160) (103/20) := leaf1a sc_b1a_17 sc_b1a_17_valid sc_b1a_17w (BinaryRowFive.checked_as _ _ sc_b1a_17_val sc_b1a_17_prf)
private theorem sc_b1a_18_src : varsKerDExact 1048575 3576303335 210=603454421956163 ∧ gMoment 1048575 3576303335 210=727095305855470300 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_cof : varsKerDExact 1048575 3570896620 209=598895927984185 ∧ gMoment 1048575 3570896620 209=720381048031253765 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_18_qL : B6402ProfileSecant.vquotLbQ 3576303335 1 1200 210 (103/20) = (55593093167465587607/36847598174208000000) := by
  change ((varsKerDExact 1048575 3576303335 210:ℚ)-varsKerDUpperQ 1048575 ((3576303335:ℚ)-(103/20)*1048575) 209) / _ = _
  rw [sc_b1a_18_src.1, show ((3576303335:ℚ)-(103/20)*1048575)=(((14283612695:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 14283612695 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 14283612695 4=80382680199501381605123 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_18_qR : B6402ProfileSecant.vquotLbQ 3576303335 1 1200 210 (165/32) = (3559727956704688388063/2358246283149312000000) := by
  change ((varsKerDExact 1048575 3576303335 210:ℚ)-varsKerDUpperQ 1048575 ((3576303335:ℚ)-(165/32)*1048575) 209) / _ = _
  rw [sc_b1a_18_src.1, show ((3576303335:ℚ)-(165/32)*1048575)=(((114268691845:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 114268691845 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 114268691845 32=5144472062834232624134507 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_18 : Ticket := ⟨⟨3576303335,5406715,1200,210,0,0,1,2215746003,(103/20),(165/32)⟩,172,4491512945,4283,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_18_valid : soundScalarTicket 20972 sc_b1a_18=true := by decide +kernel
private theorem sc_b1a_18_slope : B6402EndpointBudget.slope sc_b1a_18.plan=(30946655947037/257698037760000) := by
  change (B6402ProfileSecant.vquotLbQ 3576303335 1 1200 210 (165/32)-B6402ProfileSecant.vquotLbQ 3576303335 1 1200 210 (103/20))/(_-_)=_
  rw [sc_b1a_18_qR,sc_b1a_18_qL]; decide +kernel
private def sc_b1a_18w : Weights := [(0,(1189034918591/200000)),(1,(2972587296477/1000000)),(4,(1114720236179/250000)),(5,(1486293648239/1000000)),(6,(4813563127149841/1440000)),(8,(34189194731056958253577/128849018880000))]
private def sc_b1a_18r : Row := ⟨[(0,(461580653327147/144000)),(1,(2404641300721457/720000)),(2,(4813563127149841/1440000)),(3,(4628648055938621/1440000)),(22,(-34284948378910662000649/128849018880000))],(290744735982498119578067522147/147390392696832000000)⟩
private theorem sc_b1a_18c0 : weightedCost sc_b1a_18.plan sc_b1a_18.d 0 2215744953 5=4615806533271470 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744953+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_18_l0.1,sc_b1a_18_l1.1,sc_b1a_18_l0.2,sc_b1a_18_l1.2]; decide +kernel
private theorem sc_b1a_18c1 : weightedCost sc_b1a_18.plan sc_b1a_18.d 1 2215744953 5=4809282601442914 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744953+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_18_l2.1,sc_b1a_18_l3.1,sc_b1a_18_l2.2,sc_b1a_18_l3.2]; decide +kernel
private theorem sc_b1a_18c2 : weightedCost sc_b1a_18.plan sc_b1a_18.d 2 2215744953 5=4813563127149841 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744953+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_18_l4.1,sc_b1a_18_l5.1,sc_b1a_18_l4.2,sc_b1a_18_l5.2]; decide +kernel
private theorem sc_b1a_18c3 : weightedCost sc_b1a_18.plan sc_b1a_18.d 3 2215744953 5=4628648055938621 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744953+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_18_l6.1,sc_b1a_18_l7.1,sc_b1a_18_l6.2,sc_b1a_18_l7.2]; decide +kernel
private theorem sc_b1a_18T : (sc_b1a_18.plan.cap:ℚ)-sc_b1a_18.plan.s*5=2215744953 := by decide +kernel
private theorem sc_b1a_18bound : B6402EndpointBudget.rhs sc_b1a_18.plan 5=(290744735982498119578067522147/147390392696832000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_18T]
  change (B6402ProfileSecant.vquotLbQ 3576303335 1 1200 210 (103/20)-B6402EndpointBudget.slope sc_b1a_18.plan*(103/20))*(2215744953+1)+
    (5*(varsKerDExact 1048575 3570896620 209:ℚ)-1*((gMoment 1048575 3576303335 210:ℚ)-gMoment 1048575 3570896620 209))/_=_
  rw [sc_b1a_18_qL,sc_b1a_18_slope,sc_b1a_18_cof.1,sc_b1a_18_src.2,sc_b1a_18_cof.2]; decide +kernel
private theorem sc_b1a_18_val : target sc_b1a_18.plan sc_b1a_18.d 5=sc_b1a_18r := by
  unfold target; dsimp only
  rw [sc_b1a_18T,sc_b1a_18bound,sc_b1a_18_slope,sc_b1a_18c0,sc_b1a_18c1,sc_b1a_18c2,sc_b1a_18c3]; decide +kernel
private theorem sc_b1a_18_prf : certifies 23 (slab (103/20) (165/32)) sc_b1a_18w sc_b1a_18r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_18 : Covers1a (103/20) (165/32) := leaf1a sc_b1a_18 sc_b1a_18_valid sc_b1a_18w (BinaryRowFive.checked_as _ _ sc_b1a_18_val sc_b1a_18_prf)
private theorem sc_b1a_19_src : varsKerDExact 1048575 3575176047 210=603062193910990 ∧ gMoment 1048575 3575176047 210=726406314022428050 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_cof : varsKerDExact 1048575 3569762778 209=598503845764883 ∧ gMoment 1048575 3569762778 209=719693417876825516 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_19_qL : B6402ProfileSecant.vquotLbQ 3575176047 1 1200 210 (165/32) = (7827257058452822580049/5188141822928486400000) := by
  change ((varsKerDExact 1048575 3575176047 210:ℚ)-varsKerDUpperQ 1048575 ((3575176047:ℚ)-(165/32)*1048575) 209) / _ = _
  rw [sc_b1a_19_src.1, show ((3575176047:ℚ)-(165/32)*1048575)=(((114232618629:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 114232618629 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 114232618629 32=5141123575025668138235755 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_19_qR : B6402ProfileSecant.vquotLbQ 3575176047 1 1200 210 (413/80) = (1957787442485758326217/1297035455732121600000) := by
  change ((varsKerDExact 1048575 3575176047 210:ℚ)-varsKerDUpperQ 1048575 ((3575176047:ℚ)-(413/80)*1048575) 209) / _ = _
  rw [sc_b1a_19_src.1, show ((3575176047:ℚ)-(413/80)*1048575)=(((57116204457:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 57116204457 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 57116204457 16=1285276027867054271152915 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_19 : Ticket := ⟨⟨3575176047,5413269,1200,210,0,0,1,2215745991,(165/32),(413/80)⟩,172,4491761997,4283,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_19_valid : soundScalarTicket 20972 sc_b1a_19=true := by decide +kernel
private theorem sc_b1a_19_slope : B6402EndpointBudget.slope sc_b1a_19.plan=(92809562744933/773094113280000) := by
  change (B6402ProfileSecant.vquotLbQ 3575176047 1 1200 210 (413/80)-B6402ProfileSecant.vquotLbQ 3575176047 1 1200 210 (165/32))/(_-_)=_
  rw [sc_b1a_19_qR,sc_b1a_19_qL]; decide +kernel
private def sc_b1a_19w : Weights := [(0,(5945174560753/1000000)),(1,(2972587280377/1000000)),(2,(1/1000000)),(4,(891776184113/200000)),(5,(371573410047/250000)),(6,(120339077527015261/36000000)),(8,(102533898668653397890771/386547056640000))]
private def sc_b1a_19r : Row := ⟨[(0,(18463226033093/5760)),(1,(2404641287698433/720000)),(2,(4813563101080609/1440000)),(3,(4628648030870849/1440000)),(22,(-102821159610658465439443/386547056640000))],(2556840703622652918623668371997/1297035455732121600000)⟩
private theorem sc_b1a_19c0 : weightedCost sc_b1a_19.plan sc_b1a_19.d 0 2215744941 5=4615806508273250 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744941+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_19_l0.1,sc_b1a_19_l1.1,sc_b1a_19_l0.2,sc_b1a_19_l1.2]; decide +kernel
private theorem sc_b1a_19c1 : weightedCost sc_b1a_19.plan sc_b1a_19.d 1 2215744941 5=4809282575396866 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744941+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_19_l2.1,sc_b1a_19_l3.1,sc_b1a_19_l2.2,sc_b1a_19_l3.2]; decide +kernel
private theorem sc_b1a_19c2 : weightedCost sc_b1a_19.plan sc_b1a_19.d 2 2215744941 5=4813563101080609 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744941+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_19_l4.1,sc_b1a_19_l5.1,sc_b1a_19_l4.2,sc_b1a_19_l5.2]; decide +kernel
private theorem sc_b1a_19c3 : weightedCost sc_b1a_19.plan sc_b1a_19.d 3 2215744941 5=4628648030870849 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744941+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_19_l6.1,sc_b1a_19_l7.1,sc_b1a_19_l6.2,sc_b1a_19_l7.2]; decide +kernel
private theorem sc_b1a_19T : (sc_b1a_19.plan.cap:ℚ)-sc_b1a_19.plan.s*5=2215744941 := by decide +kernel
private theorem sc_b1a_19bound : B6402EndpointBudget.rhs sc_b1a_19.plan 5=(2556840703622652918623668371997/1297035455732121600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_19T]
  change (B6402ProfileSecant.vquotLbQ 3575176047 1 1200 210 (165/32)-B6402EndpointBudget.slope sc_b1a_19.plan*(165/32))*(2215744941+1)+
    (5*(varsKerDExact 1048575 3569762778 209:ℚ)-1*((gMoment 1048575 3575176047 210:ℚ)-gMoment 1048575 3569762778 209))/_=_
  rw [sc_b1a_19_qL,sc_b1a_19_slope,sc_b1a_19_cof.1,sc_b1a_19_src.2,sc_b1a_19_cof.2]; decide +kernel
private theorem sc_b1a_19_val : target sc_b1a_19.plan sc_b1a_19.d 5=sc_b1a_19r := by
  unfold target; dsimp only
  rw [sc_b1a_19T,sc_b1a_19bound,sc_b1a_19_slope,sc_b1a_19c0,sc_b1a_19c1,sc_b1a_19c2,sc_b1a_19c3]; decide +kernel
private theorem sc_b1a_19_prf : certifies 23 (slab (165/32) (413/80)) sc_b1a_19w sc_b1a_19r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_19 : Covers1a (165/32) (413/80) := leaf1a sc_b1a_19 sc_b1a_19_valid sc_b1a_19w (BinaryRowFive.checked_as _ _ sc_b1a_19_val sc_b1a_19_prf)
private theorem sc_b1a_20_src : varsKerDExact 1048575 3574048759 210=602670092827320 ∧ gMoment 1048575 3574048759 210=725717755071063480 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_cof : varsKerDExact 1048575 3568628936 209=598111891191949 ∧ gMoment 1048575 3568628936 209=719006222283013294 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_20_qL : B6402ProfileSecant.vquotLbQ 3574048759 1 1200 210 (413/80) = (9783755099648045191661/6485177278660608000000) := by
  change ((varsKerDExact 1048575 3574048759 210:ℚ)-varsKerDUpperQ 1048575 ((3574048759:ℚ)-(413/80)*1048575) 209) / _ = _
  rw [sc_b1a_20_src.1, show ((3574048759:ℚ)-(413/80)*1048575)=(((57098167849:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 57098167849 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 57098167849 16=1284439180117313632120339 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_20_qR : B6402ProfileSecant.vquotLbQ 3574048759 1 1200 210 (827/160) = (39154477579638489421469/25940709114642432000000) := by
  change ((varsKerDExact 1048575 3574048759 210:ℚ)-varsKerDUpperQ 1048575 ((3574048759:ℚ)-(827/160)*1048575) 209) / _ = _
  rw [sc_b1a_20_src.1, show ((3574048759:ℚ)-(827/160)*1048575)=(((114196125983:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 114196125983 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 114196125983 32=5137737263288208219826531 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_20 : Ticket := ⟨⟨3574048759,5419823,1200,210,0,0,1,2215745980,(413/80),(827/160)⟩,172,4492011049,4283,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_20_valid : soundScalarTicket 20972 sc_b1a_20=true := by decide +kernel
private theorem sc_b1a_20_slope : B6402EndpointBudget.slope sc_b1a_20.plan=(18555831529751/154618822656000) := by
  change (B6402ProfileSecant.vquotLbQ 3574048759 1 1200 210 (827/160)-B6402ProfileSecant.vquotLbQ 3574048759 1 1200 210 (413/80))/(_-_)=_
  rw [sc_b1a_20_qR,sc_b1a_20_qL]; decide +kernel
private def sc_b1a_20w : Weights := [(0,(5945174531237/1000000)),(1,(2972587265619/1000000)),(2,(1/1000000)),(4,(1114720224607/250000)),(5,(1486293632809/1000000)),(6,(120339076929595361/36000000)),(8,(205000426381520962624313/773094113280000))]
private def sc_b1a_20r : Row := ⟨[(0,(923161297071643/288000)),(1,(2404641275760661/720000)),(2,(4813563077183813/1440000)),(3,(2314324003946029/720000)),(22,(-41114989652535753942181/154618822656000))],(25551277491400711432702433092607/12970354557321216000000)⟩
private theorem sc_b1a_20c0 : weightedCost sc_b1a_20.plan sc_b1a_20.d 0 2215744930 5=4615806485358215 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744930+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_20_l0.1,sc_b1a_20_l1.1,sc_b1a_20_l0.2,sc_b1a_20_l1.2]; decide +kernel
private theorem sc_b1a_20c1 : weightedCost sc_b1a_20.plan sc_b1a_20.d 1 2215744930 5=4809282551521322 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744930+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_20_l2.1,sc_b1a_20_l3.1,sc_b1a_20_l2.2,sc_b1a_20_l3.2]; decide +kernel
private theorem sc_b1a_20c2 : weightedCost sc_b1a_20.plan sc_b1a_20.d 2 2215744930 5=4813563077183813 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744930+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_20_l4.1,sc_b1a_20_l5.1,sc_b1a_20_l4.2,sc_b1a_20_l5.2]; decide +kernel
private theorem sc_b1a_20c3 : weightedCost sc_b1a_20.plan sc_b1a_20.d 3 2215744930 5=4628648007892058 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744930+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_20_l6.1,sc_b1a_20_l7.1,sc_b1a_20_l6.2,sc_b1a_20_l7.2]; decide +kernel
private theorem sc_b1a_20T : (sc_b1a_20.plan.cap:ℚ)-sc_b1a_20.plan.s*5=2215744930 := by decide +kernel
private theorem sc_b1a_20bound : B6402EndpointBudget.rhs sc_b1a_20.plan 5=(25551277491400711432702433092607/12970354557321216000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_20T]
  change (B6402ProfileSecant.vquotLbQ 3574048759 1 1200 210 (413/80)-B6402EndpointBudget.slope sc_b1a_20.plan*(413/80))*(2215744930+1)+
    (5*(varsKerDExact 1048575 3568628936 209:ℚ)-1*((gMoment 1048575 3574048759 210:ℚ)-gMoment 1048575 3568628936 209))/_=_
  rw [sc_b1a_20_qL,sc_b1a_20_slope,sc_b1a_20_cof.1,sc_b1a_20_src.2,sc_b1a_20_cof.2]; decide +kernel
private theorem sc_b1a_20_val : target sc_b1a_20.plan sc_b1a_20.d 5=sc_b1a_20r := by
  unfold target; dsimp only
  rw [sc_b1a_20T,sc_b1a_20bound,sc_b1a_20_slope,sc_b1a_20c0,sc_b1a_20c1,sc_b1a_20c2,sc_b1a_20c3]; decide +kernel
private theorem sc_b1a_20_prf : certifies 23 (slab (413/80) (827/160)) sc_b1a_20w sc_b1a_20r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_20 : Covers1a (413/80) (827/160) := leaf1a sc_b1a_20 sc_b1a_20_valid sc_b1a_20w (BinaryRowFive.checked_as _ _ sc_b1a_20_val sc_b1a_20_prf)
private theorem sc_b1a_21_src : varsKerDExact 1048575 5359382465 315=2030770627151324 ∧ gMoment 1048575 5359382465 315=3667514191391325014 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_cof : varsKerDExact 1048575 5353956089 314=2020512338311037 ∧ gMoment 1048575 5353956089 314=3644853411671324816 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_21_qL : B6402ProfileSecant.vquotLbQ 5359382465 1 1800 315 (827/160) = (88073811973742138380043/58366595507945472000000) := by
  change ((varsKerDExact 1048575 5359382465 315:ℚ)-varsKerDUpperQ 1048575 ((5359382465:ℚ)-(827/160)*1048575) 314) / _ = _
  rw [sc_b1a_21_src.1, show ((5359382465:ℚ)-(827/160)*1048575)=(((171326804575:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 171326804575 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 171326804575 32=17356096410537972684173557 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_21_qR : B6402ProfileSecant.vquotLbQ 5359382465 1 1800 315 (207/40) = (5507351778586311155363/3647912219246592000000) := by
  change ((varsKerDExact 1048575 5359382465 315:ℚ)-varsKerDUpperQ 1048575 ((5359382465:ℚ)-(207/40)*1048575) 314) / _ = _
  rw [sc_b1a_21_src.1, show ((5359382465:ℚ)-(207/40)*1048575)=(((42831648715:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 42831648715 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 42831648715 8=1084753287128395865254237 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_21 : Ticket := ⟨⟨5359382465,5426376,1800,315,0,0,1,1909891896,(827/160),(207/40)⟩,258,6738390095,6426,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_21_valid : soundScalarTicket 20972 sc_b1a_21=true := by decide +kernel
private theorem sc_b1a_21_slope : B6402EndpointBudget.slope sc_b1a_21.plan=(69644491554157/579820584960000) := by
  change (B6402ProfileSecant.vquotLbQ 5359382465 1 1800 315 (207/40)-B6402ProfileSecant.vquotLbQ 5359382465 1 1800 315 (827/160))/(_-_)=_
  rw [sc_b1a_21_qR,sc_b1a_21_qL]; decide +kernel
private def sc_b1a_21w : Weights := [(0,(1615590530163/250000)),(1,(1615590530163/500000)),(4,(4846771590489/1000000)),(5,(1615590530163/1000000)),(6,(233441800848214981/81000000)),(8,(66272482261723094677973/289910292480000))]
private def sc_b1a_21r : Row := ⟨[(0,(559369488317759/202500)),(1,(9327203007293143/3240000)),(2,(9337672033928599/3240000)),(3,(4490659354748537/1620000)),(22,(-66506670199947596584277/289910292480000))],(12375498061522064252471754258217/7295824438493184000000)⟩
private theorem sc_b1a_21c0 : weightedCost sc_b1a_21.plan sc_b1a_21.d 0 1909890321 5=8949911813084144 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909890321+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_21_l0.1,sc_b1a_21_l1.1,sc_b1a_21_l0.2,sc_b1a_21_l1.2]; decide +kernel
private theorem sc_b1a_21c1 : weightedCost sc_b1a_21.plan sc_b1a_21.d 1 1909890321 5=9327203007293143 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909890321+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_21_l2.1,sc_b1a_21_l3.1,sc_b1a_21_l2.2,sc_b1a_21_l3.2]; decide +kernel
private theorem sc_b1a_21c2 : weightedCost sc_b1a_21.plan sc_b1a_21.d 2 1909890321 5=9337672033928599 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909890321+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_21_l4.1,sc_b1a_21_l5.1,sc_b1a_21_l4.2,sc_b1a_21_l5.2]; decide +kernel
private theorem sc_b1a_21c3 : weightedCost sc_b1a_21.plan sc_b1a_21.d 3 1909890321 5=8981318709497074 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909890321+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_21_l6.1,sc_b1a_21_l7.1,sc_b1a_21_l6.2,sc_b1a_21_l7.2]; decide +kernel
private theorem sc_b1a_21T : (sc_b1a_21.plan.cap:ℚ)-sc_b1a_21.plan.s*5=1909890321 := by decide +kernel
private theorem sc_b1a_21bound : B6402EndpointBudget.rhs sc_b1a_21.plan 5=(12375498061522064252471754258217/7295824438493184000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_21T]
  change (B6402ProfileSecant.vquotLbQ 5359382465 1 1800 315 (827/160)-B6402EndpointBudget.slope sc_b1a_21.plan*(827/160))*(1909890321+1)+
    (5*(varsKerDExact 1048575 5353956089 314:ℚ)-1*((gMoment 1048575 5359382465 315:ℚ)-gMoment 1048575 5353956089 314))/_=_
  rw [sc_b1a_21_qL,sc_b1a_21_slope,sc_b1a_21_cof.1,sc_b1a_21_src.2,sc_b1a_21_cof.2]; decide +kernel
private theorem sc_b1a_21_val : target sc_b1a_21.plan sc_b1a_21.d 5=sc_b1a_21r := by
  unfold target; dsimp only
  rw [sc_b1a_21T,sc_b1a_21bound,sc_b1a_21_slope,sc_b1a_21c0,sc_b1a_21c1,sc_b1a_21c2,sc_b1a_21c3]; decide +kernel
private theorem sc_b1a_21_prf : certifies 23 (slab (827/160) (207/40)) sc_b1a_21w sc_b1a_21r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_21 : Covers1a (827/160) (207/40) := leaf1a sc_b1a_21 sc_b1a_21_valid sc_b1a_21w (BinaryRowFive.checked_as _ _ sc_b1a_21_val sc_b1a_21_prf)
private theorem sc_b1a_22_src : varsKerDExact 1048575 5953101823 350=2783462512520843 ∧ gMoment 1048575 5953101823 350=5583984515202683634 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_cof : varsKerDExact 1048575 5947668893 349=2770797304651961 ∧ gMoment 1048575 5947668893 349=5552900766575745996 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l0 : rankKerD 2576 350=2175657351 ∧ localMoment 2576 350=3995020992025 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l1 : rankKerD 2576 349=2169859524 ∧ localMoment 2576 349=3983617168125 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l2 : rankKerD 2288 350=1702255191 ∧ localMoment 2288 350=2799516308953 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l3 : rankKerD 2287 349=1696219447 ∧ localMoment 2287 349=2787865702778 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l4 : rankKerD 2000 350=1286996775 ∧ localMoment 2000 350=1870077398425 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l5 : rankKerD 1998 349=1280960549 ∧ localMoment 1998 349=1859149750177 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l6 : rankKerD 1712 350=929882103 ∧ localMoment 1712 350=1173213463897 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_l7 : rankKerD 1709 349=924082830 ∧ localMoment 1709 349=1163724988860 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_22_qL : B6402ProfileSecant.vquotLbQ 5953101823 1 2000 350 (207/40) = (2265391801087931975071/1501198444134400000000) := by
  change ((varsKerDExact 1048575 5953101823 350:ℚ)-varsKerDUpperQ 1048575 ((5953101823:ℚ)-(207/40)*1048575) 349) / _ = _
  rw [sc_b1a_22_src.1, show ((5953101823:ℚ)-(207/40)*1048575)=(((47581403579:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 47581403579 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 47581403579 8=1487562457078806193821987 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_22_qR : B6402ProfileSecant.vquotLbQ 5953101823 1 2000 350 (829/160) = (36264299039312908233831/24019175106150400000000) := by
  change ((varsKerDExact 1048575 5953101823 350:ℚ)-varsKerDUpperQ 1048575 ((5953101823:ℚ)-(829/160)*1048575) 349) / _ = _
  rw [sc_b1a_22_src.1, show ((5953101823:ℚ)-(829/160)*1048575)=(((190325404601:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 190325404601 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 190325404601 32=23800945222595181111253707 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_22 : Ticket := ⟨⟨5953101823,5432930,2000,350,0,0,1,1728076253,(207/40),(829/160)⟩,288,7487626423,7140,9449650,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_22_valid : soundScalarTicket 20972 sc_b1a_22=true := by decide +kernel
private theorem sc_b1a_22_slope : B6402EndpointBudget.slope sc_b1a_22.plan=(257924639238919/2147483648000000) := by
  change (B6402ProfileSecant.vquotLbQ 5953101823 1 2000 350 (829/160)-B6402ProfileSecant.vquotLbQ 5953101823 1 2000 350 (207/40))/(_-_)=_
  rw [sc_b1a_22_qR,sc_b1a_22_qL]; decide +kernel
private def sc_b1a_22w : Weights := [(0,(415789287181/1000000)),(1,(207894643591/1000000)),(2,(1/1000000)),(4,(155920982693/500000)),(5,(20789464359/200000)),(6,(2086208745627281/800000)),(8,(55700172567713983460647/268435456000000))]
private def sc_b1a_22r : Row := ⟨[(0,(626192278923533/250000)),(1,(2607553037390509/1000000)),(2,(10431043728136401/4000000)),(3,(2004314188994941/800000)),(22,(-55714124127771736052647/268435456000000))],(1151179324463362112163287310947/750599222067200000000)⟩
private theorem sc_b1a_22c0 : weightedCost sc_b1a_22.plan sc_b1a_22.d 0 1728074503 5=10019076462776528 := by
  change ((rankKerD 2576 350:ℚ)-rankKerD 2576 349)*(1728074503+1)+5*(rankKerD 2576 349:ℚ)-1*((localMoment 2576 350:ℚ)-localMoment 2576 349)=_
  rw [sc_b1a_22_l0.1,sc_b1a_22_l1.1,sc_b1a_22_l0.2,sc_b1a_22_l1.2]; decide +kernel
private theorem sc_b1a_22c1 : weightedCost sc_b1a_22.plan sc_b1a_22.d 1 1728074503 5=10430212149562036 := by
  change ((rankKerD 2288 350:ℚ)-rankKerD 2287 349)*(1728074503+1)+5*(rankKerD 2287 349:ℚ)-1*((localMoment 2288 350:ℚ)-localMoment 2287 349)=_
  rw [sc_b1a_22_l2.1,sc_b1a_22_l3.1,sc_b1a_22_l2.2,sc_b1a_22_l3.2]; decide +kernel
private theorem sc_b1a_22c2 : weightedCost sc_b1a_22.plan sc_b1a_22.d 2 1728074503 5=10431043728136401 := by
  change ((rankKerD 2000 350:ℚ)-rankKerD 1998 349)*(1728074503+1)+5*(rankKerD 1998 349:ℚ)-1*((localMoment 2000 350:ℚ)-localMoment 1998 349)=_
  rw [sc_b1a_22_l4.1,sc_b1a_22_l5.1,sc_b1a_22_l4.2,sc_b1a_22_l5.2]; decide +kernel
private theorem sc_b1a_22c3 : weightedCost sc_b1a_22.plan sc_b1a_22.d 3 1728074503 5=10021570944974705 := by
  change ((rankKerD 1712 350:ℚ)-rankKerD 1709 349)*(1728074503+1)+5*(rankKerD 1709 349:ℚ)-1*((localMoment 1712 350:ℚ)-localMoment 1709 349)=_
  rw [sc_b1a_22_l6.1,sc_b1a_22_l7.1,sc_b1a_22_l6.2,sc_b1a_22_l7.2]; decide +kernel
private theorem sc_b1a_22T : (sc_b1a_22.plan.cap:ℚ)-sc_b1a_22.plan.s*5=1728074503 := by decide +kernel
private theorem sc_b1a_22bound : B6402EndpointBudget.rhs sc_b1a_22.plan 5=(1151179324463362112163287310947/750599222067200000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_22T]
  change (B6402ProfileSecant.vquotLbQ 5953101823 1 2000 350 (207/40)-B6402EndpointBudget.slope sc_b1a_22.plan*(207/40))*(1728074503+1)+
    (5*(varsKerDExact 1048575 5947668893 349:ℚ)-1*((gMoment 1048575 5953101823 350:ℚ)-gMoment 1048575 5947668893 349))/_=_
  rw [sc_b1a_22_qL,sc_b1a_22_slope,sc_b1a_22_cof.1,sc_b1a_22_src.2,sc_b1a_22_cof.2]; decide +kernel
private theorem sc_b1a_22_val : target sc_b1a_22.plan sc_b1a_22.d 5=sc_b1a_22r := by
  unfold target; dsimp only
  rw [sc_b1a_22T,sc_b1a_22bound,sc_b1a_22_slope,sc_b1a_22c0,sc_b1a_22c1,sc_b1a_22c2,sc_b1a_22c3]; decide +kernel
private theorem sc_b1a_22_prf : certifies 23 (slab (207/40) (829/160)) sc_b1a_22w sc_b1a_22r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_22 : Covers1a (207/40) (829/160) := leaf1a sc_b1a_22 sc_b1a_22_valid sc_b1a_22w (BinaryRowFive.checked_as _ _ sc_b1a_22_val sc_b1a_22_prf)
private theorem sc_b1a_23_src : varsKerDExact 1048575 1785615355 105=75424394590110 ∧ gMoment 1048575 1785615355 105=45358954001147796 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_cof : varsKerDExact 1048575 1780179148 104=74285833641535 ∧ gMoment 1048575 1780179148 104=44522002339647702 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_23_qL : B6402ProfileSecant.vquotLbQ 1785615355 1 600 105 (829/160) = (9777662466927776677183/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1785615355 105:ℚ)-varsKerDUpperQ 1048575 ((1785615355:ℚ)-(829/160)*1048575) 104) / _ = _
  rw [sc_b1a_23_src.1, show ((1785615355:ℚ)-(829/160)*1048575)=(((56965837625:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 56965837625 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 56965837625 32=638112335826675291226817 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_23_qR : B6402ProfileSecant.vquotLbQ 1785615355 1 600 105 (1659/320) = (39120335721321226979887/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1785615355 105:ℚ)-varsKerDUpperQ 1048575 ((1785615355:ℚ)-(1659/320)*1048575) 104) / _ = _
  rw [sc_b1a_23_src.1, show ((1785615355:ℚ)-(1659/320)*1048575)=(((113931465535:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 113931465535 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 113931465535 64=2552439657453091044636113 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_23 : Ticket := ⟨⟨1785615355,5436207,600,105,0,0,1,4382430321,(829/160),(1659/320)⟩,86,2246316820,2142,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_23_valid : soundScalarTicket 20972 sc_b1a_23=true := by decide +kernel
private theorem sc_b1a_23_slope : B6402EndpointBudget.slope sc_b1a_23.plan=(46185793148417/386547056640000) := by
  change (B6402ProfileSecant.vquotLbQ 1785615355 1 600 105 (1659/320)-B6402ProfileSecant.vquotLbQ 1785615355 1 600 105 (829/160))/(_-_)=_
  rw [sc_b1a_23_qR,sc_b1a_23_qL]; decide +kernel
private def sc_b1a_23w : Weights := [(0,(511242879419/200000)),(1,(1278107198547/1000000)),(4,(1917160797821/1000000)),(5,(319526799637/500000)),(6,(1189240191844127/180000)),(8,(202282484065574182229093/386547056640000))]
private def sc_b1a_23r : Row := ⟨[(0,(380654927991823/60000)),(1,(2378020265096777/360000)),(2,(1189240191844127/180000)),(3,(2285309916886747/360000)),(22,(-202405996091701104181349/386547056640000))],(50510792275600081795799441531987/12970354557321216000000)⟩
private theorem sc_b1a_23c0 : weightedCost sc_b1a_23.plan sc_b1a_23.d 0 4382429796 5=2283929567950938 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429796+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_23_l0.1,sc_b1a_23_l1.1,sc_b1a_23_l0.2,sc_b1a_23_l1.2]; decide +kernel
private theorem sc_b1a_23c1 : weightedCost sc_b1a_23.plan sc_b1a_23.d 1 4382429796 5=2378020265096777 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429796+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_23_l2.1,sc_b1a_23_l3.1,sc_b1a_23_l2.2,sc_b1a_23_l3.2]; decide +kernel
private theorem sc_b1a_23c2 : weightedCost sc_b1a_23.plan sc_b1a_23.d 2 4382429796 5=2378480383688254 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429796+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_23_l4.1,sc_b1a_23_l5.1,sc_b1a_23_l4.2,sc_b1a_23_l5.2]; decide +kernel
private theorem sc_b1a_23c3 : weightedCost sc_b1a_23.plan sc_b1a_23.d 3 4382429796 5=2285309916886747 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429796+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_23_l6.1,sc_b1a_23_l7.1,sc_b1a_23_l6.2,sc_b1a_23_l7.2]; decide +kernel
private theorem sc_b1a_23T : (sc_b1a_23.plan.cap:ℚ)-sc_b1a_23.plan.s*5=4382429796 := by decide +kernel
private theorem sc_b1a_23bound : B6402EndpointBudget.rhs sc_b1a_23.plan 5=(50510792275600081795799441531987/12970354557321216000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_23T]
  change (B6402ProfileSecant.vquotLbQ 1785615355 1 600 105 (829/160)-B6402EndpointBudget.slope sc_b1a_23.plan*(829/160))*(4382429796+1)+
    (5*(varsKerDExact 1048575 1780179148 104:ℚ)-1*((gMoment 1048575 1785615355 105:ℚ)-gMoment 1048575 1780179148 104))/_=_
  rw [sc_b1a_23_qL,sc_b1a_23_slope,sc_b1a_23_cof.1,sc_b1a_23_src.2,sc_b1a_23_cof.2]; decide +kernel
private theorem sc_b1a_23_val : target sc_b1a_23.plan sc_b1a_23.d 5=sc_b1a_23r := by
  unfold target; dsimp only
  rw [sc_b1a_23T,sc_b1a_23bound,sc_b1a_23_slope,sc_b1a_23c0,sc_b1a_23c1,sc_b1a_23c2,sc_b1a_23c3]; decide +kernel
private theorem sc_b1a_23_prf : certifies 23 (slab (829/160) (1659/320)) sc_b1a_23w sc_b1a_23r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_23 : Covers1a (829/160) (1659/320) := leaf1a sc_b1a_23 sc_b1a_23_valid sc_b1a_23w (BinaryRowFive.checked_as _ _ sc_b1a_23_val sc_b1a_23_prf)
private theorem sc_b1a_24_src : varsKerDExact 1048575 1785333619 105=75399861864438 ∧ gMoment 1048575 1785333619 105=45337442668405260 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_cof : varsKerDExact 1048575 1779894136 104=74261317906837 ∧ gMoment 1048575 1779894136 104=44500573212516654 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_24_qL : B6402ProfileSecant.vquotLbQ 1785333619 1 600 105 (1659/320) = (39110110588707512436271/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1785333619 105:ℚ)-varsKerDUpperQ 1048575 ((1785333619:ℚ)-(1659/320)*1048575) 104) / _ = _
  rw [sc_b1a_24_src.1, show ((1785333619:ℚ)-(1659/320)*1048575)=(((113913434431:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 113913434431 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 113913434431 64=2551606945354049277016529 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_24_qR : B6402ProfileSecant.vquotLbQ 1785333619 1 600 105 (83/16) = (2444987177706973103431/1621294319665152000000) := by
  change ((varsKerDExact 1048575 1785333619 105:ℚ)-varsKerDUpperQ 1048575 ((1785333619:ℚ)-(83/16)*1048575) 104) / _ = _
  rw [sc_b1a_24_src.1, show ((1785333619:ℚ)-(83/16)*1048575)=(((28478306179:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28478306179 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28478306179 16=159474828818715326237369 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_24 : Ticket := ⟨⟨1785333619,5439483,600,105,0,0,1,4382430321,(1659/320),(83/16)⟩,86,2246379064,2142,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_24_valid : soundScalarTicket 20972 sc_b1a_24=true := by decide +kernel
private theorem sc_b1a_24_slope : B6402EndpointBudget.slope sc_b1a_24.plan=(1847126739443/15461882265600) := by
  change (B6402ProfileSecant.vquotLbQ 1785333619 1 600 105 (83/16)-B6402ProfileSecant.vquotLbQ 1785333619 1 600 105 (1659/320))/(_-_)=_
  rw [sc_b1a_24_qR,sc_b1a_24_qL]; decide +kernel
private def sc_b1a_24w : Weights := [(0,(511242879419/200000)),(1,(1278107198547/1000000)),(4,(1917160797821/1000000)),(5,(319526799637/500000)),(6,(1189240191844127/180000)),(8,(202249069518134537624519/386547056640000))]
private def sc_b1a_24r : Row := ⟨[(0,(380654927991823/60000)),(1,(2378020265096777/360000)),(2,(1189240191844127/180000)),(3,(2285309916886747/360000)),(22,(-8094903261770458383071/15461882265600))],(25247099779812897017117106532753/6485177278660608000000)⟩
private theorem sc_b1a_24c0 : weightedCost sc_b1a_24.plan sc_b1a_24.d 0 4382429796 5=2283929567950938 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429796+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_24_l0.1,sc_b1a_24_l1.1,sc_b1a_24_l0.2,sc_b1a_24_l1.2]; decide +kernel
private theorem sc_b1a_24c1 : weightedCost sc_b1a_24.plan sc_b1a_24.d 1 4382429796 5=2378020265096777 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429796+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_24_l2.1,sc_b1a_24_l3.1,sc_b1a_24_l2.2,sc_b1a_24_l3.2]; decide +kernel
private theorem sc_b1a_24c2 : weightedCost sc_b1a_24.plan sc_b1a_24.d 2 4382429796 5=2378480383688254 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429796+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_24_l4.1,sc_b1a_24_l5.1,sc_b1a_24_l4.2,sc_b1a_24_l5.2]; decide +kernel
private theorem sc_b1a_24c3 : weightedCost sc_b1a_24.plan sc_b1a_24.d 3 4382429796 5=2285309916886747 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429796+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_24_l6.1,sc_b1a_24_l7.1,sc_b1a_24_l6.2,sc_b1a_24_l7.2]; decide +kernel
private theorem sc_b1a_24T : (sc_b1a_24.plan.cap:ℚ)-sc_b1a_24.plan.s*5=4382429796 := by decide +kernel
private theorem sc_b1a_24bound : B6402EndpointBudget.rhs sc_b1a_24.plan 5=(25247099779812897017117106532753/6485177278660608000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_24T]
  change (B6402ProfileSecant.vquotLbQ 1785333619 1 600 105 (1659/320)-B6402EndpointBudget.slope sc_b1a_24.plan*(1659/320))*(4382429796+1)+
    (5*(varsKerDExact 1048575 1779894136 104:ℚ)-1*((gMoment 1048575 1785333619 105:ℚ)-gMoment 1048575 1779894136 104))/_=_
  rw [sc_b1a_24_qL,sc_b1a_24_slope,sc_b1a_24_cof.1,sc_b1a_24_src.2,sc_b1a_24_cof.2]; decide +kernel
private theorem sc_b1a_24_val : target sc_b1a_24.plan sc_b1a_24.d 5=sc_b1a_24r := by
  unfold target; dsimp only
  rw [sc_b1a_24T,sc_b1a_24bound,sc_b1a_24_slope,sc_b1a_24c0,sc_b1a_24c1,sc_b1a_24c2,sc_b1a_24c3]; decide +kernel
private theorem sc_b1a_24_prf : certifies 23 (slab (1659/320) (83/16)) sc_b1a_24w sc_b1a_24r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_24 : Covers1a (1659/320) (83/16) := leaf1a sc_b1a_24 sc_b1a_24_valid sc_b1a_24w (BinaryRowFive.checked_as _ _ sc_b1a_24_val sc_b1a_24_prf)
private theorem sc_b1a_25_src : varsKerDExact 1048575 1785051797 105=75375321650144 ∧ gMoment 1048575 1785051797 105=45315924769321838 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_cof : varsKerDExact 1048575 1779609037 104=74236794688279 ∧ gMoment 1048575 1779609037 104=44479137543778032 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_25_qL : B6402ProfileSecant.vquotLbQ 1785051797 1 600 105 (83/16) = (54318651452332012547/36028762659225600000) := by
  change ((varsKerDExact 1048575 1785051797 105:ℚ)-varsKerDUpperQ 1048575 ((1785051797:ℚ)-(83/16)*1048575) 104) / _ = _
  rw [sc_b1a_25_src.1, show ((1785051797:ℚ)-(83/16)*1048575)=(((28473797027:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 28473797027 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 28473797027 16=159422777022410936785785 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_25_qR : B6402ProfileSecant.vquotLbQ 1785051797 1 600 105 (1661/320) = (869313593350990172699/576460202547609600000) := by
  change ((varsKerDExact 1048575 1785051797 105:ℚ)-varsKerDUpperQ 1048575 ((1785051797:ℚ)-(1661/320)*1048575) 104) / _ = _
  rw [sc_b1a_25_src.1, show ((1785051797:ℚ)-(1661/320)*1048575)=(((113894978393:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 113894978393 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 113894978393 64=2550754749703459479834945 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_25 : Ticket := ⟨⟨1785051797,5442760,600,105,0,0,1,4382430321,(83/16),(1661/320)⟩,86,2246441327,2142,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_25_valid : soundScalarTicket 20972 sc_b1a_25=true := by decide +kernel
private theorem sc_b1a_25_slope : B6402EndpointBudget.slope sc_b1a_25.plan=(5130060169229/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1785051797 1 600 105 (1661/320)-B6402ProfileSecant.vquotLbQ 1785051797 1 600 105 (83/16))/(_-_)=_
  rw [sc_b1a_25_qR,sc_b1a_25_qL]; decide +kernel
private def sc_b1a_25w : Weights := [(0,(511242879419/200000)),(1,(1278107198547/1000000)),(4,(1917160797821/1000000)),(5,(319526799637/500000)),(6,(1189240191844127/180000)),(8,(22468404987573485232929/42949672960000))]
private def sc_b1a_25r : Row := ⟨[(0,(380654927991823/60000)),(1,(2378020265096777/360000)),(2,(1189240191844127/180000)),(3,(2285309916886747/360000)),(22,(-22482128546032032116513/42949672960000))],(186952977315306892907967558577/48038350212300800000)⟩
private theorem sc_b1a_25c0 : weightedCost sc_b1a_25.plan sc_b1a_25.d 0 4382429796 5=2283929567950938 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429796+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_25_l0.1,sc_b1a_25_l1.1,sc_b1a_25_l0.2,sc_b1a_25_l1.2]; decide +kernel
private theorem sc_b1a_25c1 : weightedCost sc_b1a_25.plan sc_b1a_25.d 1 4382429796 5=2378020265096777 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429796+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_25_l2.1,sc_b1a_25_l3.1,sc_b1a_25_l2.2,sc_b1a_25_l3.2]; decide +kernel
private theorem sc_b1a_25c2 : weightedCost sc_b1a_25.plan sc_b1a_25.d 2 4382429796 5=2378480383688254 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429796+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_25_l4.1,sc_b1a_25_l5.1,sc_b1a_25_l4.2,sc_b1a_25_l5.2]; decide +kernel
private theorem sc_b1a_25c3 : weightedCost sc_b1a_25.plan sc_b1a_25.d 3 4382429796 5=2285309916886747 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429796+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_25_l6.1,sc_b1a_25_l7.1,sc_b1a_25_l6.2,sc_b1a_25_l7.2]; decide +kernel
private theorem sc_b1a_25T : (sc_b1a_25.plan.cap:ℚ)-sc_b1a_25.plan.s*5=4382429796 := by decide +kernel
private theorem sc_b1a_25bound : B6402EndpointBudget.rhs sc_b1a_25.plan 5=(186952977315306892907967558577/48038350212300800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_25T]
  change (B6402ProfileSecant.vquotLbQ 1785051797 1 600 105 (83/16)-B6402EndpointBudget.slope sc_b1a_25.plan*(83/16))*(4382429796+1)+
    (5*(varsKerDExact 1048575 1779609037 104:ℚ)-1*((gMoment 1048575 1785051797 105:ℚ)-gMoment 1048575 1779609037 104))/_=_
  rw [sc_b1a_25_qL,sc_b1a_25_slope,sc_b1a_25_cof.1,sc_b1a_25_src.2,sc_b1a_25_cof.2]; decide +kernel
private theorem sc_b1a_25_val : target sc_b1a_25.plan sc_b1a_25.d 5=sc_b1a_25r := by
  unfold target; dsimp only
  rw [sc_b1a_25T,sc_b1a_25bound,sc_b1a_25_slope,sc_b1a_25c0,sc_b1a_25c1,sc_b1a_25c2,sc_b1a_25c3]; decide +kernel
private theorem sc_b1a_25_prf : certifies 23 (slab (83/16) (1661/320)) sc_b1a_25w sc_b1a_25r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_25 : Covers1a (83/16) (1661/320) := leaf1a sc_b1a_25 sc_b1a_25_valid sc_b1a_25w (BinaryRowFive.checked_as _ _ sc_b1a_25_val sc_b1a_25_prf)
private theorem sc_b1a_26_src : varsKerDExact 1048575 1784769975 105=75350781435850 ∧ gMoment 1048575 1784769975 105=45294406870238416 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_cof : varsKerDExact 1048575 1779323938 104=74212277075338 ∧ gMoment 1048575 1779323938 104=44457711387050658 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_26_qL : B6402ProfileSecant.vquotLbQ 1784769975 1 600 105 (1661/320) = (39108608338619923133887/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1784769975 105:ℚ)-varsKerDUpperQ 1048575 ((1784769975:ℚ)-(1661/320)*1048575) 104) / _ = _
  rw [sc_b1a_26_src.1, show ((1784769975:ℚ)-(1661/320)*1048575)=(((113876941785:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 113876941785 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 113876941785 64=2549922058527131362626113 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_26_qR : B6402ProfileSecant.vquotLbQ 1784769975 1 600 105 (831/160) = (9779572348561720847623/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1784769975 105:ℚ)-varsKerDUpperQ 1048575 ((1784769975:ℚ)-(831/160)*1048575) 104) / _ = _
  rw [sc_b1a_26_src.1, show ((1784769975:ℚ)-(831/160)*1048575)=(((56938366035:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 56938366035 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 56938366035 32=637478094367876100592377 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_26 : Ticket := ⟨⟨1784769975,5446037,600,105,0,0,1,4382430321,(1661/320),(831/160)⟩,86,2246503590,2142,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_26_valid : soundScalarTicket 20972 sc_b1a_26=true := by decide +kernel
private theorem sc_b1a_26_slope : B6402EndpointBudget.slope sc_b1a_26.plan=(46162914560047/386547056640000) := by
  change (B6402ProfileSecant.vquotLbQ 1784769975 1 600 105 (831/160)-B6402ProfileSecant.vquotLbQ 1784769975 1 600 105 (1661/320))/(_-_)=_
  rw [sc_b1a_26_qR,sc_b1a_26_qL]; decide +kernel
private def sc_b1a_26w : Weights := [(0,(511242879419/200000)),(1,(1278107198547/1000000)),(4,(1917160797821/1000000)),(5,(319526799637/500000)),(6,(1189240191844127/180000)),(8,(202182220258188196568203/386547056640000))]
private def sc_b1a_26r : Row := ⟨[(0,(380654927991823/60000)),(1,(2378020265096777/360000)),(2,(1189240191844127/180000)),(3,(2285309916886747/360000)),(22,(-202305732284315118520459/386547056640000))],(50460110262152776455577305671927/12970354557321216000000)⟩
private theorem sc_b1a_26c0 : weightedCost sc_b1a_26.plan sc_b1a_26.d 0 4382429796 5=2283929567950938 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429796+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_26_l0.1,sc_b1a_26_l1.1,sc_b1a_26_l0.2,sc_b1a_26_l1.2]; decide +kernel
private theorem sc_b1a_26c1 : weightedCost sc_b1a_26.plan sc_b1a_26.d 1 4382429796 5=2378020265096777 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429796+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_26_l2.1,sc_b1a_26_l3.1,sc_b1a_26_l2.2,sc_b1a_26_l3.2]; decide +kernel
private theorem sc_b1a_26c2 : weightedCost sc_b1a_26.plan sc_b1a_26.d 2 4382429796 5=2378480383688254 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429796+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_26_l4.1,sc_b1a_26_l5.1,sc_b1a_26_l4.2,sc_b1a_26_l5.2]; decide +kernel
private theorem sc_b1a_26c3 : weightedCost sc_b1a_26.plan sc_b1a_26.d 3 4382429796 5=2285309916886747 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429796+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_26_l6.1,sc_b1a_26_l7.1,sc_b1a_26_l6.2,sc_b1a_26_l7.2]; decide +kernel
private theorem sc_b1a_26T : (sc_b1a_26.plan.cap:ℚ)-sc_b1a_26.plan.s*5=4382429796 := by decide +kernel
private theorem sc_b1a_26bound : B6402EndpointBudget.rhs sc_b1a_26.plan 5=(50460110262152776455577305671927/12970354557321216000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_26T]
  change (B6402ProfileSecant.vquotLbQ 1784769975 1 600 105 (1661/320)-B6402EndpointBudget.slope sc_b1a_26.plan*(1661/320))*(4382429796+1)+
    (5*(varsKerDExact 1048575 1779323938 104:ℚ)-1*((gMoment 1048575 1784769975 105:ℚ)-gMoment 1048575 1779323938 104))/_=_
  rw [sc_b1a_26_qL,sc_b1a_26_slope,sc_b1a_26_cof.1,sc_b1a_26_src.2,sc_b1a_26_cof.2]; decide +kernel
private theorem sc_b1a_26_val : target sc_b1a_26.plan sc_b1a_26.d 5=sc_b1a_26r := by
  unfold target; dsimp only
  rw [sc_b1a_26T,sc_b1a_26bound,sc_b1a_26_slope,sc_b1a_26c0,sc_b1a_26c1,sc_b1a_26c2,sc_b1a_26c3]; decide +kernel
private theorem sc_b1a_26_prf : certifies 23 (slab (1661/320) (831/160)) sc_b1a_26w sc_b1a_26r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_26 : Covers1a (1661/320) (831/160) := leaf1a sc_b1a_26 sc_b1a_26_valid sc_b1a_26w (BinaryRowFive.checked_as _ _ sc_b1a_26_val sc_b1a_26_prf)
private theorem sc_b1a_27_src : varsKerDExact 1048575 1784488153 105=75326251009840 ∧ gMoment 1048575 1784488153 105=45272905630814362 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_cof : varsKerDExact 1048575 1779038839 104=74187768681928 ∧ gMoment 1048575 1779038839 104=44436300876588192 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l0 : rankKerD 772 105=58854498 ∧ localMoment 772 105=32369551482 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l1 : rankKerD 772 104=58333342 ∧ localMoment 772 104=32062550378 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l2 : rankKerD 686 105=46095581 ∧ localMoment 686 105=22714366570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l3 : rankKerD 685 104=45552955 ∧ localMoment 685 104=22400671650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l4 : rankKerD 600 105=34897220 ∧ localMoment 600 105=15200264490 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l5 : rankKerD 598 104=34354489 ∧ localMoment 598 104=14906024692 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l6 : rankKerD 514 105=25259415 ∧ localMoment 514 105=9558829610 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_l7 : rankKerD 511 104=24737944 ∧ localMoment 511 104=9303355250 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_27_qL : B6402ProfileSecant.vquotLbQ 1784488153 1 600 105 (831/160) = (9776996197521675981703/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1784488153 105:ℚ)-varsKerDUpperQ 1048575 ((1784488153:ℚ)-(831/160)*1048575) 104) / _ = _
  rw [sc_b1a_27_src.1, show ((1784488153:ℚ)-(831/160)*1048575)=(((56929347731:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 56929347731 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 56929347731 32=637269955964929599794297 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_27_qR : B6402ProfileSecant.vquotLbQ 1784488153 1 600 105 (1663/320) = (39117664246225115702407/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1784488153 105:ℚ)-varsKerDUpperQ 1048575 ((1784488153:ℚ)-(1663/320)*1048575) 104) / _ = _
  rw [sc_b1a_27_src.1, show ((1784488153:ℚ)-(1663/320)*1048575)=(((113858485747:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 104 (by decide) 113858485747 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 104 113858485747 64=2549070144403579987401593 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_27 : Ticket := ⟨⟨1784488153,5449314,600,105,0,0,1,4382430321,(831/160),(1663/320)⟩,86,2246565853,2142,2834895,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_27_valid : soundScalarTicket 20972 sc_b1a_27=true := by decide +kernel
private theorem sc_b1a_27_slope : B6402EndpointBudget.slope sc_b1a_27.plan=(46155287597033/386547056640000) := by
  change (B6402ProfileSecant.vquotLbQ 1784488153 1 600 105 (1663/320)-B6402ProfileSecant.vquotLbQ 1784488153 1 600 105 (831/160))/(_-_)=_
  rw [sc_b1a_27_qR,sc_b1a_27_qL]; decide +kernel
private def sc_b1a_27w : Weights := [(0,(511242879419/200000)),(1,(1278107198547/1000000)),(4,(1917160797821/1000000)),(5,(319526799637/500000)),(6,(1189240191844127/180000)),(8,(40429759125643005208009/77309411328000))]
private def sc_b1a_27r : Row := ⟨[(0,(380654927991823/60000)),(1,(2378020265096777/360000)),(2,(1189240191844127/180000)),(3,(2285309916886747/360000)),(22,(-202272307654341947992301/386547056640000))],(50443355675501681676392010321917/12970354557321216000000)⟩
private theorem sc_b1a_27c0 : weightedCost sc_b1a_27.plan sc_b1a_27.d 0 4382429796 5=2283929567950938 := by
  change ((rankKerD 772 105:ℚ)-rankKerD 772 104)*(4382429796+1)+5*(rankKerD 772 104:ℚ)-1*((localMoment 772 105:ℚ)-localMoment 772 104)=_
  rw [sc_b1a_27_l0.1,sc_b1a_27_l1.1,sc_b1a_27_l0.2,sc_b1a_27_l1.2]; decide +kernel
private theorem sc_b1a_27c1 : weightedCost sc_b1a_27.plan sc_b1a_27.d 1 4382429796 5=2378020265096777 := by
  change ((rankKerD 686 105:ℚ)-rankKerD 685 104)*(4382429796+1)+5*(rankKerD 685 104:ℚ)-1*((localMoment 686 105:ℚ)-localMoment 685 104)=_
  rw [sc_b1a_27_l2.1,sc_b1a_27_l3.1,sc_b1a_27_l2.2,sc_b1a_27_l3.2]; decide +kernel
private theorem sc_b1a_27c2 : weightedCost sc_b1a_27.plan sc_b1a_27.d 2 4382429796 5=2378480383688254 := by
  change ((rankKerD 600 105:ℚ)-rankKerD 598 104)*(4382429796+1)+5*(rankKerD 598 104:ℚ)-1*((localMoment 600 105:ℚ)-localMoment 598 104)=_
  rw [sc_b1a_27_l4.1,sc_b1a_27_l5.1,sc_b1a_27_l4.2,sc_b1a_27_l5.2]; decide +kernel
private theorem sc_b1a_27c3 : weightedCost sc_b1a_27.plan sc_b1a_27.d 3 4382429796 5=2285309916886747 := by
  change ((rankKerD 514 105:ℚ)-rankKerD 511 104)*(4382429796+1)+5*(rankKerD 511 104:ℚ)-1*((localMoment 514 105:ℚ)-localMoment 511 104)=_
  rw [sc_b1a_27_l6.1,sc_b1a_27_l7.1,sc_b1a_27_l6.2,sc_b1a_27_l7.2]; decide +kernel
private theorem sc_b1a_27T : (sc_b1a_27.plan.cap:ℚ)-sc_b1a_27.plan.s*5=4382429796 := by decide +kernel
private theorem sc_b1a_27bound : B6402EndpointBudget.rhs sc_b1a_27.plan 5=(50443355675501681676392010321917/12970354557321216000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_27T]
  change (B6402ProfileSecant.vquotLbQ 1784488153 1 600 105 (831/160)-B6402EndpointBudget.slope sc_b1a_27.plan*(831/160))*(4382429796+1)+
    (5*(varsKerDExact 1048575 1779038839 104:ℚ)-1*((gMoment 1048575 1784488153 105:ℚ)-gMoment 1048575 1779038839 104))/_=_
  rw [sc_b1a_27_qL,sc_b1a_27_slope,sc_b1a_27_cof.1,sc_b1a_27_src.2,sc_b1a_27_cof.2]; decide +kernel
private theorem sc_b1a_27_val : target sc_b1a_27.plan sc_b1a_27.d 5=sc_b1a_27r := by
  unfold target; dsimp only
  rw [sc_b1a_27T,sc_b1a_27bound,sc_b1a_27_slope,sc_b1a_27c0,sc_b1a_27c1,sc_b1a_27c2,sc_b1a_27c3]; decide +kernel
private theorem sc_b1a_27_prf : certifies 23 (slab (831/160) (1663/320)) sc_b1a_27w sc_b1a_27r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_27 : Covers1a (831/160) (1663/320) := leaf1a sc_b1a_27 sc_b1a_27_valid sc_b1a_27w (BinaryRowFive.checked_as _ _ sc_b1a_27_val sc_b1a_27_prf)
private theorem sc_b1a_28_src : varsKerDExact 1048575 3568412835 210=600711670590361 ∧ gMoment 1048575 3568412835 210=722281761528599636 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_cof : varsKerDExact 1048575 3562960245 209=596154223453818 ∧ gMoment 1048575 3562960245 209=715577109943459814 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_28_qL : B6402ProfileSecant.vquotLbQ 3568412835 1 1200 210 (1663/320) = (156552902839026323886437/103762836458569728000000) := by
  change ((varsKerDExact 1048575 3568412835 210:ℚ)-varsKerDUpperQ 1048575 ((3568412835:ℚ)-(1663/320)*1048575) 209) / _ = _
  rw [sc_b1a_28_src.1, show ((3568412835:ℚ)-(1663/320)*1048575)=(((228029665395:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 228029665395 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 228029665395 64=20483723249129955833835163 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_28_qR : B6402ProfileSecant.vquotLbQ 3568412835 1 1200 210 (26/5) = (38230408550890475627/25332723744768000000) := by
  change ((varsKerDExact 1048575 3568412835 210:ℚ)-varsKerDUpperQ 1048575 ((3568412835:ℚ)-(26/5)*1048575) 209) / _ = _
  rw [sc_b1a_28_src.1, show ((3568412835:ℚ)-(26/5)*1048575)=(((3562960245:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 3562960245 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 3562960245 1=5000899511363411808973 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_28 : Ticket := ⟨⟨3568412835,5452590,1200,210,0,0,1,2215745857,(1663/320),(26/5)⟩,172,4493256195,4285,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_28_valid : soundScalarTicket 20972 sc_b1a_28=true := by decide +kernel
private theorem sc_b1a_28_slope : B6402EndpointBudget.slope sc_b1a_28.plan=(185254204139257/1546188226560000) := by
  change (B6402ProfileSecant.vquotLbQ 3568412835 1 1200 210 (26/5)-B6402ProfileSecant.vquotLbQ 3568412835 1 1200 210 (1663/320))/(_-_)=_
  rw [sc_b1a_28_qR,sc_b1a_28_qL]; decide +kernel
private def sc_b1a_28w : Weights := [(0,(5945174201187/1000000)),(1,(2972587100593/1000000)),(4,(445888065089/100000)),(5,(1486293550297/1000000)),(6,(962712561994837/288000)),(8,(51165874660400584149373/193273528320000))]
private def sc_b1a_28r : Row := ⟨[(0,(230790311456323/72000)),(1,(480928228454933/144000)),(2,(962712561994837/288000)),(3,(925729550189479/288000)),(22,(-51309505122716350840957/193273528320000))],(198950344796306755751066493349/101330894979072000000)⟩
private theorem sc_b1a_28c0 : weightedCost sc_b1a_28.plan sc_b1a_28.d 0 2215744807 5=4615806229126460 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744807+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_28_l0.1,sc_b1a_28_l1.1,sc_b1a_28_l0.2,sc_b1a_28_l1.2]; decide +kernel
private theorem sc_b1a_28c1 : weightedCost sc_b1a_28.plan sc_b1a_28.d 1 2215744807 5=4809282284549330 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744807+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_28_l2.1,sc_b1a_28_l3.1,sc_b1a_28_l2.2,sc_b1a_28_l3.2]; decide +kernel
private theorem sc_b1a_28c2 : weightedCost sc_b1a_28.plan sc_b1a_28.d 2 2215744807 5=4813562809974185 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744807+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_28_l4.1,sc_b1a_28_l5.1,sc_b1a_28_l4.2,sc_b1a_28_l5.2]; decide +kernel
private theorem sc_b1a_28c3 : weightedCost sc_b1a_28.plan sc_b1a_28.d 3 2215744807 5=4628647750947395 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744807+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_28_l6.1,sc_b1a_28_l7.1,sc_b1a_28_l6.2,sc_b1a_28_l7.2]; decide +kernel
private theorem sc_b1a_28T : (sc_b1a_28.plan.cap:ℚ)-sc_b1a_28.plan.s*5=2215744807 := by decide +kernel
private theorem sc_b1a_28bound : B6402EndpointBudget.rhs sc_b1a_28.plan 5=(198950344796306755751066493349/101330894979072000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_28T]
  change (B6402ProfileSecant.vquotLbQ 3568412835 1 1200 210 (1663/320)-B6402EndpointBudget.slope sc_b1a_28.plan*(1663/320))*(2215744807+1)+
    (5*(varsKerDExact 1048575 3562960245 209:ℚ)-1*((gMoment 1048575 3568412835 210:ℚ)-gMoment 1048575 3562960245 209))/_=_
  rw [sc_b1a_28_qL,sc_b1a_28_slope,sc_b1a_28_cof.1,sc_b1a_28_src.2,sc_b1a_28_cof.2]; decide +kernel
private theorem sc_b1a_28_val : target sc_b1a_28.plan sc_b1a_28.d 5=sc_b1a_28r := by
  unfold target; dsimp only
  rw [sc_b1a_28T,sc_b1a_28bound,sc_b1a_28_slope,sc_b1a_28c0,sc_b1a_28c1,sc_b1a_28c2,sc_b1a_28c3]; decide +kernel
private theorem sc_b1a_28_prf : certifies 23 (slab (1663/320) (26/5)) sc_b1a_28w sc_b1a_28r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_28 : Covers1a (1663/320) (26/5) := leaf1a sc_b1a_28 sc_b1a_28_valid sc_b1a_28w (BinaryRowFive.checked_as _ _ sc_b1a_28_val sc_b1a_28_prf)
private theorem sc_b1a_29_src : varsKerDExact 1048575 3567849191 210=600515994865877 ∧ gMoment 1048575 3567849191 210=721938758630591572 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_cof : varsKerDExact 1048575 3562393324 209=595958624087787 ∧ gMoment 1048575 3562393324 209=715234797339609321 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_29_qL : B6402ProfileSecant.vquotLbQ 3567849191 1 1200 210 (26/5) = (7644070295611962071/5066544748953600000) := by
  change ((varsKerDExact 1048575 3567849191 210:ℚ)-varsKerDUpperQ 1048575 ((3567849191:ℚ)-(26/5)*1048575) 209) / _ = _
  rw [sc_b1a_29_src.1, show ((3567849191:ℚ)-(26/5)*1048575)=(((3562396601:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 3562396601 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 3562396601 1=4999268123053835991845 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_29_qR : B6402ProfileSecant.vquotLbQ 3567849191 1 1200 210 (333/64) = (31317880772629860505313/20752567291713945600000) := by
  change ((varsKerDExact 1048575 3567849191 210:ℚ)-varsKerDUpperQ 1048575 ((3567849191:ℚ)-(333/64)*1048575) 209) / _ = _
  rw [sc_b1a_29_src.1, show ((3567849191:ℚ)-(333/64)*1048575)=(((227993172749:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227993172749 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227993172749 64=20476963387819495903284635 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_29 : Ticket := ⟨⟨3567849191,5455867,1200,210,0,0,1,2215745857,(26/5),(333/64)⟩,172,4493380721,4285,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_29_valid : soundScalarTicket 20972 sc_b1a_29=true := by decide +kernel
private theorem sc_b1a_29_slope : B6402EndpointBudget.slope sc_b1a_29.plan=(61741266347693/515396075520000) := by
  change (B6402ProfileSecant.vquotLbQ 3567849191 1 1200 210 (333/64)-B6402ProfileSecant.vquotLbQ 3567849191 1 1200 210 (26/5))/(_-_)=_
  rw [sc_b1a_29_qR,sc_b1a_29_qL]; decide +kernel
private def sc_b1a_29w : Weights := [(0,(5945174201187/1000000)),(1,(2972587100593/1000000)),(4,(445888065089/100000)),(5,(1486293550297/1000000)),(6,(962712561994837/288000)),(8,(3410496894576762742093/12884901888000))]
private def sc_b1a_29r : Row := ⟨[(0,(230790311456323/72000)),(1,(480928228454933/144000)),(2,(962712561994837/288000)),(3,(925729550189479/288000)),(22,(-17100361293655735940993/64424509440000))],(39776833589658929459966524831/20266178995814400000)⟩
private theorem sc_b1a_29c0 : weightedCost sc_b1a_29.plan sc_b1a_29.d 0 2215744807 5=4615806229126460 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744807+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_29_l0.1,sc_b1a_29_l1.1,sc_b1a_29_l0.2,sc_b1a_29_l1.2]; decide +kernel
private theorem sc_b1a_29c1 : weightedCost sc_b1a_29.plan sc_b1a_29.d 1 2215744807 5=4809282284549330 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744807+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_29_l2.1,sc_b1a_29_l3.1,sc_b1a_29_l2.2,sc_b1a_29_l3.2]; decide +kernel
private theorem sc_b1a_29c2 : weightedCost sc_b1a_29.plan sc_b1a_29.d 2 2215744807 5=4813562809974185 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744807+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_29_l4.1,sc_b1a_29_l5.1,sc_b1a_29_l4.2,sc_b1a_29_l5.2]; decide +kernel
private theorem sc_b1a_29c3 : weightedCost sc_b1a_29.plan sc_b1a_29.d 3 2215744807 5=4628647750947395 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744807+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_29_l6.1,sc_b1a_29_l7.1,sc_b1a_29_l6.2,sc_b1a_29_l7.2]; decide +kernel
private theorem sc_b1a_29T : (sc_b1a_29.plan.cap:ℚ)-sc_b1a_29.plan.s*5=2215744807 := by decide +kernel
private theorem sc_b1a_29bound : B6402EndpointBudget.rhs sc_b1a_29.plan 5=(39776833589658929459966524831/20266178995814400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_29T]
  change (B6402ProfileSecant.vquotLbQ 3567849191 1 1200 210 (26/5)-B6402EndpointBudget.slope sc_b1a_29.plan*(26/5))*(2215744807+1)+
    (5*(varsKerDExact 1048575 3562393324 209:ℚ)-1*((gMoment 1048575 3567849191 210:ℚ)-gMoment 1048575 3562393324 209))/_=_
  rw [sc_b1a_29_qL,sc_b1a_29_slope,sc_b1a_29_cof.1,sc_b1a_29_src.2,sc_b1a_29_cof.2]; decide +kernel
private theorem sc_b1a_29_val : target sc_b1a_29.plan sc_b1a_29.d 5=sc_b1a_29r := by
  unfold target; dsimp only
  rw [sc_b1a_29T,sc_b1a_29bound,sc_b1a_29_slope,sc_b1a_29c0,sc_b1a_29c1,sc_b1a_29c2,sc_b1a_29c3]; decide +kernel
private theorem sc_b1a_29_prf : certifies 23 (slab (26/5) (333/64)) sc_b1a_29w sc_b1a_29r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_29 : Covers1a (26/5) (333/64) := leaf1a sc_b1a_29 sc_b1a_29_valid sc_b1a_29w (BinaryRowFive.checked_as _ _ sc_b1a_29_val sc_b1a_29_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b1a_15

section Sec_sc_b1a_30
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers1a slab target
private theorem sc_b1a_30_src : varsKerDExact 1048575 3567285547 210=600320330924073 ∧ gMoment 1048575 3567285547 210=721595795829043548 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_cof : varsKerDExact 1048575 3561826403 209=595763043910487 ∧ gMoment 1048575 3561826403 209=714892549922764636 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_30_qL : B6402ProfileSecant.vquotLbQ 3567285547 1 1200 210 (333/64) = (31309503626529789362401/20752567291713945600000) := by
  change ((varsKerDExact 1048575 3567285547 210:ℚ)-varsKerDUpperQ 1048575 ((3567285547:ℚ)-(333/64)*1048575) 209) / _ = _
  rw [sc_b1a_30_src.1, show ((3567285547:ℚ)-(333/64)*1048575)=(((227957099533:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227957099533 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227957099533 64=20470282318113075286096795 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_30_qR : B6402ProfileSecant.vquotLbQ 3567285547 1 1200 210 (833/160) = (7829317798263026057761/5188141822928486400000) := by
  change ((varsKerDExact 1048575 3567285547 210:ℚ)-varsKerDUpperQ 1048575 ((3567285547:ℚ)-(833/160)*1048575) 209) / _ = _
  rw [sc_b1a_30_src.1, show ((3567285547:ℚ)-(833/160)*1048575)=(((113978444909:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 113978444909 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 113978444909 32=5117560870070115927938395 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_30 : Ticket := ⟨⟨3567285547,5459144,1200,210,0,0,1,2215745846,(333/64),(833/160)⟩,172,4493505247,4285,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_30_valid : soundScalarTicket 20972 sc_b1a_30=true := by decide +kernel
private theorem sc_b1a_30_slope : B6402EndpointBudget.slope sc_b1a_30.plan=(185193393946901/1546188226560000) := by
  change (B6402ProfileSecant.vquotLbQ 3567285547 1 1200 210 (833/160)-B6402ProfileSecant.vquotLbQ 3567285547 1 1200 210 (333/64))/(_-_)=_
  rw [sc_b1a_30_qR,sc_b1a_30_qL]; decide +kernel
private def sc_b1a_30w : Weights := [(0,(5945174171671/1000000)),(1,(594517417167/200000)),(4,(4458880628753/1000000)),(5,(743146771459/500000)),(6,(1604520928692463/480000)),(8,(136397418461265235837643/515396075520000))]
private def sc_b1a_30r : Row := ⟨[(0,(184632248248457/57600)),(1,(801547043445631/240000)),(2,(1604520928692463/480000)),(3,(1157161931992151/360000)),(22,(-136780433025539061674699/515396075520000))],(2262090031090480769163337936619/1152920405095219200000)⟩
private theorem sc_b1a_30c0 : weightedCost sc_b1a_30.plan sc_b1a_30.d 0 2215744796 5=4615806206211425 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744796+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_30_l0.1,sc_b1a_30_l1.1,sc_b1a_30_l0.2,sc_b1a_30_l1.2]; decide +kernel
private theorem sc_b1a_30c1 : weightedCost sc_b1a_30.plan sc_b1a_30.d 1 2215744796 5=4809282260673786 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744796+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_30_l2.1,sc_b1a_30_l3.1,sc_b1a_30_l2.2,sc_b1a_30_l3.2]; decide +kernel
private theorem sc_b1a_30c2 : weightedCost sc_b1a_30.plan sc_b1a_30.d 2 2215744796 5=4813562786077389 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744796+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_30_l4.1,sc_b1a_30_l5.1,sc_b1a_30_l4.2,sc_b1a_30_l5.2]; decide +kernel
private theorem sc_b1a_30c3 : weightedCost sc_b1a_30.plan sc_b1a_30.d 3 2215744796 5=4628647727968604 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744796+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_30_l6.1,sc_b1a_30_l7.1,sc_b1a_30_l6.2,sc_b1a_30_l7.2]; decide +kernel
private theorem sc_b1a_30T : (sc_b1a_30.plan.cap:ℚ)-sc_b1a_30.plan.s*5=2215744796 := by decide +kernel
private theorem sc_b1a_30bound : B6402EndpointBudget.rhs sc_b1a_30.plan 5=(2262090031090480769163337936619/1152920405095219200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_30T]
  change (B6402ProfileSecant.vquotLbQ 3567285547 1 1200 210 (333/64)-B6402EndpointBudget.slope sc_b1a_30.plan*(333/64))*(2215744796+1)+
    (5*(varsKerDExact 1048575 3561826403 209:ℚ)-1*((gMoment 1048575 3567285547 210:ℚ)-gMoment 1048575 3561826403 209))/_=_
  rw [sc_b1a_30_qL,sc_b1a_30_slope,sc_b1a_30_cof.1,sc_b1a_30_src.2,sc_b1a_30_cof.2]; decide +kernel
private theorem sc_b1a_30_val : target sc_b1a_30.plan sc_b1a_30.d 5=sc_b1a_30r := by
  unfold target; dsimp only
  rw [sc_b1a_30T,sc_b1a_30bound,sc_b1a_30_slope,sc_b1a_30c0,sc_b1a_30c1,sc_b1a_30c2,sc_b1a_30c3]; decide +kernel
private theorem sc_b1a_30_prf : certifies 23 (slab (333/64) (833/160)) sc_b1a_30w sc_b1a_30r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_30 : Covers1a (333/64) (833/160) := leaf1a sc_b1a_30 sc_b1a_30_valid sc_b1a_30w (BinaryRowFive.checked_as _ _ sc_b1a_30_val sc_b1a_30_prf)
private theorem sc_b1a_31_src : varsKerDExact 1048575 3566721903 210=600124722912092 ∧ gMoment 1048575 3566721903 210=721253023300753370 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_cof : varsKerDExact 1048575 3561259482 209=595567504071161 ∧ gMoment 1048575 3561259482 209=714550439531131028 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_31_qL : B6402ProfileSecant.vquotLbQ 3566721903 1 1200 210 (833/160) = (39136323789352693945253/25940709114642432000000) := by
  change ((varsKerDExact 1048575 3566721903 210:ℚ)-varsKerDUpperQ 1048575 ((3566721903:ℚ)-(833/160)*1048575) 209) / _ = _
  rw [sc_b1a_31_src.1, show ((3566721903:ℚ)-(833/160)*1048575)=(((113960408301:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 113960408301 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 113960408301 32=5115890876845911256083547 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_31_qR : B6402ProfileSecant.vquotLbQ 3566721903 1 1200 210 (1667/320) = (156584126613617605154957/103762836458569728000000) := by
  change ((varsKerDExact 1048575 3566721903 210:ℚ)-varsKerDUpperQ 1048575 ((3566721903:ℚ)-(1667/320)*1048575) 209) / _ = _
  rw [sc_b1a_31_src.1, show ((3566721903:ℚ)-(1667/320)*1048575)=(((227920606887:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227920606887 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227920606887 64=20463524675927438194960243 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_31 : Ticket := ⟨⟨3566721903,5462421,1200,210,0,0,1,2215745846,(833/160),(1667/320)⟩,172,4493629773,4285,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_31_valid : soundScalarTicket 20972 sc_b1a_31=true := by decide +kernel
private theorem sc_b1a_31_slope : B6402EndpointBudget.slope sc_b1a_31.plan=(185162988850723/1546188226560000) := by
  change (B6402ProfileSecant.vquotLbQ 3566721903 1 1200 210 (1667/320)-B6402ProfileSecant.vquotLbQ 3566721903 1 1200 210 (833/160))/(_-_)=_
  rw [sc_b1a_31_qR,sc_b1a_31_qL]; decide +kernel
private def sc_b1a_31w : Weights := [(0,(5945174171671/1000000)),(1,(594517417167/200000)),(4,(4458880628753/1000000)),(5,(743146771459/500000)),(6,(1604520928692463/480000)),(8,(136374961816712339809021/515396075520000))]
private def sc_b1a_31r : Row := ⟨[(0,(184632248248457/57600)),(1,(801547043445631/240000)),(2,(1604520928692463/480000)),(3,(1157161931992151/360000)),(22,(-136757976380986165646077/515396075520000))],(33920110095503095218534240448079/17293806076428288000000)⟩
private theorem sc_b1a_31c0 : weightedCost sc_b1a_31.plan sc_b1a_31.d 0 2215744796 5=4615806206211425 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744796+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_31_l0.1,sc_b1a_31_l1.1,sc_b1a_31_l0.2,sc_b1a_31_l1.2]; decide +kernel
private theorem sc_b1a_31c1 : weightedCost sc_b1a_31.plan sc_b1a_31.d 1 2215744796 5=4809282260673786 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744796+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_31_l2.1,sc_b1a_31_l3.1,sc_b1a_31_l2.2,sc_b1a_31_l3.2]; decide +kernel
private theorem sc_b1a_31c2 : weightedCost sc_b1a_31.plan sc_b1a_31.d 2 2215744796 5=4813562786077389 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744796+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_31_l4.1,sc_b1a_31_l5.1,sc_b1a_31_l4.2,sc_b1a_31_l5.2]; decide +kernel
private theorem sc_b1a_31c3 : weightedCost sc_b1a_31.plan sc_b1a_31.d 3 2215744796 5=4628647727968604 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744796+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_31_l6.1,sc_b1a_31_l7.1,sc_b1a_31_l6.2,sc_b1a_31_l7.2]; decide +kernel
private theorem sc_b1a_31T : (sc_b1a_31.plan.cap:ℚ)-sc_b1a_31.plan.s*5=2215744796 := by decide +kernel
private theorem sc_b1a_31bound : B6402EndpointBudget.rhs sc_b1a_31.plan 5=(33920110095503095218534240448079/17293806076428288000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_31T]
  change (B6402ProfileSecant.vquotLbQ 3566721903 1 1200 210 (833/160)-B6402EndpointBudget.slope sc_b1a_31.plan*(833/160))*(2215744796+1)+
    (5*(varsKerDExact 1048575 3561259482 209:ℚ)-1*((gMoment 1048575 3566721903 210:ℚ)-gMoment 1048575 3561259482 209))/_=_
  rw [sc_b1a_31_qL,sc_b1a_31_slope,sc_b1a_31_cof.1,sc_b1a_31_src.2,sc_b1a_31_cof.2]; decide +kernel
private theorem sc_b1a_31_val : target sc_b1a_31.plan sc_b1a_31.d 5=sc_b1a_31r := by
  unfold target; dsimp only
  rw [sc_b1a_31T,sc_b1a_31bound,sc_b1a_31_slope,sc_b1a_31c0,sc_b1a_31c1,sc_b1a_31c2,sc_b1a_31c3]; decide +kernel
private theorem sc_b1a_31_prf : certifies 23 (slab (833/160) (1667/320)) sc_b1a_31w sc_b1a_31r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_31 : Covers1a (833/160) (1667/320) := leaf1a sc_b1a_31 sc_b1a_31_valid sc_b1a_31w (BinaryRowFive.checked_as _ _ sc_b1a_31_val sc_b1a_31_prf)
private theorem sc_b1a_32_src : varsKerDExact 1048575 3566158259 210=599929123181780 ∧ gMoment 1048575 3566158259 210=720910278941954080 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_cof : varsKerDExact 1048575 3560692561 209=595371992239637 ∧ gMoment 1048575 3560692561 209=714208424256877914 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_32_qL : B6402ProfileSecant.vquotLbQ 3566158259 1 1200 210 (1667/320) = (156542253551874646658701/103762836458569728000000) := by
  change ((varsKerDExact 1048575 3566158259 210:ℚ)-varsKerDUpperQ 1048575 ((3566158259:ℚ)-(1667/320)*1048575) 209) / _ = _
  rw [sc_b1a_32_src.1, show ((3566158259:ℚ)-(1667/320)*1048575)=(((227884533671:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227884533671 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227884533671 64=20456845799840221437309299 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_32_qR : B6402ProfileSecant.vquotLbQ 3566158259 1 1200 210 (417/80) = (9786317414479795691461/6485177278660608000000) := by
  change ((varsKerDExact 1048575 3566158259 210:ℚ)-varsKerDUpperQ 1048575 ((3566158259:ℚ)-(417/80)*1048575) 209) / _ = _
  rw [sc_b1a_32_src.1, show ((3566158259:ℚ)-(417/80)*1048575)=(((56971080989:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 56971080989 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 56971080989 16=1278550435922526209556539 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_32 : Ticket := ⟨⟨3566158259,5465698,1200,210,0,0,1,2215745834,(1667/320),(417/80)⟩,172,4493754299,4285,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_32_valid : soundScalarTicket 20972 sc_b1a_32=true := by decide +kernel
private theorem sc_b1a_32_slope : B6402EndpointBudget.slope sc_b1a_32.plan=(12342172250303/103079215104000) := by
  change (B6402ProfileSecant.vquotLbQ 3566158259 1 1200 210 (417/80)-B6402ProfileSecant.vquotLbQ 3566158259 1 1200 210 (1667/320))/(_-_)=_
  rw [sc_b1a_32_qR,sc_b1a_32_qL]; decide +kernel
private def sc_b1a_32w : Weights := [(0,(5945174139471/1000000)),(1,(594517413947/200000)),(4,(4458880604603/1000000)),(5,(371573383717/250000)),(6,(534840306667573/160000)),(8,(45450834811234525329273/171798691840000))]
private def sc_b1a_32r : Row := ⟨[(0,(923161236242641/288000)),(1,(801547039104623/240000)),(2,(534840306667573/160000)),(3,(144645240715651/45000)),(22,(-1823140253278705794657/6871947673600))],(1130285731274981977086959239717/576460202547609600000)⟩
private theorem sc_b1a_32c0 : weightedCost sc_b1a_32.plan sc_b1a_32.d 0 2215744784 5=4615806181213205 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744784+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_32_l0.1,sc_b1a_32_l1.1,sc_b1a_32_l0.2,sc_b1a_32_l1.2]; decide +kernel
private theorem sc_b1a_32c1 : weightedCost sc_b1a_32.plan sc_b1a_32.d 1 2215744784 5=4809282234627738 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744784+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_32_l2.1,sc_b1a_32_l3.1,sc_b1a_32_l2.2,sc_b1a_32_l3.2]; decide +kernel
private theorem sc_b1a_32c2 : weightedCost sc_b1a_32.plan sc_b1a_32.d 2 2215744784 5=4813562760008157 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744784+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_32_l4.1,sc_b1a_32_l5.1,sc_b1a_32_l4.2,sc_b1a_32_l5.2]; decide +kernel
private theorem sc_b1a_32c3 : weightedCost sc_b1a_32.plan sc_b1a_32.d 3 2215744784 5=4628647702900832 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744784+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_32_l6.1,sc_b1a_32_l7.1,sc_b1a_32_l6.2,sc_b1a_32_l7.2]; decide +kernel
private theorem sc_b1a_32T : (sc_b1a_32.plan.cap:ℚ)-sc_b1a_32.plan.s*5=2215744784 := by decide +kernel
private theorem sc_b1a_32bound : B6402EndpointBudget.rhs sc_b1a_32.plan 5=(1130285731274981977086959239717/576460202547609600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_32T]
  change (B6402ProfileSecant.vquotLbQ 3566158259 1 1200 210 (1667/320)-B6402EndpointBudget.slope sc_b1a_32.plan*(1667/320))*(2215744784+1)+
    (5*(varsKerDExact 1048575 3560692561 209:ℚ)-1*((gMoment 1048575 3566158259 210:ℚ)-gMoment 1048575 3560692561 209))/_=_
  rw [sc_b1a_32_qL,sc_b1a_32_slope,sc_b1a_32_cof.1,sc_b1a_32_src.2,sc_b1a_32_cof.2]; decide +kernel
private theorem sc_b1a_32_val : target sc_b1a_32.plan sc_b1a_32.d 5=sc_b1a_32r := by
  unfold target; dsimp only
  rw [sc_b1a_32T,sc_b1a_32bound,sc_b1a_32_slope,sc_b1a_32c0,sc_b1a_32c1,sc_b1a_32c2,sc_b1a_32c3]; decide +kernel
private theorem sc_b1a_32_prf : certifies 23 (slab (1667/320) (417/80)) sc_b1a_32w sc_b1a_32r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_32 : Covers1a (1667/320) (417/80) := leaf1a sc_b1a_32 sc_b1a_32_valid sc_b1a_32w (BinaryRowFive.checked_as _ _ sc_b1a_32_val sc_b1a_32_prf)
private theorem sc_b1a_33_src : varsKerDExact 1048575 3565594787 210=599733637559084 ∧ gMoment 1048575 3565594787 210=720567824252926720 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_cof : varsKerDExact 1048575 3560125813 209=595176571295009 ∧ gMoment 1048575 3560125813 209=713866619389900158 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_33_qL : B6402ProfileSecant.vquotLbQ 3565594787 1 1200 210 (417/80) = (177886354384799542243/117912314157465600000) := by
  change ((varsKerDExact 1048575 3565594787 210:ℚ)-varsKerDUpperQ 1048575 ((3565594787:ℚ)-(417/80)*1048575) 209) / _ = _
  rw [sc_b1a_33_src.1, show ((3565594787:ℚ)-(417/80)*1048575)=(((56962065437:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 56962065437 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 56962065437 16=1278133202068037828031035 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_33_qR : B6402ProfileSecant.vquotLbQ 3565594787 1 1200 210 (1669/320) = (2846887464799190825611/1886597026519449600000) := by
  change ((varsKerDExact 1048575 3565594787 210:ℚ)-varsKerDUpperQ 1048575 ((3565594787:ℚ)-(1669/320)*1048575) 209) / _ = _
  rw [sc_b1a_33_src.1, show ((3565594787:ℚ)-(1669/320)*1048575)=(((227848052033:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227848052033 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227848052033 64=20450092414383273350261795 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_33 : Ticket := ⟨⟨3565594787,5468974,1200,210,0,0,1,2215745834,(417/80),(1669/320)⟩,172,4493878787,4285,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_33_valid : soundScalarTicket 20972 sc_b1a_33=true := by decide +kernel
private theorem sc_b1a_33_slope : B6402EndpointBudget.slope sc_b1a_33.plan=(61700729294357/515396075520000) := by
  change (B6402ProfileSecant.vquotLbQ 3565594787 1 1200 210 (1669/320)-B6402ProfileSecant.vquotLbQ 3565594787 1 1200 210 (417/80))/(_-_)=_
  rw [sc_b1a_33_qR,sc_b1a_33_qL]; decide +kernel
private def sc_b1a_33w : Weights := [(0,(5945174139471/1000000)),(1,(594517413947/200000)),(4,(4458880604603/1000000)),(5,(371573383717/250000)),(6,(534840306667573/160000)),(8,(45443351534156298022263/171798691840000))]
private def sc_b1a_33r : Row := ⟨[(0,(923161236242641/288000)),(1,(801547039104623/240000)),(2,(534840306667573/160000)),(3,(144645240715651/45000)),(22,(-9114204610977883511883/34359738368000))],(4108766726852096883675736193/2096218918354944000)⟩
private theorem sc_b1a_33c0 : weightedCost sc_b1a_33.plan sc_b1a_33.d 0 2215744784 5=4615806181213205 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744784+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_33_l0.1,sc_b1a_33_l1.1,sc_b1a_33_l0.2,sc_b1a_33_l1.2]; decide +kernel
private theorem sc_b1a_33c1 : weightedCost sc_b1a_33.plan sc_b1a_33.d 1 2215744784 5=4809282234627738 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744784+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_33_l2.1,sc_b1a_33_l3.1,sc_b1a_33_l2.2,sc_b1a_33_l3.2]; decide +kernel
private theorem sc_b1a_33c2 : weightedCost sc_b1a_33.plan sc_b1a_33.d 2 2215744784 5=4813562760008157 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744784+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_33_l4.1,sc_b1a_33_l5.1,sc_b1a_33_l4.2,sc_b1a_33_l5.2]; decide +kernel
private theorem sc_b1a_33c3 : weightedCost sc_b1a_33.plan sc_b1a_33.d 3 2215744784 5=4628647702900832 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744784+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_33_l6.1,sc_b1a_33_l7.1,sc_b1a_33_l6.2,sc_b1a_33_l7.2]; decide +kernel
private theorem sc_b1a_33T : (sc_b1a_33.plan.cap:ℚ)-sc_b1a_33.plan.s*5=2215744784 := by decide +kernel
private theorem sc_b1a_33bound : B6402EndpointBudget.rhs sc_b1a_33.plan 5=(4108766726852096883675736193/2096218918354944000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_33T]
  change (B6402ProfileSecant.vquotLbQ 3565594787 1 1200 210 (417/80)-B6402EndpointBudget.slope sc_b1a_33.plan*(417/80))*(2215744784+1)+
    (5*(varsKerDExact 1048575 3560125813 209:ℚ)-1*((gMoment 1048575 3565594787 210:ℚ)-gMoment 1048575 3560125813 209))/_=_
  rw [sc_b1a_33_qL,sc_b1a_33_slope,sc_b1a_33_cof.1,sc_b1a_33_src.2,sc_b1a_33_cof.2]; decide +kernel
private theorem sc_b1a_33_val : target sc_b1a_33.plan sc_b1a_33.d 5=sc_b1a_33r := by
  unfold target; dsimp only
  rw [sc_b1a_33T,sc_b1a_33bound,sc_b1a_33_slope,sc_b1a_33c0,sc_b1a_33c1,sc_b1a_33c2,sc_b1a_33c3]; decide +kernel
private theorem sc_b1a_33_prf : certifies 23 (slab (417/80) (1669/320)) sc_b1a_33w sc_b1a_33r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_33 : Covers1a (417/80) (1669/320) := leaf1a sc_b1a_33 sc_b1a_33_valid sc_b1a_33w (BinaryRowFive.checked_as _ _ sc_b1a_33_val sc_b1a_33_prf)
private theorem sc_b1a_34_src : varsKerDExact 1048575 5347546715 315=2021530933124291 ∧ gMoment 1048575 5347546715 315=3643211300667020222 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_cof : varsKerDExact 1048575 5342074464 314=2011275017263982 ∧ gMoment 1048575 5342074464 314=3620583059340995419 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_34_qL : B6402ProfileSecant.vquotLbQ 5347546715 1 1800 315 (1669/320) = (352302059638551522711947/233466382031781888000000) := by
  change ((varsKerDExact 1048575 5347546715 315:ℚ)-varsKerDUpperQ 1048575 ((5347546715:ℚ)-(1669/320)*1048575) 314) / _ = _
  rw [sc_b1a_34_src.1, show ((5347546715:ℚ)-(1669/320)*1048575)=(((341892975425:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 341892975425 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 341892975425 64=69106905663805375446017653 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_34_qR : B6402ProfileSecant.vquotLbQ 5347546715 1 1800 315 (167/32) = (88097372990496350409563/58366595507945472000000) := by
  change ((varsKerDExact 1048575 5347546715 315:ℚ)-varsKerDUpperQ 1048575 ((5347546715:ℚ)-(167/32)*1048575) 314) / _ = _
  rw [sc_b1a_34_src.1, show ((5347546715:ℚ)-(167/32)*1048575)=(((170946382855:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 170946382855 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 170946382855 32=17276704557870485391772837 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_34 : Ticket := ⟨⟨5347546715,5472251,1800,315,0,0,1,1909891696,(1669/320),(167/32)⟩,258,6741004970,6428,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_34_valid : soundScalarTicket 20972 sc_b1a_34=true := by decide +kernel
private theorem sc_b1a_34_slope : B6402EndpointBudget.slope sc_b1a_34.plan=(138970068003209/1159641169920000) := by
  change (B6402ProfileSecant.vquotLbQ 5347546715 1 1800 315 (167/32)-B6402ProfileSecant.vquotLbQ 5347546715 1 1800 315 (1669/320))/(_-_)=_
  rw [sc_b1a_34_qR,sc_b1a_34_qL]; decide +kernel
private def sc_b1a_34w : Weights := [(0,(6462361443861/1000000)),(1,(3231180721931/1000000)),(2,(1/1000000)),(4,(302923192681/62500)),(5,(323118072193/200000)),(6,(14590111025164691/5062500)),(8,(132240404239101757775309/579820584960000))]
private def sc_b1a_34r : Row := ⟨[(0,(1118738859483343/405000)),(1,(9327202030566343/3240000)),(2,(9337671056105399/3240000)),(3,(4490658884495237/1620000)),(22,(-132708780066498566700749/579820584960000))],(98539484819120273790789258941311/58366595507945472000000)⟩
private theorem sc_b1a_34c0 : weightedCost sc_b1a_34.plan sc_b1a_34.d 0 1909890121 5=8949910875866744 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909890121+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_34_l0.1,sc_b1a_34_l1.1,sc_b1a_34_l0.2,sc_b1a_34_l1.2]; decide +kernel
private theorem sc_b1a_34c1 : weightedCost sc_b1a_34.plan sc_b1a_34.d 1 1909890121 5=9327202030566343 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909890121+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_34_l2.1,sc_b1a_34_l3.1,sc_b1a_34_l2.2,sc_b1a_34_l3.2]; decide +kernel
private theorem sc_b1a_34c2 : weightedCost sc_b1a_34.plan sc_b1a_34.d 2 1909890121 5=9337671056105399 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909890121+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_34_l4.1,sc_b1a_34_l5.1,sc_b1a_34_l4.2,sc_b1a_34_l5.2]; decide +kernel
private theorem sc_b1a_34c3 : weightedCost sc_b1a_34.plan sc_b1a_34.d 3 1909890121 5=8981317768990474 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909890121+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_34_l6.1,sc_b1a_34_l7.1,sc_b1a_34_l6.2,sc_b1a_34_l7.2]; decide +kernel
private theorem sc_b1a_34T : (sc_b1a_34.plan.cap:ℚ)-sc_b1a_34.plan.s*5=1909890121 := by decide +kernel
private theorem sc_b1a_34bound : B6402EndpointBudget.rhs sc_b1a_34.plan 5=(98539484819120273790789258941311/58366595507945472000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_34T]
  change (B6402ProfileSecant.vquotLbQ 5347546715 1 1800 315 (1669/320)-B6402EndpointBudget.slope sc_b1a_34.plan*(1669/320))*(1909890121+1)+
    (5*(varsKerDExact 1048575 5342074464 314:ℚ)-1*((gMoment 1048575 5347546715 315:ℚ)-gMoment 1048575 5342074464 314))/_=_
  rw [sc_b1a_34_qL,sc_b1a_34_slope,sc_b1a_34_cof.1,sc_b1a_34_src.2,sc_b1a_34_cof.2]; decide +kernel
private theorem sc_b1a_34_val : target sc_b1a_34.plan sc_b1a_34.d 5=sc_b1a_34r := by
  unfold target; dsimp only
  rw [sc_b1a_34T,sc_b1a_34bound,sc_b1a_34_slope,sc_b1a_34c0,sc_b1a_34c1,sc_b1a_34c2,sc_b1a_34c3]; decide +kernel
private theorem sc_b1a_34_prf : certifies 23 (slab (1669/320) (167/32)) sc_b1a_34w sc_b1a_34r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_34 : Covers1a (1669/320) (167/32) := leaf1a sc_b1a_34 sc_b1a_34_valid sc_b1a_34w (BinaryRowFive.checked_as _ _ sc_b1a_34_val sc_b1a_34_prf)
private theorem sc_b1a_35_src : varsKerDExact 1048575 5346701249 315=2020871707220237 ∧ gMoment 1048575 5346701249 315=3641479325606287754 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_cof : varsKerDExact 1048575 5341225721 314=2010615968262842 ∧ gMoment 1048575 5341225721 314=3618853442128301702 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_35_qL : B6402ProfileSecant.vquotLbQ 5346701249 1 1800 315 (167/32) = (88073943241935984811739/58366595507945472000000) := by
  change ((varsKerDExact 1048575 5346701249 315:ℚ)-varsKerDUpperQ 1048575 ((5346701249:ℚ)-(167/32)*1048575) 314) / _ = _
  rw [sc_b1a_35_src.1, show ((5346701249:ℚ)-(167/32)*1048575)=(((170919327943:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 170919327943 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 170919327943 32=17271065285622248435745061 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_35_qR : B6402ProfileSecant.vquotLbQ 5346701249 1 1800 315 (1671/320) = (352383190960517189470931/233466382031781888000000) := by
  change ((varsKerDExact 1048575 5346701249 315:ℚ)-varsKerDUpperQ 1048575 ((5346701249:ℚ)-(1671/320)*1048575) 314) / _ = _
  rw [sc_b1a_35_src.1, show ((5346701249:ℚ)-(1671/320)*1048575)=(((341838446171:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 341838446171 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 341838446171 64=69084173724496220492756269 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_35 : Ticket := ⟨⟨5346701249,5475528,1800,315,0,0,1,1909891684,(167/32),(1671/320)⟩,258,6741191759,6428,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_35_valid : soundScalarTicket 20972 sc_b1a_35=true := by decide +kernel
private theorem sc_b1a_35_slope : B6402EndpointBudget.slope sc_b1a_35.plan=(27789458001971/231928233984000) := by
  change (B6402ProfileSecant.vquotLbQ 5346701249 1 1800 315 (1671/320)-B6402ProfileSecant.vquotLbQ 5346701249 1 1800 315 (167/32))/(_-_)=_
  rw [sc_b1a_35_qR,sc_b1a_35_qL]; decide +kernel
private def sc_b1a_35w : Weights := [(0,(1292472280651/200000)),(1,(3231180701627/1000000)),(4,(4846771052441/1000000)),(5,(807795175407/500000)),(6,(9337670997436007/3240000)),(8,(132218651676108001164001/579820584960000))]
private def sc_b1a_35r : Row := ⟨[(0,(89499108196337/32400)),(1,(1865440394392547/648000)),(2,(9337670997436007/3240000)),(3,(4490658856280039/1620000)),(22,(-5307481100022477340681/23192823398400))],(19701232583290945506668387279123/11673319101589094400000)⟩
private theorem sc_b1a_35c0 : weightedCost sc_b1a_35.plan sc_b1a_35.d 0 1909890109 5=8949910819633700 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909890109+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_35_l0.1,sc_b1a_35_l1.1,sc_b1a_35_l0.2,sc_b1a_35_l1.2]; decide +kernel
private theorem sc_b1a_35c1 : weightedCost sc_b1a_35.plan sc_b1a_35.d 1 1909890109 5=9327201971962735 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909890109+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_35_l2.1,sc_b1a_35_l3.1,sc_b1a_35_l2.2,sc_b1a_35_l3.2]; decide +kernel
private theorem sc_b1a_35c2 : weightedCost sc_b1a_35.plan sc_b1a_35.d 2 1909890109 5=9337670997436007 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909890109+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_35_l4.1,sc_b1a_35_l5.1,sc_b1a_35_l4.2,sc_b1a_35_l5.2]; decide +kernel
private theorem sc_b1a_35c3 : weightedCost sc_b1a_35.plan sc_b1a_35.d 3 1909890109 5=8981317712560078 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909890109+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_35_l6.1,sc_b1a_35_l7.1,sc_b1a_35_l6.2,sc_b1a_35_l7.2]; decide +kernel
private theorem sc_b1a_35T : (sc_b1a_35.plan.cap:ℚ)-sc_b1a_35.plan.s*5=1909890109 := by decide +kernel
private theorem sc_b1a_35bound : B6402EndpointBudget.rhs sc_b1a_35.plan 5=(19701232583290945506668387279123/11673319101589094400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_35T]
  change (B6402ProfileSecant.vquotLbQ 5346701249 1 1800 315 (167/32)-B6402EndpointBudget.slope sc_b1a_35.plan*(167/32))*(1909890109+1)+
    (5*(varsKerDExact 1048575 5341225721 314:ℚ)-1*((gMoment 1048575 5346701249 315:ℚ)-gMoment 1048575 5341225721 314))/_=_
  rw [sc_b1a_35_qL,sc_b1a_35_slope,sc_b1a_35_cof.1,sc_b1a_35_src.2,sc_b1a_35_cof.2]; decide +kernel
private theorem sc_b1a_35_val : target sc_b1a_35.plan sc_b1a_35.d 5=sc_b1a_35r := by
  unfold target; dsimp only
  rw [sc_b1a_35T,sc_b1a_35bound,sc_b1a_35_slope,sc_b1a_35c0,sc_b1a_35c1,sc_b1a_35c2,sc_b1a_35c3]; decide +kernel
private theorem sc_b1a_35_prf : certifies 23 (slab (167/32) (1671/320)) sc_b1a_35w sc_b1a_35r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_35 : Covers1a (167/32) (1671/320) := leaf1a sc_b1a_35 sc_b1a_35_valid sc_b1a_35w (BinaryRowFive.checked_as _ _ sc_b1a_35_val sc_b1a_35_prf)
private theorem sc_b1a_36_src : varsKerDExact 1048575 5939889823 350=2770735258351946 ∧ gMoment 1048575 5939889823 350=5546799192408104622 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_cof : varsKerDExact 1048575 5934411018 349=2758073206108555 ∧ gMoment 1048575 5934411018 349=5515760926526706795 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l0 : rankKerD 2576 350=2175657351 ∧ localMoment 2576 350=3995020992025 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l1 : rankKerD 2576 349=2169859524 ∧ localMoment 2576 349=3983617168125 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l2 : rankKerD 2288 350=1702255191 ∧ localMoment 2288 350=2799516308953 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l3 : rankKerD 2287 349=1696219447 ∧ localMoment 2287 349=2787865702778 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l4 : rankKerD 2000 350=1286996775 ∧ localMoment 2000 350=1870077398425 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l5 : rankKerD 1998 349=1280960549 ∧ localMoment 1998 349=1859149750177 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l6 : rankKerD 1712 350=929882103 ∧ localMoment 1712 350=1173213463897 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_l7 : rankKerD 1709 349=924082830 ∧ localMoment 1709 349=1163724988860 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_36_qL : B6402ProfileSecant.vquotLbQ 5939889823 1 2000 350 (1671/320) = (144985210265334859301119/96076700424601600000000) := by
  change ((varsKerDExact 1048575 5939889823 350:ℚ)-varsKerDUpperQ 1048575 ((5939889823:ℚ)-(1671/320)*1048575) 349) / _ = _
  rw [sc_b1a_36_src.1, show ((5939889823:ℚ)-(1671/320)*1048575)=(((379802514907:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 379802514907 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 379802514907 64=94766692141716801169194243 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_36_qR : B6402ProfileSecant.vquotLbQ 5939889823 1 2000 350 (209/40) = (2265956059015419104831/1501198444134400000000) := by
  change ((varsKerDExact 1048575 5939889823 350:ℚ)-varsKerDUpperQ 1048575 ((5939889823:ℚ)-(209/40)*1048575) 349) / _ = _
  rw [sc_b1a_36_src.1, show ((5939889823:ℚ)-(209/40)*1048575)=(((47475288149:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 47475288149 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 47475288149 8=1480727878268466332483907 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_36 : Ticket := ⟨⟨5939889823,5478805,2000,350,0,0,1,1728076022,(1671/320),(209/40)⟩,288,7490470673,7143,9449650,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_36_valid : soundScalarTicket 20972 sc_b1a_36=true := by decide +kernel
private theorem sc_b1a_36_slope : B6402EndpointBudget.slope sc_b1a_36.plan=(514662923281073/4294967296000000) := by
  change (B6402ProfileSecant.vquotLbQ 5939889823 1 2000 350 (209/40)-B6402ProfileSecant.vquotLbQ 5939889823 1 2000 350 (1671/320))/(_-_)=_
  rw [sc_b1a_36_qR,sc_b1a_36_qL]; decide +kernel
private def sc_b1a_36w : Weights := [(0,(415789231511/1000000)),(1,(41578923151/200000)),(4,(311841923633/1000000)),(5,(51973653939/500000)),(6,(2086208466753639/800000)),(8,(889152532057957459090129/4294967296000000))]
private def sc_b1a_36r : Row := ⟨[(0,(10019075123478491/4000000)),(1,(2607552688826293/1000000)),(2,(2086208466753639/800000)),(3,(5010784802671321/2000000)),(22,(-889375756988994999134929/4294967296000000))],(447121694939961735252536185839/292916769587200000000)⟩
private theorem sc_b1a_36c0 : weightedCost sc_b1a_36.plan sc_b1a_36.d 0 1728074272 5=10019075123478491 := by
  change ((rankKerD 2576 350:ℚ)-rankKerD 2576 349)*(1728074272+1)+5*(rankKerD 2576 349:ℚ)-1*((localMoment 2576 350:ℚ)-localMoment 2576 349)=_
  rw [sc_b1a_36_l0.1,sc_b1a_36_l1.1,sc_b1a_36_l0.2,sc_b1a_36_l1.2]; decide +kernel
private theorem sc_b1a_36c1 : weightedCost sc_b1a_36.plan sc_b1a_36.d 1 1728074272 5=10430210755305172 := by
  change ((rankKerD 2288 350:ℚ)-rankKerD 2287 349)*(1728074272+1)+5*(rankKerD 2287 349:ℚ)-1*((localMoment 2288 350:ℚ)-localMoment 2287 349)=_
  rw [sc_b1a_36_l2.1,sc_b1a_36_l3.1,sc_b1a_36_l2.2,sc_b1a_36_l3.2]; decide +kernel
private theorem sc_b1a_36c2 : weightedCost sc_b1a_36.plan sc_b1a_36.d 2 1728074272 5=10431042333768195 := by
  change ((rankKerD 2000 350:ℚ)-rankKerD 1998 349)*(1728074272+1)+5*(rankKerD 1998 349:ℚ)-1*((localMoment 2000 350:ℚ)-localMoment 1998 349)=_
  rw [sc_b1a_36_l4.1,sc_b1a_36_l5.1,sc_b1a_36_l4.2,sc_b1a_36_l5.2]; decide +kernel
private theorem sc_b1a_36c3 : weightedCost sc_b1a_36.plan sc_b1a_36.d 3 1728074272 5=10021569605342642 := by
  change ((rankKerD 1712 350:ℚ)-rankKerD 1709 349)*(1728074272+1)+5*(rankKerD 1709 349:ℚ)-1*((localMoment 1712 350:ℚ)-localMoment 1709 349)=_
  rw [sc_b1a_36_l6.1,sc_b1a_36_l7.1,sc_b1a_36_l6.2,sc_b1a_36_l7.2]; decide +kernel
private theorem sc_b1a_36T : (sc_b1a_36.plan.cap:ℚ)-sc_b1a_36.plan.s*5=1728074272 := by decide +kernel
private theorem sc_b1a_36bound : B6402EndpointBudget.rhs sc_b1a_36.plan 5=(447121694939961735252536185839/292916769587200000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_36T]
  change (B6402ProfileSecant.vquotLbQ 5939889823 1 2000 350 (1671/320)-B6402EndpointBudget.slope sc_b1a_36.plan*(1671/320))*(1728074272+1)+
    (5*(varsKerDExact 1048575 5934411018 349:ℚ)-1*((gMoment 1048575 5939889823 350:ℚ)-gMoment 1048575 5934411018 349))/_=_
  rw [sc_b1a_36_qL,sc_b1a_36_slope,sc_b1a_36_cof.1,sc_b1a_36_src.2,sc_b1a_36_cof.2]; decide +kernel
private theorem sc_b1a_36_val : target sc_b1a_36.plan sc_b1a_36.d 5=sc_b1a_36r := by
  unfold target; dsimp only
  rw [sc_b1a_36T,sc_b1a_36bound,sc_b1a_36_slope,sc_b1a_36c0,sc_b1a_36c1,sc_b1a_36c2,sc_b1a_36c3]; decide +kernel
private theorem sc_b1a_36_prf : certifies 23 (slab (1671/320) (209/40)) sc_b1a_36w sc_b1a_36r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_36 : Covers1a (1671/320) (209/40) := leaf1a sc_b1a_36 sc_b1a_36_valid sc_b1a_36w (BinaryRowFive.checked_as _ _ sc_b1a_36_val sc_b1a_36_prf)
private theorem sc_b1a_37_src : varsKerDExact 1048575 3563622119 210=599049471412220 ∧ gMoment 1048575 3563622119 210=719369641852908880 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_cof : varsKerDExact 1048575 3558141676 209=594492680343574 ∧ gMoment 1048575 3558141676 209=712670876423618099 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_37_qL : B6402ProfileSecant.vquotLbQ 3563622119 1 1200 210 (209/40) = (2446094582583248913109/1621294319665152000000) := by
  change ((varsKerDExact 1048575 3563622119 210:ℚ)-varsKerDUpperQ 1048575 ((3563622119:ℚ)-(209/40)*1048575) 209) / _ = _
  rw [sc_b1a_37_src.1, show ((3563622119:ℚ)-(209/40)*1048575)=(((28465146517:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 28465146517 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 28465146517 8=319165834754283867374891 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_37_qR : B6402ProfileSecant.vquotLbQ 3563622119 1 1200 210 (669/128) = (626277805900649082506629/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3563622119 210:ℚ)-varsKerDUpperQ 1048575 ((3563622119:ℚ)-(669/128)*1048575) 209) / _ = _
  rw [sc_b1a_37_src.1, show ((3563622119:ℚ)-(669/128)*1048575)=(((455442134557:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455442134557 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455442134557 128=81706376104337332687221371 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_37 : Ticket := ⟨⟨3563622119,5480443,1200,210,0,0,1,2215745779,(209/40),(669/128)⟩,172,4494314609,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_37_valid : soundScalarTicket 20972 sc_b1a_37=true := by decide +kernel
private theorem sc_b1a_37_slope : B6402EndpointBudget.slope sc_b1a_37.plan=(24666097429801/206158430208000) := by
  change (B6402ProfileSecant.vquotLbQ 3563622119 1 1200 210 (669/128)-B6402ProfileSecant.vquotLbQ 3563622119 1 1200 210 (209/40))/(_-_)=_
  rw [sc_b1a_37_qR,sc_b1a_37_qL]; decide +kernel
private def sc_b1a_37w : Weights := [(0,(371573374493/62500)),(1,(371573374493/125000)),(4,(1114720123479/250000)),(5,(371573374493/250000)),(6,(60169533006552217/18000000)),(8,(136251423921678935869001/515396075520000))]
private def sc_b1a_37r : Row := ⟨[(0,(461580606663803/144000)),(1,(2404641057625009/720000)),(2,(4813562640524177/1440000)),(3,(4628647588006877/1440000)),(22,(-5465377538974811069873/20615843020800))],(5078622563251166254061344318547/2594070911464243200000)⟩
private theorem sc_b1a_37c0 : weightedCost sc_b1a_37.plan sc_b1a_37.d 0 2215744729 5=4615806066638030 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744729+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_37_l0.1,sc_b1a_37_l1.1,sc_b1a_37_l0.2,sc_b1a_37_l1.2]; decide +kernel
private theorem sc_b1a_37c1 : weightedCost sc_b1a_37.plan sc_b1a_37.d 1 2215744729 5=4809282115250018 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744729+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_37_l2.1,sc_b1a_37_l3.1,sc_b1a_37_l2.2,sc_b1a_37_l3.2]; decide +kernel
private theorem sc_b1a_37c2 : weightedCost sc_b1a_37.plan sc_b1a_37.d 2 2215744729 5=4813562640524177 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744729+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_37_l4.1,sc_b1a_37_l5.1,sc_b1a_37_l4.2,sc_b1a_37_l5.2]; decide +kernel
private theorem sc_b1a_37c3 : weightedCost sc_b1a_37.plan sc_b1a_37.d 3 2215744729 5=4628647588006877 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744729+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_37_l6.1,sc_b1a_37_l7.1,sc_b1a_37_l6.2,sc_b1a_37_l7.2]; decide +kernel
private theorem sc_b1a_37T : (sc_b1a_37.plan.cap:ℚ)-sc_b1a_37.plan.s*5=2215744729 := by decide +kernel
private theorem sc_b1a_37bound : B6402EndpointBudget.rhs sc_b1a_37.plan 5=(5078622563251166254061344318547/2594070911464243200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_37T]
  change (B6402ProfileSecant.vquotLbQ 3563622119 1 1200 210 (209/40)-B6402EndpointBudget.slope sc_b1a_37.plan*(209/40))*(2215744729+1)+
    (5*(varsKerDExact 1048575 3558141676 209:ℚ)-1*((gMoment 1048575 3563622119 210:ℚ)-gMoment 1048575 3558141676 209))/_=_
  rw [sc_b1a_37_qL,sc_b1a_37_slope,sc_b1a_37_cof.1,sc_b1a_37_src.2,sc_b1a_37_cof.2]; decide +kernel
private theorem sc_b1a_37_val : target sc_b1a_37.plan sc_b1a_37.d 5=sc_b1a_37r := by
  unfold target; dsimp only
  rw [sc_b1a_37T,sc_b1a_37bound,sc_b1a_37_slope,sc_b1a_37c0,sc_b1a_37c1,sc_b1a_37c2,sc_b1a_37c3]; decide +kernel
private theorem sc_b1a_37_prf : certifies 23 (slab (209/40) (669/128)) sc_b1a_37w sc_b1a_37r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_37 : Covers1a (209/40) (669/128) := leaf1a sc_b1a_37 sc_b1a_37_valid sc_b1a_37w (BinaryRowFive.checked_as _ _ sc_b1a_37_val sc_b1a_37_prf)
private theorem sc_b1a_38_src : varsKerDExact 1048575 3563340211 210=598951728270460 ∧ gMoment 1048575 3563340211 210=719198511705952100 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_cof : varsKerDExact 1048575 3557858129 209=594394969621205 ∧ gMoment 1048575 3557858129 209=712500071296532140 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_38_qL : B6402ProfileSecant.vquotLbQ 3563340211 1 1200 210 (669/128) = (125238881926767223098241/83010269166855782400000) := by
  change ((varsKerDExact 1048575 3563340211 210:ℚ)-varsKerDUpperQ 1048575 ((3563340211:ℚ)-(669/128)*1048575) 209) / _ = _
  rw [sc_b1a_38_src.1, show ((3563340211:ℚ)-(669/128)*1048575)=(((455406050333:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455406050333 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455406050333 128=81693025798302974990812795 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_38_qR : B6402ProfileSecant.vquotLbQ 3563340211 1 1200 210 (1673/320) = (6262719960148341724733/4150513458342789120000) := by
  change ((varsKerDExact 1048575 3563340211 210:ℚ)-varsKerDUpperQ 1048575 ((3563340211:ℚ)-(1673/320)*1048575) 209) / _ = _
  rw [sc_b1a_38_src.1, show ((3563340211:ℚ)-(1673/320)*1048575)=(((227702920309:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227702920309 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227702920309 64=20423237052980494233457675 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_38 : Ticket := ⟨⟨3563340211,5482082,1200,210,0,0,1,2215745779,(669/128),(1673/320)⟩,172,4494376891,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_38_valid : soundScalarTicket 20972 sc_b1a_38=true := by decide +kernel
private theorem sc_b1a_38_slope : B6402EndpointBudget.slope sc_b1a_38.plan=(369961047126133/3092376453120000) := by
  change (B6402ProfileSecant.vquotLbQ 3563340211 1 1200 210 (1673/320)-B6402ProfileSecant.vquotLbQ 3563340211 1 1200 210 (669/128))/(_-_)=_
  rw [sc_b1a_38_qR,sc_b1a_38_qL]; decide +kernel
private def sc_b1a_38w : Weights := [(0,(371573374493/62500)),(1,(371573374493/125000)),(4,(1114720123479/250000)),(5,(371573374493/250000)),(6,(60169533006552217/18000000)),(8,(408720576579431397381073/1546188226560000))]
private def sc_b1a_38r : Row := ⟨[(0,(461580606663803/144000)),(1,(2404641057625009/720000)),(2,(4813562640524177/1440000)),(3,(4628647588006877/1440000)),(22,(-81973924047501084002909/309237645312000))],(8124420993803496165717221916799/4150513458342789120000)⟩
private theorem sc_b1a_38c0 : weightedCost sc_b1a_38.plan sc_b1a_38.d 0 2215744729 5=4615806066638030 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744729+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_38_l0.1,sc_b1a_38_l1.1,sc_b1a_38_l0.2,sc_b1a_38_l1.2]; decide +kernel
private theorem sc_b1a_38c1 : weightedCost sc_b1a_38.plan sc_b1a_38.d 1 2215744729 5=4809282115250018 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744729+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_38_l2.1,sc_b1a_38_l3.1,sc_b1a_38_l2.2,sc_b1a_38_l3.2]; decide +kernel
private theorem sc_b1a_38c2 : weightedCost sc_b1a_38.plan sc_b1a_38.d 2 2215744729 5=4813562640524177 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744729+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_38_l4.1,sc_b1a_38_l5.1,sc_b1a_38_l4.2,sc_b1a_38_l5.2]; decide +kernel
private theorem sc_b1a_38c3 : weightedCost sc_b1a_38.plan sc_b1a_38.d 3 2215744729 5=4628647588006877 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744729+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_38_l6.1,sc_b1a_38_l7.1,sc_b1a_38_l6.2,sc_b1a_38_l7.2]; decide +kernel
private theorem sc_b1a_38T : (sc_b1a_38.plan.cap:ℚ)-sc_b1a_38.plan.s*5=2215744729 := by decide +kernel
private theorem sc_b1a_38bound : B6402EndpointBudget.rhs sc_b1a_38.plan 5=(8124420993803496165717221916799/4150513458342789120000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_38T]
  change (B6402ProfileSecant.vquotLbQ 3563340211 1 1200 210 (669/128)-B6402EndpointBudget.slope sc_b1a_38.plan*(669/128))*(2215744729+1)+
    (5*(varsKerDExact 1048575 3557858129 209:ℚ)-1*((gMoment 1048575 3563340211 210:ℚ)-gMoment 1048575 3557858129 209))/_=_
  rw [sc_b1a_38_qL,sc_b1a_38_slope,sc_b1a_38_cof.1,sc_b1a_38_src.2,sc_b1a_38_cof.2]; decide +kernel
private theorem sc_b1a_38_val : target sc_b1a_38.plan sc_b1a_38.d 5=sc_b1a_38r := by
  unfold target; dsimp only
  rw [sc_b1a_38T,sc_b1a_38bound,sc_b1a_38_slope,sc_b1a_38c0,sc_b1a_38c1,sc_b1a_38c2,sc_b1a_38c3]; decide +kernel
private theorem sc_b1a_38_prf : certifies 23 (slab (669/128) (1673/320)) sc_b1a_38w sc_b1a_38r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_38 : Covers1a (669/128) (1673/320) := leaf1a sc_b1a_38 sc_b1a_38_valid sc_b1a_38w (BinaryRowFive.checked_as _ _ sc_b1a_38_val sc_b1a_38_prf)
private theorem sc_b1a_39_src : varsKerDExact 1048575 3563058475 210=598854044764540 ∧ gMoment 1048575 3563058475 210=719027485970311340 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_cof : varsKerDExact 1048575 3557574755 209=594297343727714 ∧ gMoment 1048575 3557574755 209=712329455928110824 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_39_qL : B6402ProfileSecant.vquotLbQ 3563058475 1 1200 210 (1673/320) = (156546888538881659004917/103762836458569728000000) := by
  change ((varsKerDExact 1048575 3563058475 210:ℚ)-varsKerDUpperQ 1048575 ((3563058475:ℚ)-(1673/320)*1048575) 209) / _ = _
  rw [sc_b1a_39_src.1, show ((3563058475:ℚ)-(1673/320)*1048575)=(((227684889205:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227684889205 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227684889205 64=20419901786939934060419083 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_39_qR : B6402ProfileSecant.vquotLbQ 3563058475 1 1200 210 (3347/640) = (626265134162054506831853/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3563058475 210:ℚ)-varsKerDUpperQ 1048575 ((3563058475:ℚ)-(3347/640)*1048575) 209) / _ = _
  rw [sc_b1a_39_src.1, show ((3563058475:ℚ)-(3347/640)*1048575)=(((455369568695:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455369568695 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455369568695 128=81679529567753208370864147 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_39 : Ticket := ⟨⟨3563058475,5483720,1200,210,0,0,1,2215745779,(1673/320),(3347/640)⟩,172,4494439135,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_39_valid : soundScalarTicket 20972 sc_b1a_39=true := by decide +kernel
private theorem sc_b1a_39_slope : B6402EndpointBudget.slope sc_b1a_39.plan=(369930651254659/3092376453120000) := by
  change (B6402ProfileSecant.vquotLbQ 3563058475 1 1200 210 (3347/640)-B6402ProfileSecant.vquotLbQ 3563058475 1 1200 210 (1673/320))/(_-_)=_
  rw [sc_b1a_39_qR,sc_b1a_39_qL]; decide +kernel
private def sc_b1a_39w : Weights := [(0,(371573374493/62500)),(1,(371573374493/125000)),(4,(1114720123479/250000)),(5,(371573374493/250000)),(6,(60169533006552217/18000000)),(8,(408686901833415260965063/1546188226560000))]
private def sc_b1a_39r : Row := ⟨[(0,(461580606663803/144000)),(1,(2404641057625009/720000)),(2,(4813562640524177/1440000)),(3,(4628647588006877/1440000)),(22,(-81967189098297856719707/309237645312000))],(40615112866691614468197372334097/20752567291713945600000)⟩
private theorem sc_b1a_39c0 : weightedCost sc_b1a_39.plan sc_b1a_39.d 0 2215744729 5=4615806066638030 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744729+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_39_l0.1,sc_b1a_39_l1.1,sc_b1a_39_l0.2,sc_b1a_39_l1.2]; decide +kernel
private theorem sc_b1a_39c1 : weightedCost sc_b1a_39.plan sc_b1a_39.d 1 2215744729 5=4809282115250018 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744729+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_39_l2.1,sc_b1a_39_l3.1,sc_b1a_39_l2.2,sc_b1a_39_l3.2]; decide +kernel
private theorem sc_b1a_39c2 : weightedCost sc_b1a_39.plan sc_b1a_39.d 2 2215744729 5=4813562640524177 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744729+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_39_l4.1,sc_b1a_39_l5.1,sc_b1a_39_l4.2,sc_b1a_39_l5.2]; decide +kernel
private theorem sc_b1a_39c3 : weightedCost sc_b1a_39.plan sc_b1a_39.d 3 2215744729 5=4628647588006877 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744729+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_39_l6.1,sc_b1a_39_l7.1,sc_b1a_39_l6.2,sc_b1a_39_l7.2]; decide +kernel
private theorem sc_b1a_39T : (sc_b1a_39.plan.cap:ℚ)-sc_b1a_39.plan.s*5=2215744729 := by decide +kernel
private theorem sc_b1a_39bound : B6402EndpointBudget.rhs sc_b1a_39.plan 5=(40615112866691614468197372334097/20752567291713945600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_39T]
  change (B6402ProfileSecant.vquotLbQ 3563058475 1 1200 210 (1673/320)-B6402EndpointBudget.slope sc_b1a_39.plan*(1673/320))*(2215744729+1)+
    (5*(varsKerDExact 1048575 3557574755 209:ℚ)-1*((gMoment 1048575 3563058475 210:ℚ)-gMoment 1048575 3557574755 209))/_=_
  rw [sc_b1a_39_qL,sc_b1a_39_slope,sc_b1a_39_cof.1,sc_b1a_39_src.2,sc_b1a_39_cof.2]; decide +kernel
private theorem sc_b1a_39_val : target sc_b1a_39.plan sc_b1a_39.d 5=sc_b1a_39r := by
  unfold target; dsimp only
  rw [sc_b1a_39T,sc_b1a_39bound,sc_b1a_39_slope,sc_b1a_39c0,sc_b1a_39c1,sc_b1a_39c2,sc_b1a_39c3]; decide +kernel
private theorem sc_b1a_39_prf : certifies 23 (slab (1673/320) (3347/640)) sc_b1a_39w sc_b1a_39r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_39 : Covers1a (1673/320) (3347/640) := leaf1a sc_b1a_39 sc_b1a_39_valid sc_b1a_39w (BinaryRowFive.checked_as _ _ sc_b1a_39_val sc_b1a_39_prf)
private theorem sc_b1a_40_src : varsKerDExact 1048575 3562776739 210=598756390904595 ∧ gMoment 1048575 3562776739 210=718856560971693630 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_cof : varsKerDExact 1048575 3557291381 209=594199722376523 ∧ gMoment 1048575 3557291381 209=712158855971713408 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_40_qL : B6402ProfileSecant.vquotLbQ 3562776739 1 1200 210 (3347/640) = (626183670668400433563629/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3562776739 210:ℚ)-varsKerDUpperQ 1048575 ((3562776739:ℚ)-(3347/640)*1048575) 209) / _ = _
  rw [sc_b1a_40_src.1, show ((3562776739:ℚ)-(3347/640)*1048575)=(((455333506487:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455333506487 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455333506487 128=81666189599733207115364371 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_40_qR : B6402ProfileSecant.vquotLbQ 3562776739 1 1200 210 (837/160) = (39141327768778632387869/25940709114642432000000) := by
  change ((varsKerDExact 1048575 3562776739 210:ℚ)-varsKerDUpperQ 1048575 ((3562776739:ℚ)-(837/160)*1048575) 209) / _ = _
  rw [sc_b1a_40_src.1, show ((3562776739:ℚ)-(837/160)*1048575)=(((113833324193:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 113833324193 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 113833324193 32=5104132001631321839420131 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_40 : Ticket := ⟨⟨3562776739,5485358,1200,210,0,0,1,2215745767,(3347/640),(837/160)⟩,172,4494501379,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_40_valid : soundScalarTicket 20972 sc_b1a_40=true := by decide +kernel
private theorem sc_b1a_40_slope : B6402EndpointBudget.slope sc_b1a_40.plan=(73980051076637/618475290624000) := by
  change (B6402ProfileSecant.vquotLbQ 3562776739 1 1200 210 (837/160)-B6402ProfileSecant.vquotLbQ 3562776739 1 1200 210 (3347/640))/(_-_)=_
  rw [sc_b1a_40_qR,sc_b1a_40_qL]; decide +kernel
private def sc_b1a_40w : Weights := [(0,(5945173959687/1000000)),(1,(2972586979843/1000000)),(4,(891776093953/200000)),(5,(743146744961/500000)),(6,(962712522890989/288000)),(8,(408653224874220993926743/1546188226560000))]
private def sc_b1a_40r : Row := ⟨[(0,(461580604163981/144000)),(1,(480928208920397/144000)),(2,(962712522890989/288000)),(3,(925729512587821/288000)),(22,(-81960453705214322976683/309237645312000))],(9229193457946066156193013225769/4716492566298624000000)⟩
private theorem sc_b1a_40c0 : weightedCost sc_b1a_40.plan sc_b1a_40.d 0 2215744717 5=4615806041639810 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744717+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_40_l0.1,sc_b1a_40_l1.1,sc_b1a_40_l0.2,sc_b1a_40_l1.2]; decide +kernel
private theorem sc_b1a_40c1 : weightedCost sc_b1a_40.plan sc_b1a_40.d 1 2215744717 5=4809282089203970 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744717+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_40_l2.1,sc_b1a_40_l3.1,sc_b1a_40_l2.2,sc_b1a_40_l3.2]; decide +kernel
private theorem sc_b1a_40c2 : weightedCost sc_b1a_40.plan sc_b1a_40.d 2 2215744717 5=4813562614454945 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744717+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_40_l4.1,sc_b1a_40_l5.1,sc_b1a_40_l4.2,sc_b1a_40_l5.2]; decide +kernel
private theorem sc_b1a_40c3 : weightedCost sc_b1a_40.plan sc_b1a_40.d 3 2215744717 5=4628647562939105 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744717+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_40_l6.1,sc_b1a_40_l7.1,sc_b1a_40_l6.2,sc_b1a_40_l7.2]; decide +kernel
private theorem sc_b1a_40T : (sc_b1a_40.plan.cap:ℚ)-sc_b1a_40.plan.s*5=2215744717 := by decide +kernel
private theorem sc_b1a_40bound : B6402EndpointBudget.rhs sc_b1a_40.plan 5=(9229193457946066156193013225769/4716492566298624000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_40T]
  change (B6402ProfileSecant.vquotLbQ 3562776739 1 1200 210 (3347/640)-B6402EndpointBudget.slope sc_b1a_40.plan*(3347/640))*(2215744717+1)+
    (5*(varsKerDExact 1048575 3557291381 209:ℚ)-1*((gMoment 1048575 3562776739 210:ℚ)-gMoment 1048575 3557291381 209))/_=_
  rw [sc_b1a_40_qL,sc_b1a_40_slope,sc_b1a_40_cof.1,sc_b1a_40_src.2,sc_b1a_40_cof.2]; decide +kernel
private theorem sc_b1a_40_val : target sc_b1a_40.plan sc_b1a_40.d 5=sc_b1a_40r := by
  unfold target; dsimp only
  rw [sc_b1a_40T,sc_b1a_40bound,sc_b1a_40_slope,sc_b1a_40c0,sc_b1a_40c1,sc_b1a_40c2,sc_b1a_40c3]; decide +kernel
private theorem sc_b1a_40_prf : certifies 23 (slab (3347/640) (837/160)) sc_b1a_40w sc_b1a_40r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_40 : Covers1a (3347/640) (837/160) := leaf1a sc_b1a_40 sc_b1a_40_valid sc_b1a_40w (BinaryRowFive.checked_as _ _ sc_b1a_40_val sc_b1a_40_prf)
private theorem sc_b1a_41_src : varsKerDExact 1048575 3562494831 210=598658677504129 ∧ gMoment 1048575 3562494831 210=718685531885653862 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_cof : varsKerDExact 1048575 3557007834 209=594102041428286 ∧ gMoment 1048575 3557007834 209=711988151865377516 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_41_qL : B6402ProfileSecant.vquotLbQ 3562494831 1 1200 210 (837/160) = (7827233056775397041977/5188141822928486400000) := by
  change ((varsKerDExact 1048575 3562494831 210:ℚ)-varsKerDUpperQ 1048575 ((3562494831:ℚ)-(837/160)*1048575) 209) / _ = _
  rw [sc_b1a_41_src.1, show ((3562494831:ℚ)-(837/160)*1048575)=(((113824303137:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 113824303137 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 113824303137 32=5103297813197926820895715 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_41_qR : B6402ProfileSecant.vquotLbQ 3562494831 1 1200 210 (3349/640) = (125251242359150028846361/83010269166855782400000) := by
  change ((varsKerDExact 1048575 3562494831 210:ℚ)-varsKerDUpperQ 1048575 ((3562494831:ℚ)-(3349/640)*1048575) 209) / _ = _
  rw [sc_b1a_41_src.1, show ((3562494831:ℚ)-(3349/640)*1048575)=(((455297002833:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455297002833 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455297002833 128=81652687443913110753457795 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_41 : Ticket := ⟨⟨3562494831,5486997,1200,210,0,0,1,2215745767,(837/160),(3349/640)⟩,172,4494563661,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_41_valid : soundScalarTicket 20972 sc_b1a_41=true := by decide +kernel
private theorem sc_b1a_41_slope : B6402EndpointBudget.slope sc_b1a_41.plan=(369869841062303/3092376453120000) := by
  change (B6402ProfileSecant.vquotLbQ 3562494831 1 1200 210 (3349/640)-B6402ProfileSecant.vquotLbQ 3562494831 1 1200 210 (837/160))/(_-_)=_
  rw [sc_b1a_41_qR,sc_b1a_41_qL]; decide +kernel
private def sc_b1a_41w : Weights := [(0,(5945173959687/1000000)),(1,(2972586979843/1000000)),(4,(891776093953/200000)),(5,(743146744961/500000)),(6,(962712522890989/288000)),(8,(81723905937759613925221/309237645312000))]
private def sc_b1a_41r : Row := ⟨[(0,(461580604163981/144000)),(1,(480928208920397/144000)),(2,(962712522890989/288000)),(3,(925729512587821/288000)),(22,(-409768573340648690582777/1546188226560000))],(369106054917155386756111109671/188659702651944960000)⟩
private theorem sc_b1a_41c0 : weightedCost sc_b1a_41.plan sc_b1a_41.d 0 2215744717 5=4615806041639810 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744717+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_41_l0.1,sc_b1a_41_l1.1,sc_b1a_41_l0.2,sc_b1a_41_l1.2]; decide +kernel
private theorem sc_b1a_41c1 : weightedCost sc_b1a_41.plan sc_b1a_41.d 1 2215744717 5=4809282089203970 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744717+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_41_l2.1,sc_b1a_41_l3.1,sc_b1a_41_l2.2,sc_b1a_41_l3.2]; decide +kernel
private theorem sc_b1a_41c2 : weightedCost sc_b1a_41.plan sc_b1a_41.d 2 2215744717 5=4813562614454945 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744717+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_41_l4.1,sc_b1a_41_l5.1,sc_b1a_41_l4.2,sc_b1a_41_l5.2]; decide +kernel
private theorem sc_b1a_41c3 : weightedCost sc_b1a_41.plan sc_b1a_41.d 3 2215744717 5=4628647562939105 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744717+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_41_l6.1,sc_b1a_41_l7.1,sc_b1a_41_l6.2,sc_b1a_41_l7.2]; decide +kernel
private theorem sc_b1a_41T : (sc_b1a_41.plan.cap:ℚ)-sc_b1a_41.plan.s*5=2215744717 := by decide +kernel
private theorem sc_b1a_41bound : B6402EndpointBudget.rhs sc_b1a_41.plan 5=(369106054917155386756111109671/188659702651944960000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_41T]
  change (B6402ProfileSecant.vquotLbQ 3562494831 1 1200 210 (837/160)-B6402EndpointBudget.slope sc_b1a_41.plan*(837/160))*(2215744717+1)+
    (5*(varsKerDExact 1048575 3557007834 209:ℚ)-1*((gMoment 1048575 3562494831 210:ℚ)-gMoment 1048575 3557007834 209))/_=_
  rw [sc_b1a_41_qL,sc_b1a_41_slope,sc_b1a_41_cof.1,sc_b1a_41_src.2,sc_b1a_41_cof.2]; decide +kernel
private theorem sc_b1a_41_val : target sc_b1a_41.plan sc_b1a_41.d 5=sc_b1a_41r := by
  unfold target; dsimp only
  rw [sc_b1a_41T,sc_b1a_41bound,sc_b1a_41_slope,sc_b1a_41c0,sc_b1a_41c1,sc_b1a_41c2,sc_b1a_41c3]; decide +kernel
private theorem sc_b1a_41_prf : certifies 23 (slab (837/160) (3349/640)) sc_b1a_41w sc_b1a_41r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_41 : Covers1a (837/160) (3349/640) := leaf1a sc_b1a_41 sc_b1a_41_valid sc_b1a_41w (BinaryRowFive.checked_as _ _ sc_b1a_41_val sc_b1a_41_prf)
private theorem sc_b1a_42_src : varsKerDExact 1048575 3562213095 210=598561023721357 ∧ gMoment 1048575 3562213095 210=718514607149270006 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_cof : varsKerDExact 1048575 3556724460 209=594004424448800 ∧ gMoment 1048575 3556724460 209=711817566737803460 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_42_qL : B6402ProfileSecant.vquotLbQ 3562213095 1 1200 210 (3349/640) = (626172565958857049956733/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3562213095 210:ℚ)-varsKerDUpperQ 1048575 ((3562213095:ℚ)-(3349/640)*1048575) 209) / _ = _
  rw [sc_b1a_42_src.1, show ((3562213095:ℚ)-(3349/640)*1048575)=(((455260940625:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455260940625 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455260940625 128=81639349668842914760040067 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_42_qR : B6402ProfileSecant.vquotLbQ 3562213095 1 1200 210 (335/64) = (156562531709526311165117/103762836458569728000000) := by
  change ((varsKerDExact 1048575 3562213095 210:ℚ)-varsKerDUpperQ 1048575 ((3562213095:ℚ)-(335/64)*1048575) 209) / _ = _
  rw [sc_b1a_42_src.1, show ((3562213095:ℚ)-(335/64)*1048575)=(((227630365455:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227630365455 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227630365455 64=20409818026990916641334083 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_42 : Ticket := ⟨⟨3562213095,5488635,1200,210,0,0,1,2215745767,(3349/640),(335/64)⟩,172,4494625905,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_42_valid : soundScalarTicket 20972 sc_b1a_42=true := by decide +kernel
private theorem sc_b1a_42_slope : B6402EndpointBudget.slope sc_b1a_42.plan=(369839445190829/3092376453120000) := by
  change (B6402ProfileSecant.vquotLbQ 3562213095 1 1200 210 (335/64)-B6402ProfileSecant.vquotLbQ 3562213095 1 1200 210 (3349/640))/(_-_)=_
  rw [sc_b1a_42_qR,sc_b1a_42_qL]; decide +kernel
private def sc_b1a_42w : Weights := [(0,(5945173959687/1000000)),(1,(2972586979843/1000000)),(4,(891776093953/200000)),(5,(743146744961/500000)),(6,(962712522890989/288000)),(8,(408585854942964308438939/1546188226560000))]
private def sc_b1a_42r : Row := ⟨[(0,(461580604163981/144000)),(1,(480928208920397/144000)),(2,(962712522890989/288000)),(3,(925729512587821/288000)),(22,(-409734898594814929395611/1546188226560000))],(18452165566302709009619366972321/9432985132597248000000)⟩
private theorem sc_b1a_42c0 : weightedCost sc_b1a_42.plan sc_b1a_42.d 0 2215744717 5=4615806041639810 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744717+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_42_l0.1,sc_b1a_42_l1.1,sc_b1a_42_l0.2,sc_b1a_42_l1.2]; decide +kernel
private theorem sc_b1a_42c1 : weightedCost sc_b1a_42.plan sc_b1a_42.d 1 2215744717 5=4809282089203970 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744717+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_42_l2.1,sc_b1a_42_l3.1,sc_b1a_42_l2.2,sc_b1a_42_l3.2]; decide +kernel
private theorem sc_b1a_42c2 : weightedCost sc_b1a_42.plan sc_b1a_42.d 2 2215744717 5=4813562614454945 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744717+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_42_l4.1,sc_b1a_42_l5.1,sc_b1a_42_l4.2,sc_b1a_42_l5.2]; decide +kernel
private theorem sc_b1a_42c3 : weightedCost sc_b1a_42.plan sc_b1a_42.d 3 2215744717 5=4628647562939105 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744717+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_42_l6.1,sc_b1a_42_l7.1,sc_b1a_42_l6.2,sc_b1a_42_l7.2]; decide +kernel
private theorem sc_b1a_42T : (sc_b1a_42.plan.cap:ℚ)-sc_b1a_42.plan.s*5=2215744717 := by decide +kernel
private theorem sc_b1a_42bound : B6402EndpointBudget.rhs sc_b1a_42.plan 5=(18452165566302709009619366972321/9432985132597248000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_42T]
  change (B6402ProfileSecant.vquotLbQ 3562213095 1 1200 210 (3349/640)-B6402EndpointBudget.slope sc_b1a_42.plan*(3349/640))*(2215744717+1)+
    (5*(varsKerDExact 1048575 3556724460 209:ℚ)-1*((gMoment 1048575 3562213095 210:ℚ)-gMoment 1048575 3556724460 209))/_=_
  rw [sc_b1a_42_qL,sc_b1a_42_slope,sc_b1a_42_cof.1,sc_b1a_42_src.2,sc_b1a_42_cof.2]; decide +kernel
private theorem sc_b1a_42_val : target sc_b1a_42.plan sc_b1a_42.d 5=sc_b1a_42r := by
  unfold target; dsimp only
  rw [sc_b1a_42T,sc_b1a_42bound,sc_b1a_42_slope,sc_b1a_42c0,sc_b1a_42c1,sc_b1a_42c2,sc_b1a_42c3]; decide +kernel
private theorem sc_b1a_42_prf : certifies 23 (slab (3349/640) (335/64)) sc_b1a_42w sc_b1a_42r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_42 : Covers1a (3349/640) (335/64) := leaf1a sc_b1a_42 sc_b1a_42_valid sc_b1a_42w (BinaryRowFive.checked_as _ _ sc_b1a_42_val sc_b1a_42_prf)
private theorem sc_b1a_43_src : varsKerDExact 1048575 3561931187 210=598463318509001 ∧ gMoment 1048575 3561931187 210=718343605878239908 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_cof : varsKerDExact 1048575 3556440913 209=593906773129528 ∧ gMoment 1048575 3556440913 209=711646963135794960 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_43_qL : B6402ProfileSecant.vquotLbQ 3561931187 1 1200 210 (335/64) = (31308322907763625724249/20752567291713945600000) := by
  change ((varsKerDExact 1048575 3561931187 210:ℚ)-varsKerDUpperQ 1048575 ((3561931187:ℚ)-(335/64)*1048575) 209) / _ = _
  rw [sc_b1a_43_src.1, show ((3561931187:ℚ)-(335/64)*1048575)=(((227612323343:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227612323343 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227612323343 64=20406481821829487181484355 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_43_qR : B6402ProfileSecant.vquotLbQ 3561931187 1 1200 210 (3351/640) = (125248802531236281084017/83010269166855782400000) := by
  change ((varsKerDExact 1048575 3561931187 210:ℚ)-varsKerDUpperQ 1048575 ((3561931187:ℚ)-(3351/640)*1048575) 209) / _ = _
  rw [sc_b1a_43_src.1, show ((3561931187:ℚ)-(3351/640)*1048575)=(((455224436971:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455224436971 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455224436971 128=81625849732817039835002315 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_43 : Ticket := ⟨⟨3561931187,5490274,1200,210,0,0,1,2215745767,(335/64),(3351/640)⟩,172,4494688187,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_43_valid : soundScalarTicket 20972 sc_b1a_43=true := by decide +kernel
private theorem sc_b1a_43_slope : B6402EndpointBudget.slope sc_b1a_43.plan=(41089892318883/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 3561931187 1 1200 210 (3351/640)-B6402ProfileSecant.vquotLbQ 3561931187 1 1200 210 (335/64))/(_-_)=_
  rw [sc_b1a_43_qR,sc_b1a_43_qL]; decide +kernel
private def sc_b1a_43w : Weights := [(0,(5945173959687/1000000)),(1,(2972586979843/1000000)),(4,(891776093953/200000)),(5,(743146744961/500000)),(6,(962712522890989/288000)),(8,(45394684417504598237589/171798691840000))]
private def sc_b1a_43r : Row := ⟨[(0,(461580604163981/144000)),(1,(480928208920397/144000)),(2,(962712522890989/288000)),(3,(925729512587821/288000)),(22,(-45522355934376889454997/171798691840000))],(3689805642035244532168544341727/1886597026519449600000)⟩
private theorem sc_b1a_43c0 : weightedCost sc_b1a_43.plan sc_b1a_43.d 0 2215744717 5=4615806041639810 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744717+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_43_l0.1,sc_b1a_43_l1.1,sc_b1a_43_l0.2,sc_b1a_43_l1.2]; decide +kernel
private theorem sc_b1a_43c1 : weightedCost sc_b1a_43.plan sc_b1a_43.d 1 2215744717 5=4809282089203970 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744717+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_43_l2.1,sc_b1a_43_l3.1,sc_b1a_43_l2.2,sc_b1a_43_l3.2]; decide +kernel
private theorem sc_b1a_43c2 : weightedCost sc_b1a_43.plan sc_b1a_43.d 2 2215744717 5=4813562614454945 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744717+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_43_l4.1,sc_b1a_43_l5.1,sc_b1a_43_l4.2,sc_b1a_43_l5.2]; decide +kernel
private theorem sc_b1a_43c3 : weightedCost sc_b1a_43.plan sc_b1a_43.d 3 2215744717 5=4628647562939105 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744717+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_43_l6.1,sc_b1a_43_l7.1,sc_b1a_43_l6.2,sc_b1a_43_l7.2]; decide +kernel
private theorem sc_b1a_43T : (sc_b1a_43.plan.cap:ℚ)-sc_b1a_43.plan.s*5=2215744717 := by decide +kernel
private theorem sc_b1a_43bound : B6402EndpointBudget.rhs sc_b1a_43.plan 5=(3689805642035244532168544341727/1886597026519449600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_43T]
  change (B6402ProfileSecant.vquotLbQ 3561931187 1 1200 210 (335/64)-B6402EndpointBudget.slope sc_b1a_43.plan*(335/64))*(2215744717+1)+
    (5*(varsKerDExact 1048575 3556440913 209:ℚ)-1*((gMoment 1048575 3561931187 210:ℚ)-gMoment 1048575 3556440913 209))/_=_
  rw [sc_b1a_43_qL,sc_b1a_43_slope,sc_b1a_43_cof.1,sc_b1a_43_src.2,sc_b1a_43_cof.2]; decide +kernel
private theorem sc_b1a_43_val : target sc_b1a_43.plan sc_b1a_43.d 5=sc_b1a_43r := by
  unfold target; dsimp only
  rw [sc_b1a_43T,sc_b1a_43bound,sc_b1a_43_slope,sc_b1a_43c0,sc_b1a_43c1,sc_b1a_43c2,sc_b1a_43c3]; decide +kernel
private theorem sc_b1a_43_prf : certifies 23 (slab (335/64) (3351/640)) sc_b1a_43w sc_b1a_43r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_43 : Covers1a (335/64) (3351/640) := leaf1a sc_b1a_43 sc_b1a_43_valid sc_b1a_43w (BinaryRowFive.checked_as _ _ sc_b1a_43_val sc_b1a_43_prf)
private theorem sc_b1a_44_src : varsKerDExact 1048575 3561649451 210=598365694308509 ∧ gMoment 1048575 3561649451 210=718172781632861212 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_cof : varsKerDExact 1048575 3556157539 209=593809181390920 ∧ gMoment 1048575 3556157539 209=711476463625279080 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_44_qL : B6402ProfileSecant.vquotLbQ 3561649451 1 1200 210 (3351/640) = (125232447924642031226993/83010269166855782400000) := by
  change ((varsKerDExact 1048575 3561649451 210:ℚ)-varsKerDUpperQ 1048575 ((3561649451:ℚ)-(3351/640)*1048575) 209) / _ = _
  rw [sc_b1a_44_src.1, show ((3561649451:ℚ)-(3351/640)*1048575)=(((455188374763:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 455188374763 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 455188374763 128=81612514150696649103666635 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_44_qR : B6402ProfileSecant.vquotLbQ 3561649451 1 1200 210 (419/80) = (1956999336717652690313/1297035455732121600000) := by
  change ((varsKerDExact 1048575 3561649451 210:ℚ)-varsKerDUpperQ 1048575 ((3561649451:ℚ)-(419/80)*1048575) 209) / _ = _
  rw [sc_b1a_44_src.1, show ((3561649451:ℚ)-(419/80)*1048575)=(((56898520631:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 56898520631 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 56898520631 16=1275194321915159537482835 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_44 : Ticket := ⟨⟨3561649451,5491912,1200,210,0,0,1,2215745755,(3351/640),(419/80)⟩,172,4494750431,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_44_valid : soundScalarTicket 20972 sc_b1a_44=true := by decide +kernel
private theorem sc_b1a_44_slope : B6402EndpointBudget.slope sc_b1a_44.plan=(123259544999491/1030792151040000) := by
  change (B6402ProfileSecant.vquotLbQ 3561649451 1 1200 210 (419/80)-B6402ProfileSecant.vquotLbQ 3561649451 1 1200 210 (3351/640))/(_-_)=_
  rw [sc_b1a_44_qR,sc_b1a_44_qL]; decide +kernel
private def sc_b1a_44w : Weights := [(0,(92893342617/15625)),(1,(92893342617/31250)),(4,(278680027851/62500)),(5,(92893342617/62500)),(6,(60169532354821417/18000000)),(8,(136172827599753071545699/515396075520000))]
private def sc_b1a_44r : Row := ⟨[(0,(461580601664159/144000)),(1,(2404641031578961/720000)),(2,(4813562588385713/1440000)),(3,(4628647537871333/1440000)),(22,(-136555842148295477972323/515396075520000))],(10145292235668969787082428711579/5188141822928486400000)⟩
private theorem sc_b1a_44c0 : weightedCost sc_b1a_44.plan sc_b1a_44.d 0 2215744705 5=4615806016641590 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744705+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_44_l0.1,sc_b1a_44_l1.1,sc_b1a_44_l0.2,sc_b1a_44_l1.2]; decide +kernel
private theorem sc_b1a_44c1 : weightedCost sc_b1a_44.plan sc_b1a_44.d 1 2215744705 5=4809282063157922 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744705+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_44_l2.1,sc_b1a_44_l3.1,sc_b1a_44_l2.2,sc_b1a_44_l3.2]; decide +kernel
private theorem sc_b1a_44c2 : weightedCost sc_b1a_44.plan sc_b1a_44.d 2 2215744705 5=4813562588385713 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744705+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_44_l4.1,sc_b1a_44_l5.1,sc_b1a_44_l4.2,sc_b1a_44_l5.2]; decide +kernel
private theorem sc_b1a_44c3 : weightedCost sc_b1a_44.plan sc_b1a_44.d 3 2215744705 5=4628647537871333 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744705+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_44_l6.1,sc_b1a_44_l7.1,sc_b1a_44_l6.2,sc_b1a_44_l7.2]; decide +kernel
private theorem sc_b1a_44T : (sc_b1a_44.plan.cap:ℚ)-sc_b1a_44.plan.s*5=2215744705 := by decide +kernel
private theorem sc_b1a_44bound : B6402EndpointBudget.rhs sc_b1a_44.plan 5=(10145292235668969787082428711579/5188141822928486400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_44T]
  change (B6402ProfileSecant.vquotLbQ 3561649451 1 1200 210 (3351/640)-B6402EndpointBudget.slope sc_b1a_44.plan*(3351/640))*(2215744705+1)+
    (5*(varsKerDExact 1048575 3556157539 209:ℚ)-1*((gMoment 1048575 3561649451 210:ℚ)-gMoment 1048575 3556157539 209))/_=_
  rw [sc_b1a_44_qL,sc_b1a_44_slope,sc_b1a_44_cof.1,sc_b1a_44_src.2,sc_b1a_44_cof.2]; decide +kernel
private theorem sc_b1a_44_val : target sc_b1a_44.plan sc_b1a_44.d 5=sc_b1a_44r := by
  unfold target; dsimp only
  rw [sc_b1a_44T,sc_b1a_44bound,sc_b1a_44_slope,sc_b1a_44c0,sc_b1a_44c1,sc_b1a_44c2,sc_b1a_44c3]; decide +kernel
private theorem sc_b1a_44_prf : certifies 23 (slab (3351/640) (419/80)) sc_b1a_44w sc_b1a_44r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_44 : Covers1a (3351/640) (419/80) := leaf1a sc_b1a_44 sc_b1a_44_valid sc_b1a_44w (BinaryRowFive.checked_as _ _ sc_b1a_44_val sc_b1a_44_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b1a_30

section Sec_sc_b1a_45
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers1a slab target
private theorem sc_b1a_45_src : varsKerDExact 1048575 5342051573 315=2017248266648278 ∧ gMoment 1048575 5342051573 315=3631964451974720876 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_cof : varsKerDExact 1048575 5336558023 314=2006993471136326 ∧ gMoment 1048575 5336558023 314=3609351375210836322 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_45_qL : B6402ProfileSecant.vquotLbQ 5342051573 1 1800 315 (419/80) = (22019205861100276741787/14591648876986368000000) := by
  change ((varsKerDExact 1048575 5342051573 315:ℚ)-varsKerDUpperQ 1048575 ((5342051573:ℚ)-(419/80)*1048575) 314) / _ = _
  rw [sc_b1a_45_src.1, show ((5342051573:ℚ)-(419/80)*1048575)=(((85384954583:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 85384954583 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 85384954583 16=4309984329397970399943013 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_45_qR : B6402ProfileSecant.vquotLbQ 5342051573 1 1800 315 (3353/640) = (1409403853444102296744083/933865528127127552000000) := by
  change ((varsKerDExact 1048575 5342051573 315:ℚ)-varsKerDUpperQ 1048575 ((5342051573:ℚ)-(3353/640)*1048575) 314) / _ = _
  rw [sc_b1a_45_src.1, show ((5342051573:ℚ)-(3353/640)*1048575)=(((683079426949:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 683079426949 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 683079426949 128=275838822403136421011083117 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_45 : Ticket := ⟨⟨5342051573,5493550,1800,315,0,0,1,1909891596,(419/80),(3353/640)⟩,258,6742219013,6429,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_45_valid : soundScalarTicket 20972 sc_b1a_45=true := by decide +kernel
private theorem sc_b1a_45_slope : B6402EndpointBudget.slope sc_b1a_45.plan=(277643998894667/2319282339840000) := by
  change (B6402ProfileSecant.vquotLbQ 5342051573 1 1800 315 (3353/640)-B6402ProfileSecant.vquotLbQ 5342051573 1 1800 315 (419/80))/(_-_)=_
  rw [sc_b1a_45_qR,sc_b1a_45_qL]; decide +kernel
private def sc_b1a_45w : Weights := [(0,(6462361105467/1000000)),(1,(3231180552733/1000000)),(4,(48467708291/10000)),(5,(1615590276367/1000000)),(6,(9337670567193799/3240000)),(8,(264197999972809763372593/1159641169920000))]
private def sc_b1a_45r : Row := ⟨[(0,(2237477601814511/810000)),(1,(9327201542202943/3240000)),(2,(9337670567193799/3240000)),(3,(4490658649368587/1620000)),(22,(-265134751578551766156337/1159641169920000))],(98324301045772226916815621262221/58366595507945472000000)⟩
private theorem sc_b1a_45c0 : weightedCost sc_b1a_45.plan sc_b1a_45.d 0 1909890021 5=8949910407258044 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909890021+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_45_l0.1,sc_b1a_45_l1.1,sc_b1a_45_l0.2,sc_b1a_45_l1.2]; decide +kernel
private theorem sc_b1a_45c1 : weightedCost sc_b1a_45.plan sc_b1a_45.d 1 1909890021 5=9327201542202943 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909890021+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_45_l2.1,sc_b1a_45_l3.1,sc_b1a_45_l2.2,sc_b1a_45_l3.2]; decide +kernel
private theorem sc_b1a_45c2 : weightedCost sc_b1a_45.plan sc_b1a_45.d 2 1909890021 5=9337670567193799 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909890021+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_45_l4.1,sc_b1a_45_l5.1,sc_b1a_45_l4.2,sc_b1a_45_l5.2]; decide +kernel
private theorem sc_b1a_45c3 : weightedCost sc_b1a_45.plan sc_b1a_45.d 3 1909890021 5=8981317298737174 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909890021+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_45_l6.1,sc_b1a_45_l7.1,sc_b1a_45_l6.2,sc_b1a_45_l7.2]; decide +kernel
private theorem sc_b1a_45T : (sc_b1a_45.plan.cap:ℚ)-sc_b1a_45.plan.s*5=1909890021 := by decide +kernel
private theorem sc_b1a_45bound : B6402EndpointBudget.rhs sc_b1a_45.plan 5=(98324301045772226916815621262221/58366595507945472000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_45T]
  change (B6402ProfileSecant.vquotLbQ 5342051573 1 1800 315 (419/80)-B6402EndpointBudget.slope sc_b1a_45.plan*(419/80))*(1909890021+1)+
    (5*(varsKerDExact 1048575 5336558023 314:ℚ)-1*((gMoment 1048575 5342051573 315:ℚ)-gMoment 1048575 5336558023 314))/_=_
  rw [sc_b1a_45_qL,sc_b1a_45_slope,sc_b1a_45_cof.1,sc_b1a_45_src.2,sc_b1a_45_cof.2]; decide +kernel
private theorem sc_b1a_45_val : target sc_b1a_45.plan sc_b1a_45.d 5=sc_b1a_45r := by
  unfold target; dsimp only
  rw [sc_b1a_45T,sc_b1a_45bound,sc_b1a_45_slope,sc_b1a_45c0,sc_b1a_45c1,sc_b1a_45c2,sc_b1a_45c3]; decide +kernel
private theorem sc_b1a_45_prf : certifies 23 (slab (419/80) (3353/640)) sc_b1a_45w sc_b1a_45r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_45 : Covers1a (419/80) (3353/640) := leaf1a sc_b1a_45 sc_b1a_45_valid sc_b1a_45w (BinaryRowFive.checked_as _ _ sc_b1a_45_val sc_b1a_45_prf)
private theorem sc_b1a_46_src : varsKerDExact 1048575 5341628711 315=2016918886750618 ∧ gMoment 1048575 5341628711 315=3631099900735550246 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_cof : varsKerDExact 1048575 5336133522 314=2006664173126810 ∧ gMoment 1048575 5336133522 314=3608487967960279750 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_46_qL : B6402ProfileSecant.vquotLbQ 5341628711 1 1800 315 (3353/640) = (11273727803272058038351/7470924225017020416000) := by
  change ((varsKerDExact 1048575 5341628711 315:ℚ)-varsKerDUpperQ 1048575 ((5341628711:ℚ)-(3353/640)*1048575) 314) / _ = _
  rw [sc_b1a_46_src.1, show ((5341628711:ℚ)-(3353/640)*1048575)=(((683025300613:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 683025300613 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 683025300613 128=275793740695914893137449325 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_46_qR : B6402ProfileSecant.vquotLbQ 5341628711 1 1800 315 (1677/320) = (70469531970383749562431/46693276406356377600000) := by
  change ((varsKerDExact 1048575 5341628711 315:ℚ)-varsKerDUpperQ 1048575 ((5341628711:ℚ)-(1677/320)*1048575) 314) / _ = _
  rw [sc_b1a_46_src.1, show ((5341628711:ℚ)-(1677/320)*1048575)=(((341512545449:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 341512545449 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 341512545449 64=68948391507979056350248645 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_46 : Ticket := ⟨⟨5341628711,5495189,1800,315,0,0,1,1909891596,(3353/640),(1677/320)⟩,258,6742312436,6429,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_46_valid : soundScalarTicket 20972 sc_b1a_46=true := by decide +kernel
private theorem sc_b1a_46_slope : B6402EndpointBudget.slope sc_b1a_46.plan=(277621213977281/2319282339840000) := by
  change (B6402ProfileSecant.vquotLbQ 5341628711 1 1800 315 (1677/320)-B6402ProfileSecant.vquotLbQ 5341628711 1 1800 315 (3353/640))/(_-_)=_
  rw [sc_b1a_46_qR,sc_b1a_46_qL]; decide +kernel
private def sc_b1a_46w : Weights := [(0,(6462361105467/1000000)),(1,(3231180552733/1000000)),(4,(48467708291/10000)),(5,(1615590276367/1000000)),(6,(9337670567193799/3240000)),(8,(264176241629625955511347/1159641169920000))]
private def sc_b1a_46r : Row := ⟨[(0,(2237477601814511/810000)),(1,(9327201542202943/3240000)),(2,(9337670567193799/3240000)),(3,(4490658649368587/1620000)),(22,(-265112993235367958295091/1159641169920000))],(78646089486876914887443404782759/46693276406356377600000)⟩
private theorem sc_b1a_46c0 : weightedCost sc_b1a_46.plan sc_b1a_46.d 0 1909890021 5=8949910407258044 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909890021+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_46_l0.1,sc_b1a_46_l1.1,sc_b1a_46_l0.2,sc_b1a_46_l1.2]; decide +kernel
private theorem sc_b1a_46c1 : weightedCost sc_b1a_46.plan sc_b1a_46.d 1 1909890021 5=9327201542202943 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909890021+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_46_l2.1,sc_b1a_46_l3.1,sc_b1a_46_l2.2,sc_b1a_46_l3.2]; decide +kernel
private theorem sc_b1a_46c2 : weightedCost sc_b1a_46.plan sc_b1a_46.d 2 1909890021 5=9337670567193799 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909890021+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_46_l4.1,sc_b1a_46_l5.1,sc_b1a_46_l4.2,sc_b1a_46_l5.2]; decide +kernel
private theorem sc_b1a_46c3 : weightedCost sc_b1a_46.plan sc_b1a_46.d 3 1909890021 5=8981317298737174 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909890021+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_46_l6.1,sc_b1a_46_l7.1,sc_b1a_46_l6.2,sc_b1a_46_l7.2]; decide +kernel
private theorem sc_b1a_46T : (sc_b1a_46.plan.cap:ℚ)-sc_b1a_46.plan.s*5=1909890021 := by decide +kernel
private theorem sc_b1a_46bound : B6402EndpointBudget.rhs sc_b1a_46.plan 5=(78646089486876914887443404782759/46693276406356377600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_46T]
  change (B6402ProfileSecant.vquotLbQ 5341628711 1 1800 315 (3353/640)-B6402EndpointBudget.slope sc_b1a_46.plan*(3353/640))*(1909890021+1)+
    (5*(varsKerDExact 1048575 5336133522 314:ℚ)-1*((gMoment 1048575 5341628711 315:ℚ)-gMoment 1048575 5336133522 314))/_=_
  rw [sc_b1a_46_qL,sc_b1a_46_slope,sc_b1a_46_cof.1,sc_b1a_46_src.2,sc_b1a_46_cof.2]; decide +kernel
private theorem sc_b1a_46_val : target sc_b1a_46.plan sc_b1a_46.d 5=sc_b1a_46r := by
  unfold target; dsimp only
  rw [sc_b1a_46T,sc_b1a_46bound,sc_b1a_46_slope,sc_b1a_46c0,sc_b1a_46c1,sc_b1a_46c2,sc_b1a_46c3]; decide +kernel
private theorem sc_b1a_46_prf : certifies 23 (slab (3353/640) (1677/320)) sc_b1a_46w sc_b1a_46r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_46 : Covers1a (3353/640) (1677/320) := leaf1a sc_b1a_46 sc_b1a_46_valid sc_b1a_46w (BinaryRowFive.checked_as _ _ sc_b1a_46_val sc_b1a_46_prf)
private theorem sc_b1a_47_src : varsKerDExact 1048575 5341206107 315=2016589744795457 ∧ gMoment 1048575 5341206107 315=3630236065352187332 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_cof : varsKerDExact 1048575 5335709280 314=2006335132516457 ∧ gMoment 1048575 5335709280 314=3607625374955116042 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_47_qL : B6402ProfileSecant.vquotLbQ 5341206107 1 1800 315 (1677/320) = (70460213094027645105727/46693276406356377600000) := by
  change ((varsKerDExact 1048575 5341206107 315:ℚ)-varsKerDUpperQ 1048575 ((5341206107:ℚ)-(1677/320)*1048575) 314) / _ = _
  rw [sc_b1a_47_src.1, show ((5341206107:ℚ)-(1677/320)*1048575)=(((341485498793:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 341485498793 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 341485498793 64=68937128881680896511930565 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_47_qR : B6402ProfileSecant.vquotLbQ 5341206107 1 1800 315 (671/128) = (281875782310583245995919/186773105625425510400000) := by
  change ((varsKerDExact 1048575 5341206107 315:ℚ)-varsKerDUpperQ 1048575 ((5341206107:ℚ)-(671/128)*1048575) 314) / _ = _
  rw [sc_b1a_47_src.1, show ((5341206107:ℚ)-(671/128)*1048575)=(((682970787871:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 682970787871 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 682970787871 128=275748340877051222719857205 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_47 : Ticket := ⟨⟨5341206107,5496827,1800,315,0,0,1,1909891545,(1677/320),(671/128)⟩,258,6742405802,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_47_valid : soundScalarTicket 20972 sc_b1a_47=true := by decide +kernel
private theorem sc_b1a_47_slope : B6402EndpointBudget.slope sc_b1a_47.plan=(92532814302653/773094113280000) := by
  change (B6402ProfileSecant.vquotLbQ 5341206107 1 1800 315 (671/128)-B6402ProfileSecant.vquotLbQ 5341206107 1 1800 315 (1677/320))/(_-_)=_
  rw [sc_b1a_47_qR,sc_b1a_47_qL]; decide +kernel
private def sc_b1a_47w : Weights := [(0,(1292472186577/200000)),(1,(3231180466443/1000000)),(2,(1/1000000)),(4,(302923168729/62500)),(5,(1615590233221/1000000)),(6,(58360439486555539/20250000)),(8,(35220598594245119654203/154618822656000))]
private def sc_b1a_47r : Row := ⟨[(0,(8949910168267607/3240000)),(1,(9327201293137609/3240000)),(2,(9337670317848883/3240000)),(3,(8981317058907991/3240000)),(22,(-176727494025042323393063/773094113280000))],(14296886892137646509968504597327/8489686619337523200000)⟩
private theorem sc_b1a_47c0 : weightedCost sc_b1a_47.plan sc_b1a_47.d 0 1909889970 5=8949910168267607 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889970+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_47_l0.1,sc_b1a_47_l1.1,sc_b1a_47_l0.2,sc_b1a_47_l1.2]; decide +kernel
private theorem sc_b1a_47c1 : weightedCost sc_b1a_47.plan sc_b1a_47.d 1 1909889970 5=9327201293137609 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889970+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_47_l2.1,sc_b1a_47_l3.1,sc_b1a_47_l2.2,sc_b1a_47_l3.2]; decide +kernel
private theorem sc_b1a_47c2 : weightedCost sc_b1a_47.plan sc_b1a_47.d 2 1909889970 5=9337670317848883 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889970+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_47_l4.1,sc_b1a_47_l5.1,sc_b1a_47_l4.2,sc_b1a_47_l5.2]; decide +kernel
private theorem sc_b1a_47c3 : weightedCost sc_b1a_47.plan sc_b1a_47.d 3 1909889970 5=8981317058907991 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889970+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_47_l6.1,sc_b1a_47_l7.1,sc_b1a_47_l6.2,sc_b1a_47_l7.2]; decide +kernel
private theorem sc_b1a_47T : (sc_b1a_47.plan.cap:ℚ)-sc_b1a_47.plan.s*5=1909889970 := by decide +kernel
private theorem sc_b1a_47bound : B6402EndpointBudget.rhs sc_b1a_47.plan 5=(14296886892137646509968504597327/8489686619337523200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_47T]
  change (B6402ProfileSecant.vquotLbQ 5341206107 1 1800 315 (1677/320)-B6402EndpointBudget.slope sc_b1a_47.plan*(1677/320))*(1909889970+1)+
    (5*(varsKerDExact 1048575 5335709280 314:ℚ)-1*((gMoment 1048575 5341206107 315:ℚ)-gMoment 1048575 5335709280 314))/_=_
  rw [sc_b1a_47_qL,sc_b1a_47_slope,sc_b1a_47_cof.1,sc_b1a_47_src.2,sc_b1a_47_cof.2]; decide +kernel
private theorem sc_b1a_47_val : target sc_b1a_47.plan sc_b1a_47.d 5=sc_b1a_47r := by
  unfold target; dsimp only
  rw [sc_b1a_47T,sc_b1a_47bound,sc_b1a_47_slope,sc_b1a_47c0,sc_b1a_47c1,sc_b1a_47c2,sc_b1a_47c3]; decide +kernel
private theorem sc_b1a_47_prf : certifies 23 (slab (1677/320) (671/128)) sc_b1a_47w sc_b1a_47r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_47 : Covers1a (1677/320) (671/128) := leaf1a sc_b1a_47 sc_b1a_47_valid sc_b1a_47w (BinaryRowFive.checked_as _ _ sc_b1a_47_val sc_b1a_47_prf)
private theorem sc_b1a_48_src : varsKerDExact 1048575 5340783245 315=2016260431498562 ∧ gMoment 1048575 5340783245 315=3629371853377313612 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_cof : varsKerDExact 1048575 5335284779 314=2006005891025338 ∧ gMoment 1048575 5335284779 314=3606762255333158828 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_48_qL : B6402ProfileSecant.vquotLbQ 5340783245 1 1800 315 (671/128) = (1409192789712603620939723/933865528127127552000000) := by
  change ((varsKerDExact 1048575 5340783245 315:ℚ)-varsKerDUpperQ 1048575 ((5340783245:ℚ)-(671/128)*1048575) 314) / _ = _
  rw [sc_b1a_48_src.1, show ((5340783245:ℚ)-(671/128)*1048575)=(((682916661535:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 682916661535 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 682916661535 128=275703266567165624952449077 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_48_qR : B6402ProfileSecant.vquotLbQ 5340783245 1 1800 315 (839/160) = (88085464065621881249363/58366595507945472000000) := by
  change ((varsKerDExact 1048575 5340783245 315:ℚ)-varsKerDUpperQ 1048575 ((5340783245:ℚ)-(839/160)*1048575) 314) / _ = _
  rw [sc_b1a_48_src.1, show ((5340783245:ℚ)-(839/160)*1048575)=(((170729112955:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 170729112955 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 170729112955 32=17231443245739267404587437 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_48 : Ticket := ⟨⟨5340783245,5498466,1800,315,0,0,1,1909891545,(671/128),(839/160)⟩,258,6742499225,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_48_valid : soundScalarTicket 20972 sc_b1a_48=true := by decide +kernel
private theorem sc_b1a_48_slope : B6402EndpointBudget.slope sc_b1a_48.plan=(92525219330191/773094113280000) := by
  change (B6402ProfileSecant.vquotLbQ 5340783245 1 1800 315 (839/160)-B6402ProfileSecant.vquotLbQ 5340783245 1 1800 315 (671/128))/(_-_)=_
  rw [sc_b1a_48_qR,sc_b1a_48_qL]; decide +kernel
private def sc_b1a_48w : Weights := [(0,(1292472186577/200000)),(1,(3231180466443/1000000)),(2,(1/1000000)),(4,(302923168729/62500)),(5,(1615590233221/1000000)),(6,(58360439486555539/20250000)),(8,(176088487409490403292413/773094113280000))]
private def sc_b1a_48r : Row := ⟨[(0,(8949910168267607/3240000)),(1,(9327201293137609/3240000)),(2,(9337670317848883/3240000)),(3,(8981317058907991/3240000)),(22,(-176712988463307128414461/773094113280000))],(35736225909904732731867988045057/21224216548343808000000)⟩
private theorem sc_b1a_48c0 : weightedCost sc_b1a_48.plan sc_b1a_48.d 0 1909889970 5=8949910168267607 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889970+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_48_l0.1,sc_b1a_48_l1.1,sc_b1a_48_l0.2,sc_b1a_48_l1.2]; decide +kernel
private theorem sc_b1a_48c1 : weightedCost sc_b1a_48.plan sc_b1a_48.d 1 1909889970 5=9327201293137609 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889970+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_48_l2.1,sc_b1a_48_l3.1,sc_b1a_48_l2.2,sc_b1a_48_l3.2]; decide +kernel
private theorem sc_b1a_48c2 : weightedCost sc_b1a_48.plan sc_b1a_48.d 2 1909889970 5=9337670317848883 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889970+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_48_l4.1,sc_b1a_48_l5.1,sc_b1a_48_l4.2,sc_b1a_48_l5.2]; decide +kernel
private theorem sc_b1a_48c3 : weightedCost sc_b1a_48.plan sc_b1a_48.d 3 1909889970 5=8981317058907991 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889970+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_48_l6.1,sc_b1a_48_l7.1,sc_b1a_48_l6.2,sc_b1a_48_l7.2]; decide +kernel
private theorem sc_b1a_48T : (sc_b1a_48.plan.cap:ℚ)-sc_b1a_48.plan.s*5=1909889970 := by decide +kernel
private theorem sc_b1a_48bound : B6402EndpointBudget.rhs sc_b1a_48.plan 5=(35736225909904732731867988045057/21224216548343808000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_48T]
  change (B6402ProfileSecant.vquotLbQ 5340783245 1 1800 315 (671/128)-B6402EndpointBudget.slope sc_b1a_48.plan*(671/128))*(1909889970+1)+
    (5*(varsKerDExact 1048575 5335284779 314:ℚ)-1*((gMoment 1048575 5340783245 315:ℚ)-gMoment 1048575 5335284779 314))/_=_
  rw [sc_b1a_48_qL,sc_b1a_48_slope,sc_b1a_48_cof.1,sc_b1a_48_src.2,sc_b1a_48_cof.2]; decide +kernel
private theorem sc_b1a_48_val : target sc_b1a_48.plan sc_b1a_48.d 5=sc_b1a_48r := by
  unfold target; dsimp only
  rw [sc_b1a_48T,sc_b1a_48bound,sc_b1a_48_slope,sc_b1a_48c0,sc_b1a_48c1,sc_b1a_48c2,sc_b1a_48c3]; decide +kernel
private theorem sc_b1a_48_prf : certifies 23 (slab (671/128) (839/160)) sc_b1a_48w sc_b1a_48r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_48 : Covers1a (671/128) (839/160) := leaf1a sc_b1a_48 sc_b1a_48_valid sc_b1a_48w (BinaryRowFive.checked_as _ _ sc_b1a_48_val sc_b1a_48_prf)
private theorem sc_b1a_49_src : varsKerDExact 1048575 5933755711 350=2764836115240955 ∧ gMoment 1048575 5933755711 350=5529590821832766420 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_cof : varsKerDExact 1048575 5928255607 349=2752175569096517 ∧ gMoment 1048575 5928255607 349=5498573853119044242 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l0 : rankKerD 2576 350=2175657351 ∧ localMoment 2576 350=3995020992025 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l1 : rankKerD 2576 349=2169859524 ∧ localMoment 2576 349=3983617168125 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l2 : rankKerD 2288 350=1702255191 ∧ localMoment 2288 350=2799516308953 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l3 : rankKerD 2287 349=1696219447 ∧ localMoment 2287 349=2787865702778 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l4 : rankKerD 2000 350=1286996775 ∧ localMoment 2000 350=1870077398425 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l5 : rankKerD 1998 349=1280960549 ∧ localMoment 1998 349=1859149750177 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l6 : rankKerD 1712 350=929882103 ∧ localMoment 1712 350=1173213463897 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_l7 : rankKerD 1709 349=924082830 ∧ localMoment 1709 349=1163724988860 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_49_qL : B6402ProfileSecant.vquotLbQ 5933755711 1 2000 350 (839/160) = (7249297640672322796147/4803835021230080000000) := by
  change ((varsKerDExact 1048575 5933755711 350:ℚ)-varsKerDUpperQ 1048575 ((5933755711:ℚ)-(839/160)*1048575) 349) / _ = _
  rw [sc_b1a_49_src.1, show ((5933755711:ℚ)-(839/160)*1048575)=(((189704231867:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 189704231867 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 189704231867 32=23640999273371636873769795 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_49_qR : B6402ProfileSecant.vquotLbQ 5933755711 1 2000 350 (3357/640) = (23200627570732378893823/15372272067936256000000) := by
  change ((varsKerDExact 1048575 5933755711 350:ℚ)-varsKerDUpperQ 1048575 ((5933755711:ℚ)-(3357/640)*1048575) 349) / _ = _
  rw [sc_b1a_49_src.1, show ((5933755711:ℚ)-(3357/640)*1048575)=(((758816717753:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 758816717753 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 758816717753 128=378255772739902619034355275 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_49 : Ticket := ⟨⟨5933755711,5500104,2000,350,0,0,1,1728075925,(839/160),(3357/640)⟩,288,7491791211,7144,9449650,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_49_valid : soundScalarTicket 20972 sc_b1a_49=true := by decide +kernel
private theorem sc_b1a_49_slope : B6402EndpointBudget.slope sc_b1a_49.plan=(1028224226073223/8589934592000000) := by
  change (B6402ProfileSecant.vquotLbQ 5933755711 1 2000 350 (3357/640)-B6402ProfileSecant.vquotLbQ 5933755711 1 2000 350 (839/160))/(_-_)=_
  rw [sc_b1a_49_qR,sc_b1a_49_qL]; decide +kernel
private def sc_b1a_49w : Weights := [(0,(83157841627/200000)),(1,(207894604067/1000000)),(4,(311841906101/1000000)),(5,(51973651017/500000)),(6,(10431041748254273/4000000)),(8,(27756270037152300566257/134217728000000))]
private def sc_b1a_49r : Row := ⟨[(0,(1252384320136159/500000)),(1,(2607552542459501/1000000)),(2,(10431041748254273/4000000)),(3,(10021569042813161/4000000)),(22,(-27763245815855039865457/134217728000000))],(457292623866029807927356949049/300239688826880000000)⟩
private theorem sc_b1a_49c0 : weightedCost sc_b1a_49.plan sc_b1a_49.d 0 1728074175 5=10019074561089272 := by
  change ((rankKerD 2576 350:ℚ)-rankKerD 2576 349)*(1728074175+1)+5*(rankKerD 2576 349:ℚ)-1*((localMoment 2576 350:ℚ)-localMoment 2576 349)=_
  rw [sc_b1a_49_l0.1,sc_b1a_49_l1.1,sc_b1a_49_l0.2,sc_b1a_49_l1.2]; decide +kernel
private theorem sc_b1a_49c1 : weightedCost sc_b1a_49.plan sc_b1a_49.d 1 1728074175 5=10430210169838004 := by
  change ((rankKerD 2288 350:ℚ)-rankKerD 2287 349)*(1728074175+1)+5*(rankKerD 2287 349:ℚ)-1*((localMoment 2288 350:ℚ)-localMoment 2287 349)=_
  rw [sc_b1a_49_l2.1,sc_b1a_49_l3.1,sc_b1a_49_l2.2,sc_b1a_49_l3.2]; decide +kernel
private theorem sc_b1a_49c2 : weightedCost sc_b1a_49.plan sc_b1a_49.d 2 1728074175 5=10431041748254273 := by
  change ((rankKerD 2000 350:ℚ)-rankKerD 1998 349)*(1728074175+1)+5*(rankKerD 1998 349:ℚ)-1*((localMoment 2000 350:ℚ)-localMoment 1998 349)=_
  rw [sc_b1a_49_l4.1,sc_b1a_49_l5.1,sc_b1a_49_l4.2,sc_b1a_49_l5.2]; decide +kernel
private theorem sc_b1a_49c3 : weightedCost sc_b1a_49.plan sc_b1a_49.d 3 1728074175 5=10021569042813161 := by
  change ((rankKerD 1712 350:ℚ)-rankKerD 1709 349)*(1728074175+1)+5*(rankKerD 1709 349:ℚ)-1*((localMoment 1712 350:ℚ)-localMoment 1709 349)=_
  rw [sc_b1a_49_l6.1,sc_b1a_49_l7.1,sc_b1a_49_l6.2,sc_b1a_49_l7.2]; decide +kernel
private theorem sc_b1a_49T : (sc_b1a_49.plan.cap:ℚ)-sc_b1a_49.plan.s*5=1728074175 := by decide +kernel
private theorem sc_b1a_49bound : B6402EndpointBudget.rhs sc_b1a_49.plan 5=(457292623866029807927356949049/300239688826880000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_49T]
  change (B6402ProfileSecant.vquotLbQ 5933755711 1 2000 350 (839/160)-B6402EndpointBudget.slope sc_b1a_49.plan*(839/160))*(1728074175+1)+
    (5*(varsKerDExact 1048575 5928255607 349:ℚ)-1*((gMoment 1048575 5933755711 350:ℚ)-gMoment 1048575 5928255607 349))/_=_
  rw [sc_b1a_49_qL,sc_b1a_49_slope,sc_b1a_49_cof.1,sc_b1a_49_src.2,sc_b1a_49_cof.2]; decide +kernel
private theorem sc_b1a_49_val : target sc_b1a_49.plan sc_b1a_49.d 5=sc_b1a_49r := by
  unfold target; dsimp only
  rw [sc_b1a_49T,sc_b1a_49bound,sc_b1a_49_slope,sc_b1a_49c0,sc_b1a_49c1,sc_b1a_49c2,sc_b1a_49c3]; decide +kernel
private theorem sc_b1a_49_prf : certifies 23 (slab (839/160) (3357/640)) sc_b1a_49w sc_b1a_49r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_49 : Covers1a (839/160) (3357/640) := leaf1a sc_b1a_49 sc_b1a_49_valid sc_b1a_49w (BinaryRowFive.checked_as _ _ sc_b1a_49_val sc_b1a_49_prf)
private theorem sc_b1a_50_src : varsKerDExact 1048575 3560099559 210=597828732845675 ∧ gMoment 1048575 3560099559 210=717233348196385640 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_cof : varsKerDExact 1048575 3554598636 209=593272432541645 ∧ gMoment 1048575 3554598636 209=710538931571853965 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_50_qL : B6402ProfileSecant.vquotLbQ 3560099559 1 1200 210 (3357/640) = (626170463697013847646029/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3560099559 210:ℚ)-varsKerDUpperQ 1048575 ((3560099559:ℚ)-(3357/640)*1048575) 209) / _ = _
  rw [sc_b1a_50_src.1, show ((3560099559:ℚ)-(3357/640)*1048575)=(((454988730297:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 454988730297 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 454988730297 128=81538706575496759085473971 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_50_qR : B6402ProfileSecant.vquotLbQ 3560099559 1 1200 210 (1343/256) = (2504836880887856502117341/1660205383337115648000000) := by
  change ((varsKerDExact 1048575 3560099559 210:ℚ)-varsKerDUpperQ 1048575 ((3560099559:ℚ)-(1343/256)*1048575) 209) / _ = _
  rw [sc_b1a_50_src.1, show ((3560099559:ℚ)-(1343/256)*1048575)=(((909977250879:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 909977250879 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 909977250879 256=326154671275887235230362659 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_50 : Ticket := ⟨⟨3560099559,5500923,1200,210,0,0,1,2215745744,(3357/640),(1343/256)⟩,172,4495092849,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_50_valid : soundScalarTicket 20972 sc_b1a_50=true := by decide +kernel
private theorem sc_b1a_50_slope : B6402EndpointBudget.slope sc_b1a_50.plan=(147844550748503/1236950581248000) := by
  change (B6402ProfileSecant.vquotLbQ 3560099559 1 1200 210 (1343/256)-B6402ProfileSecant.vquotLbQ 3560099559 1 1200 210 (3357/640))/(_-_)=_
  rw [sc_b1a_50_qR,sc_b1a_50_qL]; decide +kernel
private def sc_b1a_50w : Weights := [(0,(5945173897971/1000000)),(1,(594517389797/200000)),(4,(2229440211739/500000)),(5,(1486293474493/1000000)),(6,(534840284943213/160000)),(8,(181481413385397639352717/687194767360000))]
private def sc_b1a_50r : Row := ⟨[(0,(923161198745311/288000)),(1,(801547006547063/240000)),(2,(534840284943213/160000)),(3,(2314323757446271/720000)),(22,(-7279683977903417809813/27487790694400))],(108116205906564127172328989168429/55340179444570521600000)⟩
private theorem sc_b1a_50c0 : weightedCost sc_b1a_50.plan sc_b1a_50.d 0 2215744694 5=4615805993726555 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744694+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_50_l0.1,sc_b1a_50_l1.1,sc_b1a_50_l0.2,sc_b1a_50_l1.2]; decide +kernel
private theorem sc_b1a_50c1 : weightedCost sc_b1a_50.plan sc_b1a_50.d 1 2215744694 5=4809282039282378 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744694+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_50_l2.1,sc_b1a_50_l3.1,sc_b1a_50_l2.2,sc_b1a_50_l3.2]; decide +kernel
private theorem sc_b1a_50c2 : weightedCost sc_b1a_50.plan sc_b1a_50.d 2 2215744694 5=4813562564488917 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744694+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_50_l4.1,sc_b1a_50_l5.1,sc_b1a_50_l4.2,sc_b1a_50_l5.2]; decide +kernel
private theorem sc_b1a_50c3 : weightedCost sc_b1a_50.plan sc_b1a_50.d 3 2215744694 5=4628647514892542 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744694+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_50_l6.1,sc_b1a_50_l7.1,sc_b1a_50_l6.2,sc_b1a_50_l7.2]; decide +kernel
private theorem sc_b1a_50T : (sc_b1a_50.plan.cap:ℚ)-sc_b1a_50.plan.s*5=2215744694 := by decide +kernel
private theorem sc_b1a_50bound : B6402EndpointBudget.rhs sc_b1a_50.plan 5=(108116205906564127172328989168429/55340179444570521600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_50T]
  change (B6402ProfileSecant.vquotLbQ 3560099559 1 1200 210 (3357/640)-B6402EndpointBudget.slope sc_b1a_50.plan*(3357/640))*(2215744694+1)+
    (5*(varsKerDExact 1048575 3554598636 209:ℚ)-1*((gMoment 1048575 3560099559 210:ℚ)-gMoment 1048575 3554598636 209))/_=_
  rw [sc_b1a_50_qL,sc_b1a_50_slope,sc_b1a_50_cof.1,sc_b1a_50_src.2,sc_b1a_50_cof.2]; decide +kernel
private theorem sc_b1a_50_val : target sc_b1a_50.plan sc_b1a_50.d 5=sc_b1a_50r := by
  unfold target; dsimp only
  rw [sc_b1a_50T,sc_b1a_50bound,sc_b1a_50_slope,sc_b1a_50c0,sc_b1a_50c1,sc_b1a_50c2,sc_b1a_50c3]; decide +kernel
private theorem sc_b1a_50_prf : certifies 23 (slab (3357/640) (1343/256)) sc_b1a_50w sc_b1a_50r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_50 : Covers1a (3357/640) (1343/256) := leaf1a sc_b1a_50 sc_b1a_50_valid sc_b1a_50w (BinaryRowFive.checked_as _ _ sc_b1a_50_val sc_b1a_50_prf)
private theorem sc_b1a_51_src : varsKerDExact 1048575 3559958691 210=597779935607003 ∧ gMoment 1048575 3559958691 210=717147986543601596 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_cof : varsKerDExact 1048575 3554456949 209=593223666354920 ∧ gMoment 1048575 3554456949 209=710453782456853330 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_51_qL : B6402ProfileSecant.vquotLbQ 3559958691 1 1200 210 (1343/256) = (12217891694842568091473/8098562845546905600000) := by
  change ((varsKerDExact 1048575 3559958691 210:ℚ)-varsKerDUpperQ 1048575 ((3559958691:ℚ)-(1343/256)*1048575) 209) / _ = _
  rw [sc_b1a_51_src.1, show ((3559958691:ℚ)-(1343/256)*1048575)=(((909941188671:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 909941188671 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 909941188671 256=326128013819254559594316835 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_51_qR : B6402ProfileSecant.vquotLbQ 3559958691 1 1200 210 (1679/320) = (763665493039041885401/506160177846681600000) := by
  change ((varsKerDExact 1048575 3559958691 210:ℚ)-varsKerDUpperQ 1048575 ((3559958691:ℚ)-(1679/320)*1048575) 209) / _ = _
  rw [sc_b1a_51_src.1, show ((3559958691:ℚ)-(1679/320)*1048575)=(((227485244739:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227485244739 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227485244739 64=20382991174970576791809595 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_51 : Ticket := ⟨⟨3559958691,5501742,1200,210,0,0,1,2215745744,(1343/256),(1679/320)⟩,172,4495123971,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_51_valid : soundScalarTicket 20972 sc_b1a_51=true := by decide +kernel
private theorem sc_b1a_51_slope : B6402EndpointBudget.slope sc_b1a_51.plan=(739192357871041/6184752906240000) := by
  change (B6402ProfileSecant.vquotLbQ 3559958691 1 1200 210 (1679/320)-B6402ProfileSecant.vquotLbQ 3559958691 1 1200 210 (1343/256))/(_-_)=_
  rw [sc_b1a_51_qR,sc_b1a_51_qL]; decide +kernel
private def sc_b1a_51w : Weights := [(0,(5945173897971/1000000)),(1,(594517389797/200000)),(4,(2229440211739/500000)),(5,(1486293474493/1000000)),(6,(534840284943213/160000)),(8,(181473930108623370760447/687194767360000))]
private def sc_b1a_51r : Row := ⟨[(0,(923161198745311/288000)),(1,(801547006547063/240000)),(2,(534840284943213/160000)),(3,(2314323757446271/720000)),(22,(-36396923234162235330611/137438953472000))],(263675315075290899085695430459/134976047425781760000)⟩
private theorem sc_b1a_51c0 : weightedCost sc_b1a_51.plan sc_b1a_51.d 0 2215744694 5=4615805993726555 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744694+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_51_l0.1,sc_b1a_51_l1.1,sc_b1a_51_l0.2,sc_b1a_51_l1.2]; decide +kernel
private theorem sc_b1a_51c1 : weightedCost sc_b1a_51.plan sc_b1a_51.d 1 2215744694 5=4809282039282378 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744694+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_51_l2.1,sc_b1a_51_l3.1,sc_b1a_51_l2.2,sc_b1a_51_l3.2]; decide +kernel
private theorem sc_b1a_51c2 : weightedCost sc_b1a_51.plan sc_b1a_51.d 2 2215744694 5=4813562564488917 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744694+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_51_l4.1,sc_b1a_51_l5.1,sc_b1a_51_l4.2,sc_b1a_51_l5.2]; decide +kernel
private theorem sc_b1a_51c3 : weightedCost sc_b1a_51.plan sc_b1a_51.d 3 2215744694 5=4628647514892542 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744694+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_51_l6.1,sc_b1a_51_l7.1,sc_b1a_51_l6.2,sc_b1a_51_l7.2]; decide +kernel
private theorem sc_b1a_51T : (sc_b1a_51.plan.cap:ℚ)-sc_b1a_51.plan.s*5=2215744694 := by decide +kernel
private theorem sc_b1a_51bound : B6402EndpointBudget.rhs sc_b1a_51.plan 5=(263675315075290899085695430459/134976047425781760000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_51T]
  change (B6402ProfileSecant.vquotLbQ 3559958691 1 1200 210 (1343/256)-B6402EndpointBudget.slope sc_b1a_51.plan*(1343/256))*(2215744694+1)+
    (5*(varsKerDExact 1048575 3554456949 209:ℚ)-1*((gMoment 1048575 3559958691 210:ℚ)-gMoment 1048575 3554456949 209))/_=_
  rw [sc_b1a_51_qL,sc_b1a_51_slope,sc_b1a_51_cof.1,sc_b1a_51_src.2,sc_b1a_51_cof.2]; decide +kernel
private theorem sc_b1a_51_val : target sc_b1a_51.plan sc_b1a_51.d 5=sc_b1a_51r := by
  unfold target; dsimp only
  rw [sc_b1a_51T,sc_b1a_51bound,sc_b1a_51_slope,sc_b1a_51c0,sc_b1a_51c1,sc_b1a_51c2,sc_b1a_51c3]; decide +kernel
private theorem sc_b1a_51_prf : certifies 23 (slab (1343/256) (1679/320)) sc_b1a_51w sc_b1a_51r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_51 : Covers1a (1343/256) (1679/320) := leaf1a sc_b1a_51 sc_b1a_51_valid sc_b1a_51w (BinaryRowFive.checked_as _ _ sc_b1a_51_val sc_b1a_51_prf)
private theorem sc_b1a_52_src : varsKerDExact 1048575 3559817651 210=597731088695483 ∧ gMoment 1048575 3559817651 210=717062554303968076 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_cof : varsKerDExact 1048575 3554315089 209=593174840625470 ∧ gMoment 1048575 3554315089 209=710368529376116730 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_52_qL : B6402ProfileSecant.vquotLbQ 3559817651 1 1200 210 (1679/320) = (763615206235462782169/506160177846681600000) := by
  change ((varsKerDExact 1048575 3559817651 210:ℚ)-varsKerDUpperQ 1048575 ((3559817651:ℚ)-(1679/320)*1048575) 209) / _ = _
  rw [sc_b1a_52_src.1, show ((3559817651:ℚ)-(1679/320)*1048575)=(((227476218179:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 227476218179 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 227476218179 64=20381323118266014059460155 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_52_qR : B6402ProfileSecant.vquotLbQ 3559817651 1 1200 210 (6717/1280) = (12218599462416782582977/8098562845546905600000) := by
  change ((varsKerDExact 1048575 3559817651 210:ℚ)-varsKerDUpperQ 1048575 ((3559817651:ℚ)-(6717/1280)*1048575) 209) / _ = _
  rw [sc_b1a_52_src.1, show ((3559817651:ℚ)-(6717/1280)*1048575)=(((909904663001:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 909904663001 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 909904663001 256=326101014878913102447366515 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_52 : Ticket := ⟨⟨3559817651,5502562,1200,210,0,0,1,2215745744,(1679/320),(6717/1280)⟩,172,4495155131,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_52_valid : soundScalarTicket 20972 sc_b1a_52=true := by decide +kernel
private theorem sc_b1a_52_slope : B6402EndpointBudget.slope sc_b1a_52.plan=(246387308366917/2061584302080000) := by
  change (B6402ProfileSecant.vquotLbQ 3559817651 1 1200 210 (6717/1280)-B6402ProfileSecant.vquotLbQ 3559817651 1 1200 210 (1679/320))/(_-_)=_
  rw [sc_b1a_52_qR,sc_b1a_52_qL]; decide +kernel
private def sc_b1a_52w : Weights := [(0,(5945173897971/1000000)),(1,(594517389797/200000)),(4,(2229440211739/500000)),(5,(1486293474493/1000000)),(6,(534840284943213/160000)),(8,(181466437747587346192497/687194767360000))]
private def sc_b1a_52r : Row := ⟨[(0,(923161198745311/288000)),(1,(801547006547063/240000)),(2,(534840284943213/160000)),(3,(2314323757446271/720000)),(22,(-36395424761955030417021/137438953472000))],(3515377650020391559259751319/1799680632343756800)⟩
private theorem sc_b1a_52c0 : weightedCost sc_b1a_52.plan sc_b1a_52.d 0 2215744694 5=4615805993726555 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744694+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_52_l0.1,sc_b1a_52_l1.1,sc_b1a_52_l0.2,sc_b1a_52_l1.2]; decide +kernel
private theorem sc_b1a_52c1 : weightedCost sc_b1a_52.plan sc_b1a_52.d 1 2215744694 5=4809282039282378 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744694+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_52_l2.1,sc_b1a_52_l3.1,sc_b1a_52_l2.2,sc_b1a_52_l3.2]; decide +kernel
private theorem sc_b1a_52c2 : weightedCost sc_b1a_52.plan sc_b1a_52.d 2 2215744694 5=4813562564488917 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744694+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_52_l4.1,sc_b1a_52_l5.1,sc_b1a_52_l4.2,sc_b1a_52_l5.2]; decide +kernel
private theorem sc_b1a_52c3 : weightedCost sc_b1a_52.plan sc_b1a_52.d 3 2215744694 5=4628647514892542 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744694+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_52_l6.1,sc_b1a_52_l7.1,sc_b1a_52_l6.2,sc_b1a_52_l7.2]; decide +kernel
private theorem sc_b1a_52T : (sc_b1a_52.plan.cap:ℚ)-sc_b1a_52.plan.s*5=2215744694 := by decide +kernel
private theorem sc_b1a_52bound : B6402EndpointBudget.rhs sc_b1a_52.plan 5=(3515377650020391559259751319/1799680632343756800) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_52T]
  change (B6402ProfileSecant.vquotLbQ 3559817651 1 1200 210 (1679/320)-B6402EndpointBudget.slope sc_b1a_52.plan*(1679/320))*(2215744694+1)+
    (5*(varsKerDExact 1048575 3554315089 209:ℚ)-1*((gMoment 1048575 3559817651 210:ℚ)-gMoment 1048575 3554315089 209))/_=_
  rw [sc_b1a_52_qL,sc_b1a_52_slope,sc_b1a_52_cof.1,sc_b1a_52_src.2,sc_b1a_52_cof.2]; decide +kernel
private theorem sc_b1a_52_val : target sc_b1a_52.plan sc_b1a_52.d 5=sc_b1a_52r := by
  unfold target; dsimp only
  rw [sc_b1a_52T,sc_b1a_52bound,sc_b1a_52_slope,sc_b1a_52c0,sc_b1a_52c1,sc_b1a_52c2,sc_b1a_52c3]; decide +kernel
private theorem sc_b1a_52_prf : certifies 23 (slab (1679/320) (6717/1280)) sc_b1a_52w sc_b1a_52r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_52 : Covers1a (1679/320) (6717/1280) := leaf1a sc_b1a_52 sc_b1a_52_valid sc_b1a_52w (BinaryRowFive.checked_as _ _ sc_b1a_52_val sc_b1a_52_prf)
private theorem sc_b1a_53_src : varsKerDExact 1048575 3559676783 210=597682306247951 ∧ gMoment 1048575 3559676783 210=716977242867104332 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_cof : varsKerDExact 1048575 3554173402 209=593126074440440 ∧ gMoment 1048575 3554173402 209=710283380263987425 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_53_qL : B6402ProfileSecant.vquotLbQ 3559676783 1 1200 210 (6717/1280) = (2504649744242632949433997/1660205383337115648000000) := by
  change ((varsKerDExact 1048575 3559676783 210:ℚ)-varsKerDUpperQ 1048575 ((3559676783:ℚ)-(6717/1280)*1048575) 209) / _ = _
  rw [sc_b1a_53_src.1, show ((3559676783:ℚ)-(6717/1280)*1048575)=(((909868600793:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 909868600793 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 909868600793 256=326074359615895558462175603 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_53_qR : B6402ProfileSecant.vquotLbQ 3559676783 1 1200 210 (3359/640) = (626201187802821316815013/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3559676783 210:ℚ)-varsKerDUpperQ 1048575 ((3559676783:ℚ)-(3359/640)*1048575) 209) / _ = _
  rw [sc_b1a_53_src.1, show ((3559676783:ℚ)-(3359/640)*1048575)=(((454934195539:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 454934195539 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 454934195539 128=81518551152231726536087387 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_53 : Ticket := ⟨⟨3559676783,5503381,1200,210,0,0,1,2215745744,(6717/1280),(3359/640)⟩,172,4495186253,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_53_valid : soundScalarTicket 20972 sc_b1a_53=true := by decide +kernel
private theorem sc_b1a_53_slope : B6402EndpointBudget.slope sc_b1a_53.plan=(246377176409759/2061584302080000) := by
  change (B6402ProfileSecant.vquotLbQ 3559676783 1 1200 210 (3359/640)-B6402ProfileSecant.vquotLbQ 3559676783 1 1200 210 (6717/1280))/(_-_)=_
  rw [sc_b1a_53_qR,sc_b1a_53_qL]; decide +kernel
private def sc_b1a_53w : Weights := [(0,(5945173897971/1000000)),(1,(594517389797/200000)),(4,(2229440211739/500000)),(5,(1486293474493/1000000)),(6,(534840284943213/160000)),(8,(181458954470813077600227/687194767360000))]
private def sc_b1a_53r : Row := ⟨[(0,(923161198745311/288000)),(1,(801547006547063/240000)),(2,(534840284943213/160000)),(3,(2314323757446271/720000)),(22,(-36393928106600176698567/137438953472000))],(12009886168322854704082069809857/6148908827174502400000)⟩
private theorem sc_b1a_53c0 : weightedCost sc_b1a_53.plan sc_b1a_53.d 0 2215744694 5=4615805993726555 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744694+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_53_l0.1,sc_b1a_53_l1.1,sc_b1a_53_l0.2,sc_b1a_53_l1.2]; decide +kernel
private theorem sc_b1a_53c1 : weightedCost sc_b1a_53.plan sc_b1a_53.d 1 2215744694 5=4809282039282378 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744694+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_53_l2.1,sc_b1a_53_l3.1,sc_b1a_53_l2.2,sc_b1a_53_l3.2]; decide +kernel
private theorem sc_b1a_53c2 : weightedCost sc_b1a_53.plan sc_b1a_53.d 2 2215744694 5=4813562564488917 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744694+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_53_l4.1,sc_b1a_53_l5.1,sc_b1a_53_l4.2,sc_b1a_53_l5.2]; decide +kernel
private theorem sc_b1a_53c3 : weightedCost sc_b1a_53.plan sc_b1a_53.d 3 2215744694 5=4628647514892542 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744694+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_53_l6.1,sc_b1a_53_l7.1,sc_b1a_53_l6.2,sc_b1a_53_l7.2]; decide +kernel
private theorem sc_b1a_53T : (sc_b1a_53.plan.cap:ℚ)-sc_b1a_53.plan.s*5=2215744694 := by decide +kernel
private theorem sc_b1a_53bound : B6402EndpointBudget.rhs sc_b1a_53.plan 5=(12009886168322854704082069809857/6148908827174502400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_53T]
  change (B6402ProfileSecant.vquotLbQ 3559676783 1 1200 210 (6717/1280)-B6402EndpointBudget.slope sc_b1a_53.plan*(6717/1280))*(2215744694+1)+
    (5*(varsKerDExact 1048575 3554173402 209:ℚ)-1*((gMoment 1048575 3559676783 210:ℚ)-gMoment 1048575 3554173402 209))/_=_
  rw [sc_b1a_53_qL,sc_b1a_53_slope,sc_b1a_53_cof.1,sc_b1a_53_src.2,sc_b1a_53_cof.2]; decide +kernel
private theorem sc_b1a_53_val : target sc_b1a_53.plan sc_b1a_53.d 5=sc_b1a_53r := by
  unfold target; dsimp only
  rw [sc_b1a_53T,sc_b1a_53bound,sc_b1a_53_slope,sc_b1a_53c0,sc_b1a_53c1,sc_b1a_53c2,sc_b1a_53c3]; decide +kernel
private theorem sc_b1a_53_prf : certifies 23 (slab (6717/1280) (3359/640)) sc_b1a_53w sc_b1a_53r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_53 : Covers1a (6717/1280) (3359/640) := leaf1a sc_b1a_53 sc_b1a_53_valid sc_b1a_53w (BinaryRowFive.checked_as _ _ sc_b1a_53_val sc_b1a_53_prf)
private theorem sc_b1a_54_src : varsKerDExact 1048575 3559535915 210=597633523800419 ∧ gMoment 1048575 3559535915 210=716891931430240588 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_cof : varsKerDExact 1048575 3554031715 209=593077308253715 ∧ gMoment 1048575 3554031715 209=710198231148986790 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l0 : rankKerD 1544 210=469479685 ∧ localMoment 1544 210=516652788980 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l1 : rankKerD 1544 209=467396500 ∧ localMoment 1544 209=514197079460 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l2 : rankKerD 1372 210=367677443 ∧ localMoment 1372 210=362539659972 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l3 : rankKerD 1371 209=365506939 ∧ localMoment 1371 209=360027931375 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l4 : rankKerD 1200 210=278330065 ∧ localMoment 1200 210=242602677780 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l5 : rankKerD 1198 209=276157629 ∧ localMoment 1198 209=240244151532 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l6 : rankKerD 1028 210=201437551 ∧ localMoment 1028 210=152557369188 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_l7 : rankKerD 1025 209=199348570 ∧ localMoment 1025 209=150506813085 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_54_qL : B6402ProfileSecant.vquotLbQ 3559535915 1 1200 210 (3359/640) = (626160127379059587632293/415051345834278912000000) := by
  change ((varsKerDExact 1048575 3559535915 210:ℚ)-varsKerDUpperQ 1048575 ((3559535915:ℚ)-(3359/640)*1048575) 209) / _ = _
  rw [sc_b1a_54_src.1, show ((3559535915:ℚ)-(3359/640)*1048575)=(((454916164435:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 454916164435 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 454916164435 128=81511887610512900398953307 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_54_qR : B6402ProfileSecant.vquotLbQ 3559535915 1 1200 210 (6719/1280) = (2504795510110420482185317/1660205383337115648000000) := by
  change ((varsKerDExact 1048575 3559535915 210:ℚ)-varsKerDUpperQ 1048575 ((3559535915:ℚ)-(6719/1280)*1048575) 209) / _ = _
  rw [sc_b1a_54_src.1, show ((3559535915:ℚ)-(6719/1280)*1048575)=(((909832119155:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 209 (by decide) 909832119155 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 209 909832119155 256=326047395441457419464157083 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_54 : Ticket := ⟨⟨3559535915,5504200,1200,210,0,0,1,2215745744,(3359/640),(6719/1280)⟩,172,4495217375,4286,5669790,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_54_valid : soundScalarTicket 20972 sc_b1a_54=true := by decide +kernel
private theorem sc_b1a_54_slope : B6402EndpointBudget.slope sc_b1a_54.plan=(82122348150867/687194767360000) := by
  change (B6402ProfileSecant.vquotLbQ 3559535915 1 1200 210 (6719/1280)-B6402ProfileSecant.vquotLbQ 3559535915 1 1200 210 (3359/640))/(_-_)=_
  rw [sc_b1a_54_qR,sc_b1a_54_qL]; decide +kernel
private def sc_b1a_54w : Weights := [(0,(5945173897971/1000000)),(1,(594517389797/200000)),(4,(2229440211739/500000)),(5,(1486293474493/1000000)),(6,(534840284943213/160000)),(8,(181451471194038809007957/687194767360000))]
private def sc_b1a_54r : Row := ⟨[(0,(923161198745311/288000)),(1,(801547006547063/240000)),(2,(534840284943213/160000)),(3,(2314323757446271/720000)),(22,(-36392431451245322980113/137438953472000))],(36026669267815280498373389097281/18446726481523507200000)⟩
private theorem sc_b1a_54c0 : weightedCost sc_b1a_54.plan sc_b1a_54.d 0 2215744694 5=4615805993726555 := by
  change ((rankKerD 1544 210:ℚ)-rankKerD 1544 209)*(2215744694+1)+5*(rankKerD 1544 209:ℚ)-1*((localMoment 1544 210:ℚ)-localMoment 1544 209)=_
  rw [sc_b1a_54_l0.1,sc_b1a_54_l1.1,sc_b1a_54_l0.2,sc_b1a_54_l1.2]; decide +kernel
private theorem sc_b1a_54c1 : weightedCost sc_b1a_54.plan sc_b1a_54.d 1 2215744694 5=4809282039282378 := by
  change ((rankKerD 1372 210:ℚ)-rankKerD 1371 209)*(2215744694+1)+5*(rankKerD 1371 209:ℚ)-1*((localMoment 1372 210:ℚ)-localMoment 1371 209)=_
  rw [sc_b1a_54_l2.1,sc_b1a_54_l3.1,sc_b1a_54_l2.2,sc_b1a_54_l3.2]; decide +kernel
private theorem sc_b1a_54c2 : weightedCost sc_b1a_54.plan sc_b1a_54.d 2 2215744694 5=4813562564488917 := by
  change ((rankKerD 1200 210:ℚ)-rankKerD 1198 209)*(2215744694+1)+5*(rankKerD 1198 209:ℚ)-1*((localMoment 1200 210:ℚ)-localMoment 1198 209)=_
  rw [sc_b1a_54_l4.1,sc_b1a_54_l5.1,sc_b1a_54_l4.2,sc_b1a_54_l5.2]; decide +kernel
private theorem sc_b1a_54c3 : weightedCost sc_b1a_54.plan sc_b1a_54.d 3 2215744694 5=4628647514892542 := by
  change ((rankKerD 1028 210:ℚ)-rankKerD 1025 209)*(2215744694+1)+5*(rankKerD 1025 209:ℚ)-1*((localMoment 1028 210:ℚ)-localMoment 1025 209)=_
  rw [sc_b1a_54_l6.1,sc_b1a_54_l7.1,sc_b1a_54_l6.2,sc_b1a_54_l7.2]; decide +kernel
private theorem sc_b1a_54T : (sc_b1a_54.plan.cap:ℚ)-sc_b1a_54.plan.s*5=2215744694 := by decide +kernel
private theorem sc_b1a_54bound : B6402EndpointBudget.rhs sc_b1a_54.plan 5=(36026669267815280498373389097281/18446726481523507200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_54T]
  change (B6402ProfileSecant.vquotLbQ 3559535915 1 1200 210 (3359/640)-B6402EndpointBudget.slope sc_b1a_54.plan*(3359/640))*(2215744694+1)+
    (5*(varsKerDExact 1048575 3554031715 209:ℚ)-1*((gMoment 1048575 3559535915 210:ℚ)-gMoment 1048575 3554031715 209))/_=_
  rw [sc_b1a_54_qL,sc_b1a_54_slope,sc_b1a_54_cof.1,sc_b1a_54_src.2,sc_b1a_54_cof.2]; decide +kernel
private theorem sc_b1a_54_val : target sc_b1a_54.plan sc_b1a_54.d 5=sc_b1a_54r := by
  unfold target; dsimp only
  rw [sc_b1a_54T,sc_b1a_54bound,sc_b1a_54_slope,sc_b1a_54c0,sc_b1a_54c1,sc_b1a_54c2,sc_b1a_54c3]; decide +kernel
private theorem sc_b1a_54_prf : certifies 23 (slab (3359/640) (6719/1280)) sc_b1a_54w sc_b1a_54r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_54 : Covers1a (3359/640) (6719/1280) := leaf1a sc_b1a_54 sc_b1a_54_valid sc_b1a_54w (BinaryRowFive.checked_as _ _ sc_b1a_54_val sc_b1a_54_prf)
private theorem sc_b1a_55_src : varsKerDExact 1048575 5339092571 315=2014944025999961 ∧ gMoment 1048575 5339092571 315=3625917834651152770 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_cof : varsKerDExact 1048575 5333587552 314=2004689854293756 ∧ gMoment 1048575 5333587552 314=3603313018301598003 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_55_qL : B6402ProfileSecant.vquotLbQ 5339092571 1 1800 315 (6719/1280) = (1127384865042906059753767/747092422501702041600000) := by
  change ((varsKerDExact 1048575 5339092571 315:ℚ)-varsKerDUpperQ 1048575 ((5339092571:ℚ)-(6719/1280)*1048575) 314) / _ = _
  rw [sc_b1a_55_src.1, show ((5339092571:ℚ)-(6719/1280)*1048575)=(((1365398623091:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365398623091 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365398623091 256=1102089212216183958844936765 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_55_qR : B6402ProfileSecant.vquotLbQ 5339092571 1 1800 315 (21/4) = (55051498840172846171/36479122192465920000) := by
  change ((varsKerDExact 1048575 5339092571 315:ℚ)-varsKerDUpperQ 1048575 ((5339092571:ℚ)-(21/4)*1048575) 314) / _ = _
  rw [sc_b1a_55_src.1, show ((5339092571:ℚ)-(21/4)*1048575)=(((21334350209:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 21334350209 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 21334350209 4=269064663833048044359325 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_55 : Ticket := ⟨⟨5339092571,5505019,1800,315,0,0,1,1909891520,(6719/1280),(21/4)⟩,258,6742872746,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_55_valid : soundScalarTicket 20972 sc_b1a_55=true := by decide +kernel
private theorem sc_b1a_55_slope : B6402EndpointBudget.slope sc_b1a_55.plan=(554969075760197/4638564679680000) := by
  change (B6402ProfileSecant.vquotLbQ 5339092571 1 1800 315 (21/4)-B6402ProfileSecant.vquotLbQ 5339092571 1 1800 315 (6719/1280))/(_-_)=_
  rw [sc_b1a_55_qR,sc_b1a_55_qL]; decide +kernel
private def sc_b1a_55w : Weights := [(0,(6462360848287/1000000)),(1,(3231180424143/1000000)),(4,(969354127243/200000)),(5,(201948776509/125000)),(6,(3112556731873661/1080000)),(8,(58676825103414592331897/257698037760000))]
private def sc_b1a_55r : Row := ⟨[(0,(1118738756389429/405000)),(1,(9327201171046759/3240000)),(2,(3112556731873661/1080000)),(3,(4490658470672333/1620000)),(22,(-58884992118628475404409/257698037760000))],(654722490997792050438898345949/389110636719636480000)⟩
private theorem sc_b1a_55c0 : weightedCost sc_b1a_55.plan sc_b1a_55.d 0 1909889945 5=8949910051115432 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889945+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_55_l0.1,sc_b1a_55_l1.1,sc_b1a_55_l0.2,sc_b1a_55_l1.2]; decide +kernel
private theorem sc_b1a_55c1 : weightedCost sc_b1a_55.plan sc_b1a_55.d 1 1909889945 5=9327201171046759 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889945+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_55_l2.1,sc_b1a_55_l3.1,sc_b1a_55_l2.2,sc_b1a_55_l3.2]; decide +kernel
private theorem sc_b1a_55c2 : weightedCost sc_b1a_55.plan sc_b1a_55.d 2 1909889945 5=9337670195620983 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889945+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_55_l4.1,sc_b1a_55_l5.1,sc_b1a_55_l4.2,sc_b1a_55_l5.2]; decide +kernel
private theorem sc_b1a_55c3 : weightedCost sc_b1a_55.plan sc_b1a_55.d 3 1909889945 5=8981316941344666 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889945+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_55_l6.1,sc_b1a_55_l7.1,sc_b1a_55_l6.2,sc_b1a_55_l7.2]; decide +kernel
private theorem sc_b1a_55T : (sc_b1a_55.plan.cap:ℚ)-sc_b1a_55.plan.s*5=1909889945 := by decide +kernel
private theorem sc_b1a_55bound : B6402EndpointBudget.rhs sc_b1a_55.plan 5=(654722490997792050438898345949/389110636719636480000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_55T]
  change (B6402ProfileSecant.vquotLbQ 5339092571 1 1800 315 (6719/1280)-B6402EndpointBudget.slope sc_b1a_55.plan*(6719/1280))*(1909889945+1)+
    (5*(varsKerDExact 1048575 5333587552 314:ℚ)-1*((gMoment 1048575 5339092571 315:ℚ)-gMoment 1048575 5333587552 314))/_=_
  rw [sc_b1a_55_qL,sc_b1a_55_slope,sc_b1a_55_cof.1,sc_b1a_55_src.2,sc_b1a_55_cof.2]; decide +kernel
private theorem sc_b1a_55_val : target sc_b1a_55.plan sc_b1a_55.d 5=sc_b1a_55r := by
  unfold target; dsimp only
  rw [sc_b1a_55T,sc_b1a_55bound,sc_b1a_55_slope,sc_b1a_55c0,sc_b1a_55c1,sc_b1a_55c2,sc_b1a_55c3]; decide +kernel
private theorem sc_b1a_55_prf : certifies 23 (slab (6719/1280) (21/4)) sc_b1a_55w sc_b1a_55r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_55 : Covers1a (6719/1280) (21/4) := leaf1a sc_b1a_55 sc_b1a_55_valid sc_b1a_55w (BinaryRowFive.checked_as _ _ sc_b1a_55_val sc_b1a_55_prf)
private theorem sc_b1a_56_src : varsKerDExact 1048575 5338881269 315=2014779536478947 ∧ gMoment 1048575 5338881269 315=3625486331799275218 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_cof : varsKerDExact 1048575 5333375431 314=2004525400699362 ∧ gMoment 1048575 5333375431 314=3602882061193411752 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_56_qL : B6402ProfileSecant.vquotLbQ 5338881269 1 1800 315 (21/4) = (1376197020367429296851/911978054811648000000) := by
  change ((varsKerDExact 1048575 5338881269 315:ℚ)-varsKerDUpperQ 1048575 ((5338881269:ℚ)-(21/4)*1048575) 314) / _ = _
  rw [sc_b1a_56_src.1, show ((5338881269:ℚ)-(21/4)*1048575)=(((21333505001:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 21333505001 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 21333505001 4=269042676894949287570349 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_56_qR : B6402ProfileSecant.vquotLbQ 5338881269 1 1800 315 (6721/1280) = (5637252137117855140453571/3735462112508510208000000) := by
  change ((varsKerDExact 1048575 5338881269 315:ℚ)-varsKerDUpperQ 1048575 ((5338881269:ℚ)-(6721/1280)*1048575) 314) / _ = _
  rw [sc_b1a_56_src.1, show ((5338881269:ℚ)-(6721/1280)*1048575)=(((1365344110349:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365344110349 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365344110349 256=1101998455420019417147597629 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_56 : Ticket := ⟨⟨5338881269,5505838,1800,315,0,0,1,1909891520,(21/4),(6721/1280)⟩,258,6742919429,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_56_valid : soundScalarTicket 20972 sc_b1a_56=true := by decide +kernel
private theorem sc_b1a_56_slope : B6402EndpointBudget.slope sc_b1a_56.plan=(1479856812509/12369505812480) := by
  change (B6402ProfileSecant.vquotLbQ 5338881269 1 1800 315 (6721/1280)-B6402ProfileSecant.vquotLbQ 5338881269 1 1800 315 (21/4))/(_-_)=_
  rw [sc_b1a_56_qR,sc_b1a_56_qL]; decide +kernel
private def sc_b1a_56w : Weights := [(0,(6462360848287/1000000)),(1,(3231180424143/1000000)),(4,(969354127243/200000)),(5,(201948776509/125000)),(6,(3112556731873661/1080000)),(8,(19558136326390831576621/85899345920000))]
private def sc_b1a_56r : Row := ⟨[(0,(1118738756389429/405000)),(1,(9327201171046759/3240000)),(2,(3112556731873661/1080000)),(3,(4490658470672333/1620000)),(22,(-157020202651697007473/687194767360))],(16366698428887333568743623384299/9727765917990912000000)⟩
private theorem sc_b1a_56c0 : weightedCost sc_b1a_56.plan sc_b1a_56.d 0 1909889945 5=8949910051115432 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889945+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_56_l0.1,sc_b1a_56_l1.1,sc_b1a_56_l0.2,sc_b1a_56_l1.2]; decide +kernel
private theorem sc_b1a_56c1 : weightedCost sc_b1a_56.plan sc_b1a_56.d 1 1909889945 5=9327201171046759 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889945+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_56_l2.1,sc_b1a_56_l3.1,sc_b1a_56_l2.2,sc_b1a_56_l3.2]; decide +kernel
private theorem sc_b1a_56c2 : weightedCost sc_b1a_56.plan sc_b1a_56.d 2 1909889945 5=9337670195620983 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889945+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_56_l4.1,sc_b1a_56_l5.1,sc_b1a_56_l4.2,sc_b1a_56_l5.2]; decide +kernel
private theorem sc_b1a_56c3 : weightedCost sc_b1a_56.plan sc_b1a_56.d 3 1909889945 5=8981316941344666 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889945+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_56_l6.1,sc_b1a_56_l7.1,sc_b1a_56_l6.2,sc_b1a_56_l7.2]; decide +kernel
private theorem sc_b1a_56T : (sc_b1a_56.plan.cap:ℚ)-sc_b1a_56.plan.s*5=1909889945 := by decide +kernel
private theorem sc_b1a_56bound : B6402EndpointBudget.rhs sc_b1a_56.plan 5=(16366698428887333568743623384299/9727765917990912000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_56T]
  change (B6402ProfileSecant.vquotLbQ 5338881269 1 1800 315 (21/4)-B6402EndpointBudget.slope sc_b1a_56.plan*(21/4))*(1909889945+1)+
    (5*(varsKerDExact 1048575 5333375431 314:ℚ)-1*((gMoment 1048575 5338881269 315:ℚ)-gMoment 1048575 5333375431 314))/_=_
  rw [sc_b1a_56_qL,sc_b1a_56_slope,sc_b1a_56_cof.1,sc_b1a_56_src.2,sc_b1a_56_cof.2]; decide +kernel
private theorem sc_b1a_56_val : target sc_b1a_56.plan sc_b1a_56.d 5=sc_b1a_56r := by
  unfold target; dsimp only
  rw [sc_b1a_56T,sc_b1a_56bound,sc_b1a_56_slope,sc_b1a_56c0,sc_b1a_56c1,sc_b1a_56c2,sc_b1a_56c3]; decide +kernel
private theorem sc_b1a_56_prf : certifies 23 (slab (21/4) (6721/1280)) sc_b1a_56w sc_b1a_56r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_56 : Covers1a (21/4) (6721/1280) := leaf1a sc_b1a_56 sc_b1a_56_valid sc_b1a_56w (BinaryRowFive.checked_as _ _ sc_b1a_56_val sc_b1a_56_prf)
private theorem sc_b1a_57_src : varsKerDExact 1048575 5338669709 315=2014614846116027 ∧ gMoment 1048575 5338669709 315=3625054302081888658 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_cof : varsKerDExact 1048575 5333163051 314=2004360746308202 ∧ gMoment 1048575 5333163051 314=3602450577889308852 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_57_qL : B6402ProfileSecant.vquotLbQ 5338669709 1 1800 315 (6721/1280) = (5636877496895891459173571/3735462112508510208000000) := by
  change ((varsKerDExact 1048575 5338669709 315:ℚ)-varsKerDUpperQ 1048575 ((5338669709:ℚ)-(6721/1280)*1048575) 314) / _ = _
  rw [sc_b1a_57_src.1, show ((5338669709:ℚ)-(6721/1280)*1048575)=(((1365289950989:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365289950989 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365289950989 256=1101908290662079967127245629 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_57_qR : B6402ProfileSecant.vquotLbQ 5338669709 1 1800 315 (3361/640) = (1409306656061256727671299/933865528127127552000000) := by
  change ((varsKerDExact 1048575 5338669709 315:ℚ)-varsKerDUpperQ 1048575 ((5338669709:ℚ)-(3361/640)*1048575) 314) / _ = _
  rw [sc_b1a_57_src.1, show ((5338669709:ℚ)-(3361/640)*1048575)=(((682644870637:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 682644870637 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 682644870637 128=275476985383682707918933501 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_57 : Ticket := ⟨⟨5338669709,5506658,1800,315,0,0,1,1909891520,(6721/1280),(3361/640)⟩,258,6742966169,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_57_valid : soundScalarTicket 20972 sc_b1a_57=true := by decide +kernel
private theorem sc_b1a_57_slope : B6402EndpointBudget.slope sc_b1a_57.plan=(22196940237017/185542587187200) := by
  change (B6402ProfileSecant.vquotLbQ 5338669709 1 1800 315 (3361/640)-B6402ProfileSecant.vquotLbQ 5338669709 1 1800 315 (6721/1280))/(_-_)=_
  rw [sc_b1a_57_qR,sc_b1a_57_qL]; decide +kernel
private def sc_b1a_57w : Weights := [(0,(6462360848287/1000000)),(1,(3231180424143/1000000)),(4,(969354127243/200000)),(5,(201948776509/125000)),(6,(3112556731873661/1080000)),(8,(58671989916232818776213/257698037760000))]
private def sc_b1a_57r : Row := ⟨[(0,(1118738756389429/405000)),(1,(9327201171046759/3240000)),(2,(3112556731873661/1080000)),(3,(4490658470672333/1620000)),(22,(-2355206277257868073949/10307921510400))],(174563355454673923095018765426481/103762836458569728000000)⟩
private theorem sc_b1a_57c0 : weightedCost sc_b1a_57.plan sc_b1a_57.d 0 1909889945 5=8949910051115432 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889945+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_57_l0.1,sc_b1a_57_l1.1,sc_b1a_57_l0.2,sc_b1a_57_l1.2]; decide +kernel
private theorem sc_b1a_57c1 : weightedCost sc_b1a_57.plan sc_b1a_57.d 1 1909889945 5=9327201171046759 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889945+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_57_l2.1,sc_b1a_57_l3.1,sc_b1a_57_l2.2,sc_b1a_57_l3.2]; decide +kernel
private theorem sc_b1a_57c2 : weightedCost sc_b1a_57.plan sc_b1a_57.d 2 1909889945 5=9337670195620983 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889945+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_57_l4.1,sc_b1a_57_l5.1,sc_b1a_57_l4.2,sc_b1a_57_l5.2]; decide +kernel
private theorem sc_b1a_57c3 : weightedCost sc_b1a_57.plan sc_b1a_57.d 3 1909889945 5=8981316941344666 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889945+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_57_l6.1,sc_b1a_57_l7.1,sc_b1a_57_l6.2,sc_b1a_57_l7.2]; decide +kernel
private theorem sc_b1a_57T : (sc_b1a_57.plan.cap:ℚ)-sc_b1a_57.plan.s*5=1909889945 := by decide +kernel
private theorem sc_b1a_57bound : B6402EndpointBudget.rhs sc_b1a_57.plan 5=(174563355454673923095018765426481/103762836458569728000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_57T]
  change (B6402ProfileSecant.vquotLbQ 5338669709 1 1800 315 (6721/1280)-B6402EndpointBudget.slope sc_b1a_57.plan*(6721/1280))*(1909889945+1)+
    (5*(varsKerDExact 1048575 5333163051 314:ℚ)-1*((gMoment 1048575 5338669709 315:ℚ)-gMoment 1048575 5333163051 314))/_=_
  rw [sc_b1a_57_qL,sc_b1a_57_slope,sc_b1a_57_cof.1,sc_b1a_57_src.2,sc_b1a_57_cof.2]; decide +kernel
private theorem sc_b1a_57_val : target sc_b1a_57.plan sc_b1a_57.d 5=sc_b1a_57r := by
  unfold target; dsimp only
  rw [sc_b1a_57T,sc_b1a_57bound,sc_b1a_57_slope,sc_b1a_57c0,sc_b1a_57c1,sc_b1a_57c2,sc_b1a_57c3]; decide +kernel
private theorem sc_b1a_57_prf : certifies 23 (slab (6721/1280) (3361/640)) sc_b1a_57w sc_b1a_57r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_57 : Covers1a (6721/1280) (3361/640) := leaf1a sc_b1a_57 sc_b1a_57_valid sc_b1a_57w (BinaryRowFive.checked_as _ _ sc_b1a_57_val sc_b1a_57_prf)
private theorem sc_b1a_58_src : varsKerDExact 1048575 5338458407 315=2014450356595013 ∧ gMoment 1048575 5338458407 315=3624622799230011106 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_cof : varsKerDExact 1048575 5332950930 314=2004196308680788 ∧ gMoment 1048575 5332950930 314=3602019701982713489 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_58_qL : B6402ProfileSecant.vquotLbQ 5338458407 1 1800 315 (3361/640) = (56368487433664475319419/37354621125085102080000) := by
  change ((varsKerDExact 1048575 5338458407 315:ℚ)-varsKerDUpperQ 1048575 ((5338458407:ℚ)-(3361/640)*1048575) 314) / _ = _
  rw [sc_b1a_58_src.1, show ((5338458407:ℚ)-(3361/640)*1048575)=(((682617823981:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 682617823981 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 682617823981 128=275454472607837048549705725 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_58_qR : B6402ProfileSecant.vquotLbQ 5338458407 1 1800 315 (6723/1280) = (1127439571277855714972767/747092422501702041600000) := by
  change ((varsKerDExact 1048575 5338458407 315:ℚ)-varsKerDUpperQ 1048575 ((5338458407:ℚ)-(6723/1280)*1048575) 314) / _ = _
  rw [sc_b1a_58_src.1, show ((5338458407:ℚ)-(6723/1280)*1048575)=(((1365235438247:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365235438247 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365235438247 256=1101817541318325363155900965 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_58 : Ticket := ⟨⟨5338458407,5507477,1800,315,0,0,1,1909891520,(3361/640),(6723/1280)⟩,258,6743012852,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_58_valid : soundScalarTicket 20972 sc_b1a_58=true := by decide +kernel
private theorem sc_b1a_58_slope : B6402EndpointBudget.slope sc_b1a_58.plan=(184966911618701/1546188226560000) := by
  change (B6402ProfileSecant.vquotLbQ 5338458407 1 1800 315 (6723/1280)-B6402ProfileSecant.vquotLbQ 5338458407 1 1800 315 (3361/640))/(_-_)=_
  rw [sc_b1a_58_qR,sc_b1a_58_qL]; decide +kernel
private def sc_b1a_58w : Weights := [(0,(6462360848287/1000000)),(1,(3231180424143/1000000)),(4,(969354127243/200000)),(5,(201948776509/125000)),(6,(3112556731873661/1080000)),(8,(19556524597330240391393/85899345920000))]
private def sc_b1a_58r : Row := ⟨[(0,(1118738756389429/405000)),(1,(9327201171046759/3240000)),(2,(3112556731873661/1080000)),(3,(4490658470672333/1620000)),(22,(-19625913602401534748897/85899345920000))],(34909683391558959587700797485111/20752567291713945600000)⟩
private theorem sc_b1a_58c0 : weightedCost sc_b1a_58.plan sc_b1a_58.d 0 1909889945 5=8949910051115432 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889945+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_58_l0.1,sc_b1a_58_l1.1,sc_b1a_58_l0.2,sc_b1a_58_l1.2]; decide +kernel
private theorem sc_b1a_58c1 : weightedCost sc_b1a_58.plan sc_b1a_58.d 1 1909889945 5=9327201171046759 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889945+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_58_l2.1,sc_b1a_58_l3.1,sc_b1a_58_l2.2,sc_b1a_58_l3.2]; decide +kernel
private theorem sc_b1a_58c2 : weightedCost sc_b1a_58.plan sc_b1a_58.d 2 1909889945 5=9337670195620983 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889945+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_58_l4.1,sc_b1a_58_l5.1,sc_b1a_58_l4.2,sc_b1a_58_l5.2]; decide +kernel
private theorem sc_b1a_58c3 : weightedCost sc_b1a_58.plan sc_b1a_58.d 3 1909889945 5=8981316941344666 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889945+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_58_l6.1,sc_b1a_58_l7.1,sc_b1a_58_l6.2,sc_b1a_58_l7.2]; decide +kernel
private theorem sc_b1a_58T : (sc_b1a_58.plan.cap:ℚ)-sc_b1a_58.plan.s*5=1909889945 := by decide +kernel
private theorem sc_b1a_58bound : B6402EndpointBudget.rhs sc_b1a_58.plan 5=(34909683391558959587700797485111/20752567291713945600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_58T]
  change (B6402ProfileSecant.vquotLbQ 5338458407 1 1800 315 (3361/640)-B6402EndpointBudget.slope sc_b1a_58.plan*(3361/640))*(1909889945+1)+
    (5*(varsKerDExact 1048575 5332950930 314:ℚ)-1*((gMoment 1048575 5338458407 315:ℚ)-gMoment 1048575 5332950930 314))/_=_
  rw [sc_b1a_58_qL,sc_b1a_58_slope,sc_b1a_58_cof.1,sc_b1a_58_src.2,sc_b1a_58_cof.2]; decide +kernel
private theorem sc_b1a_58_val : target sc_b1a_58.plan sc_b1a_58.d 5=sc_b1a_58r := by
  unfold target; dsimp only
  rw [sc_b1a_58T,sc_b1a_58bound,sc_b1a_58_slope,sc_b1a_58c0,sc_b1a_58c1,sc_b1a_58c2,sc_b1a_58c3]; decide +kernel
private theorem sc_b1a_58_prf : certifies 23 (slab (3361/640) (6723/1280)) sc_b1a_58w sc_b1a_58r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_58 : Covers1a (3361/640) (6723/1280) := leaf1a sc_b1a_58 sc_b1a_58_valid sc_b1a_58w (BinaryRowFive.checked_as _ _ sc_b1a_58_val sc_b1a_58_prf)
private theorem sc_b1a_59_src : varsKerDExact 1048575 5338247105 315=2014285874667637 ∧ gMoment 1048575 5338247105 315=3624191335037344612 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_cof : varsKerDExact 1048575 5332738809 314=2004031888495452 ∧ gMoment 1048575 5332738809 314=3601588914792996226 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_59_qL : B6402ProfileSecant.vquotLbQ 5338247105 1 1800 315 (6723/1280) = (5636820454865684777961947/3735462112508510208000000) := by
  change ((varsKerDExact 1048575 5338247105 315:ℚ)-varsKerDUpperQ 1048575 ((5338247105:ℚ)-(6723/1280)*1048575) 314) / _ = _
  rw [sc_b1a_59_src.1, show ((5338247105:ℚ)-(6723/1280)*1048575)=(((1365181344935:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365181344935 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365181344935 256=1101727493910230397904713253 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_59_qR : B6402ProfileSecant.vquotLbQ 5338247105 1 1800 315 (1681/320) = (352323097097638213268387/233466382031781888000000) := by
  change ((varsKerDExact 1048575 5338247105 315:ℚ)-varsKerDUpperQ 1048575 ((5338247105:ℚ)-(1681/320)*1048575) 314) / _ = _
  rw [sc_b1a_59_src.1, show ((5338247105:ℚ)-(1681/320)*1048575)=(((341295283805:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 341295283805 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 341295283805 64=68857946550720866954398813 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_59 : Ticket := ⟨⟨5338247105,5508296,1800,315,0,0,1,1909891520,(6723/1280),(1681/320)⟩,258,6743059535,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_59_valid : soundScalarTicket 20972 sc_b1a_59=true := by decide +kernel
private theorem sc_b1a_59_slope : B6402EndpointBudget.slope sc_b1a_59.plan=(554877963786781/4638564679680000) := by
  change (B6402ProfileSecant.vquotLbQ 5338247105 1 1800 315 (1681/320)-B6402ProfileSecant.vquotLbQ 5338247105 1 1800 315 (6723/1280))/(_-_)=_
  rw [sc_b1a_59_qR,sc_b1a_59_qL]; decide +kernel
private def sc_b1a_59w : Weights := [(0,(6462360848287/1000000)),(1,(3231180424143/1000000)),(4,(969354127243/200000)),(5,(201948776509/125000)),(6,(3112556731873661/1080000)),(8,(11733431533549724714429/51539607552000))]
private def sc_b1a_59r : Row := ⟨[(0,(1118738756389429/405000)),(1,(9327201171046759/3240000)),(2,(3112556731873661/1080000)),(3,(4490658470672333/1620000)),(22,(-58875324682962506644657/257698037760000))],(9696305814039296161729918949899/5764602025476096000000)⟩
private theorem sc_b1a_59c0 : weightedCost sc_b1a_59.plan sc_b1a_59.d 0 1909889945 5=8949910051115432 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889945+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_59_l0.1,sc_b1a_59_l1.1,sc_b1a_59_l0.2,sc_b1a_59_l1.2]; decide +kernel
private theorem sc_b1a_59c1 : weightedCost sc_b1a_59.plan sc_b1a_59.d 1 1909889945 5=9327201171046759 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889945+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_59_l2.1,sc_b1a_59_l3.1,sc_b1a_59_l2.2,sc_b1a_59_l3.2]; decide +kernel
private theorem sc_b1a_59c2 : weightedCost sc_b1a_59.plan sc_b1a_59.d 2 1909889945 5=9337670195620983 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889945+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_59_l4.1,sc_b1a_59_l5.1,sc_b1a_59_l4.2,sc_b1a_59_l5.2]; decide +kernel
private theorem sc_b1a_59c3 : weightedCost sc_b1a_59.plan sc_b1a_59.d 3 1909889945 5=8981316941344666 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889945+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_59_l6.1,sc_b1a_59_l7.1,sc_b1a_59_l6.2,sc_b1a_59_l7.2]; decide +kernel
private theorem sc_b1a_59T : (sc_b1a_59.plan.cap:ℚ)-sc_b1a_59.plan.s*5=1909889945 := by decide +kernel
private theorem sc_b1a_59bound : B6402EndpointBudget.rhs sc_b1a_59.plan 5=(9696305814039296161729918949899/5764602025476096000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_59T]
  change (B6402ProfileSecant.vquotLbQ 5338247105 1 1800 315 (6723/1280)-B6402EndpointBudget.slope sc_b1a_59.plan*(6723/1280))*(1909889945+1)+
    (5*(varsKerDExact 1048575 5332738809 314:ℚ)-1*((gMoment 1048575 5338247105 315:ℚ)-gMoment 1048575 5332738809 314))/_=_
  rw [sc_b1a_59_qL,sc_b1a_59_slope,sc_b1a_59_cof.1,sc_b1a_59_src.2,sc_b1a_59_cof.2]; decide +kernel
private theorem sc_b1a_59_val : target sc_b1a_59.plan sc_b1a_59.d 5=sc_b1a_59r := by
  unfold target; dsimp only
  rw [sc_b1a_59T,sc_b1a_59bound,sc_b1a_59_slope,sc_b1a_59c0,sc_b1a_59c1,sc_b1a_59c2,sc_b1a_59c3]; decide +kernel
private theorem sc_b1a_59_prf : certifies 23 (slab (6723/1280) (1681/320)) sc_b1a_59w sc_b1a_59r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_59 : Covers1a (6723/1280) (1681/320) := leaf1a sc_b1a_59 sc_b1a_59_valid sc_b1a_59w (BinaryRowFive.checked_as _ _ sc_b1a_59_val sc_b1a_59_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b1a_45

section Sec_sc_b1a_60
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers1a slab target
private theorem sc_b1a_60_src : varsKerDExact 1048575 5338035803 315=2014121418532339 ∧ gMoment 1048575 5338035803 315=3623760002152147216 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_cof : varsKerDExact 1048575 5332526688 314=2003867468312659 ∧ gMoment 1048575 5332526688 314=3601158127609743269 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_60_qL : B6402ProfileSecant.vquotLbQ 5338035803 1 1800 315 (1681/320) = (352300164755140979091107/233466382031781888000000) := by
  change ((varsKerDExact 1048575 5338035803 315:ℚ)-varsKerDUpperQ 1048575 ((5338035803:ℚ)-(1681/320)*1048575) 314) / _ = _
  rw [sc_b1a_60_src.1, show ((5338035803:ℚ)-(1681/320)*1048575)=(((341281760477:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 341281760477 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 341281760477 64=68852318818670411140307293 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_60_qR : B6402ProfileSecant.vquotLbQ 5338035803 1 1800 315 (1345/256) = (5637151720452477891200267/3735462112508510208000000) := by
  change ((varsKerDExact 1048575 5338035803 315:ℚ)-varsKerDUpperQ 1048575 ((5338035803:ℚ)-(1345/256)*1048575) 314) / _ = _
  rw [sc_b1a_60_src.1, show ((5338035803:ℚ)-(1345/256)*1048575)=(((1365126832193:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365126832193 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365126832193 256=1101636752014356356019174133 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_60 : Ticket := ⟨⟨5338035803,5509115,1800,315,0,0,1,1909891520,(1681/320),(1345/256)⟩,258,6743106218,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_60_valid : soundScalarTicket 20972 sc_b1a_60=true := by decide +kernel
private theorem sc_b1a_60_slope : B6402EndpointBudget.slope sc_b1a_60.plan=(554855192717459/4638564679680000) := by
  change (B6402ProfileSecant.vquotLbQ 5338035803 1 1800 315 (1345/256)-B6402ProfileSecant.vquotLbQ 5338035803 1 1800 315 (1681/320))/(_-_)=_
  rw [sc_b1a_60_qR,sc_b1a_60_qL]; decide +kernel
private def sc_b1a_60w : Weights := [(0,(6462360848287/1000000)),(1,(3231180424143/1000000)),(4,(969354127243/200000)),(5,(201948776509/125000)),(6,(3112556731873661/1080000)),(8,(58664741543506525970111/257698037760000))]
private def sc_b1a_60r : Row := ⟨[(0,(1118738756389429/405000)),(1,(9327201171046759/3240000)),(2,(3112556731873661/1080000)),(3,(4490658470672333/1620000)),(22,(-58872908558720409042623/257698037760000))],(29086524885061732292942895014327/17293806076428288000000)⟩
private theorem sc_b1a_60c0 : weightedCost sc_b1a_60.plan sc_b1a_60.d 0 1909889945 5=8949910051115432 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889945+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_60_l0.1,sc_b1a_60_l1.1,sc_b1a_60_l0.2,sc_b1a_60_l1.2]; decide +kernel
private theorem sc_b1a_60c1 : weightedCost sc_b1a_60.plan sc_b1a_60.d 1 1909889945 5=9327201171046759 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889945+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_60_l2.1,sc_b1a_60_l3.1,sc_b1a_60_l2.2,sc_b1a_60_l3.2]; decide +kernel
private theorem sc_b1a_60c2 : weightedCost sc_b1a_60.plan sc_b1a_60.d 2 1909889945 5=9337670195620983 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889945+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_60_l4.1,sc_b1a_60_l5.1,sc_b1a_60_l4.2,sc_b1a_60_l5.2]; decide +kernel
private theorem sc_b1a_60c3 : weightedCost sc_b1a_60.plan sc_b1a_60.d 3 1909889945 5=8981316941344666 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889945+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_60_l6.1,sc_b1a_60_l7.1,sc_b1a_60_l6.2,sc_b1a_60_l7.2]; decide +kernel
private theorem sc_b1a_60T : (sc_b1a_60.plan.cap:ℚ)-sc_b1a_60.plan.s*5=1909889945 := by decide +kernel
private theorem sc_b1a_60bound : B6402EndpointBudget.rhs sc_b1a_60.plan 5=(29086524885061732292942895014327/17293806076428288000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_60T]
  change (B6402ProfileSecant.vquotLbQ 5338035803 1 1800 315 (1681/320)-B6402EndpointBudget.slope sc_b1a_60.plan*(1681/320))*(1909889945+1)+
    (5*(varsKerDExact 1048575 5332526688 314:ℚ)-1*((gMoment 1048575 5338035803 315:ℚ)-gMoment 1048575 5332526688 314))/_=_
  rw [sc_b1a_60_qL,sc_b1a_60_slope,sc_b1a_60_cof.1,sc_b1a_60_src.2,sc_b1a_60_cof.2]; decide +kernel
private theorem sc_b1a_60_val : target sc_b1a_60.plan sc_b1a_60.d 5=sc_b1a_60r := by
  unfold target; dsimp only
  rw [sc_b1a_60T,sc_b1a_60bound,sc_b1a_60_slope,sc_b1a_60c0,sc_b1a_60c1,sc_b1a_60c2,sc_b1a_60c3]; decide +kernel
private theorem sc_b1a_60_prf : certifies 23 (slab (1681/320) (1345/256)) sc_b1a_60w sc_b1a_60r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_60 : Covers1a (1681/320) (1345/256) := leaf1a sc_b1a_60 sc_b1a_60_valid sc_b1a_60w (BinaryRowFive.checked_as _ _ sc_b1a_60_val sc_b1a_60_prf)
private theorem sc_b1a_61_src : varsKerDExact 1048575 5337824501 315=2013956962397041 ∧ gMoment 1048575 5337824501 315=3623328669266949820 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_cof : varsKerDExact 1048575 5332314567 314=2003703048127323 ∧ gMoment 1048575 5332314567 314=3600727340420026006 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_61_qL : B6402ProfileSecant.vquotLbQ 5337824501 1 1800 315 (1345/256) = (1127356221536969983728079/747092422501702041600000) := by
  change ((varsKerDExact 1048575 5337824501 315:ℚ)-varsKerDUpperQ 1048575 ((5337824501:ℚ)-(1345/256)*1048575) 314) / _ = _
  rw [sc_b1a_61_src.1, show ((5337824501:ℚ)-(1345/256)*1048575)=(((1365072738881:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365072738881 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365072738881 256=1101546711996836735219433205 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_61_qR : B6402ProfileSecant.vquotLbQ 5337824501 1 1800 315 (3363/640) = (281856508886438386789663/186773105625425510400000) := by
  change ((varsKerDExact 1048575 5337824501 315:ℚ)-varsKerDUpperQ 1048575 ((5337824501:ℚ)-(3363/640)*1048575) 314) / _ = _
  rw [sc_b1a_61_src.1, show ((5337824501:ℚ)-(3363/640)*1048575)=(((682536264583:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 682536264583 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 682536264583 128=275386590731698204350570085 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_61 : Ticket := ⟨⟨5337824501,5509934,1800,315,0,0,1,1909891508,(1345/256),(3363/640)⟩,258,6743152901,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_61_valid : soundScalarTicket 20972 sc_b1a_61=true := by decide +kernel
private theorem sc_b1a_61_slope : B6402EndpointBudget.slope sc_b1a_61.plan=(20549348949931/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 5337824501 1 1800 315 (3363/640)-B6402ProfileSecant.vquotLbQ 5337824501 1 1800 315 (1345/256))/(_-_)=_
  rw [sc_b1a_61_qR,sc_b1a_61_qL]; decide +kernel
private def sc_b1a_61w : Weights := [(0,(6462360807679/1000000)),(1,(3231180403839/1000000)),(4,(4846770605759/1000000)),(5,(5048719381/3125)),(6,(3112556712317197/1080000)),(8,(19554108350228073753837/85899345920000))]
private def sc_b1a_61r : Row := ⟨[(0,(2237477498720597/810000)),(1,(9327201112443151/3240000)),(2,(3112556712317197/1080000)),(3,(898131688491427/324000)),(22,(-19623497354863343447277/85899345920000))],(104702758552444535342863479855563/62257701875141836800000)⟩
private theorem sc_b1a_61c0 : weightedCost sc_b1a_61.plan sc_b1a_61.d 0 1909889933 5=8949909994882388 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889933+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_61_l0.1,sc_b1a_61_l1.1,sc_b1a_61_l0.2,sc_b1a_61_l1.2]; decide +kernel
private theorem sc_b1a_61c1 : weightedCost sc_b1a_61.plan sc_b1a_61.d 1 1909889933 5=9327201112443151 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889933+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_61_l2.1,sc_b1a_61_l3.1,sc_b1a_61_l2.2,sc_b1a_61_l3.2]; decide +kernel
private theorem sc_b1a_61c2 : weightedCost sc_b1a_61.plan sc_b1a_61.d 2 1909889933 5=9337670136951591 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889933+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_61_l4.1,sc_b1a_61_l5.1,sc_b1a_61_l4.2,sc_b1a_61_l5.2]; decide +kernel
private theorem sc_b1a_61c3 : weightedCost sc_b1a_61.plan sc_b1a_61.d 3 1909889933 5=8981316884914270 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889933+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_61_l6.1,sc_b1a_61_l7.1,sc_b1a_61_l6.2,sc_b1a_61_l7.2]; decide +kernel
private theorem sc_b1a_61T : (sc_b1a_61.plan.cap:ℚ)-sc_b1a_61.plan.s*5=1909889933 := by decide +kernel
private theorem sc_b1a_61bound : B6402EndpointBudget.rhs sc_b1a_61.plan 5=(104702758552444535342863479855563/62257701875141836800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_61T]
  change (B6402ProfileSecant.vquotLbQ 5337824501 1 1800 315 (1345/256)-B6402EndpointBudget.slope sc_b1a_61.plan*(1345/256))*(1909889933+1)+
    (5*(varsKerDExact 1048575 5332314567 314:ℚ)-1*((gMoment 1048575 5337824501 315:ℚ)-gMoment 1048575 5332314567 314))/_=_
  rw [sc_b1a_61_qL,sc_b1a_61_slope,sc_b1a_61_cof.1,sc_b1a_61_src.2,sc_b1a_61_cof.2]; decide +kernel
private theorem sc_b1a_61_val : target sc_b1a_61.plan sc_b1a_61.d 5=sc_b1a_61r := by
  unfold target; dsimp only
  rw [sc_b1a_61T,sc_b1a_61bound,sc_b1a_61_slope,sc_b1a_61c0,sc_b1a_61c1,sc_b1a_61c2,sc_b1a_61c3]; decide +kernel
private theorem sc_b1a_61_prf : certifies 23 (slab (1345/256) (3363/640)) sc_b1a_61w sc_b1a_61r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_61 : Covers1a (1345/256) (3363/640) := leaf1a sc_b1a_61 sc_b1a_61_valid sc_b1a_61w (BinaryRowFive.checked_as _ _ sc_b1a_61_val sc_b1a_61_prf)
private theorem sc_b1a_62_src : varsKerDExact 1048575 5337612941 315=2013792305460601 ∧ gMoment 1048575 5337612941 315=3622896809723772940 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_cof : varsKerDExact 1048575 5332102187 314=2003538427186013 ∧ gMoment 1048575 5332102187 314=3600296027241860206 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_62_qL : B6402ProfileSecant.vquotLbQ 5337612941 1 1800 315 (3363/640) = (281837770519643406746911/186773105625425510400000) := by
  change ((varsKerDExact 1048575 5337612941 315:ℚ)-varsKerDUpperQ 1048575 ((5337612941:ℚ)-(3363/640)*1048575) 314) / _ = _
  rw [sc_b1a_62_src.1, show ((5337612941:ℚ)-(3363/640)*1048575)=(((682509184903:ℤ):ℚ)/((128:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 682509184903 128 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 682509184903 128=275364054168087874002527845 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_62_qR : B6402ProfileSecant.vquotLbQ 5337612941 1 1800 315 (6727/1280) = (1127420893218611332610167/747092422501702041600000) := by
  change ((varsKerDExact 1048575 5337612941 315:ℚ)-varsKerDUpperQ 1048575 ((5337612941:ℚ)-(6727/1280)*1048575) 314) / _ = _
  rw [sc_b1a_62_src.1, show ((5337612941:ℚ)-(6727/1280)*1048575)=(((1365018160091:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 1365018160091 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 1365018160091 256=1101455867616651307481998765 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_62 : Ticket := ⟨⟨5337612941,5510754,1800,315,0,0,1,1909891508,(3363/640),(6727/1280)⟩,258,6743199641,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_62_valid : soundScalarTicket 20972 sc_b1a_62=true := by decide +kernel
private theorem sc_b1a_62_slope : B6402EndpointBudget.slope sc_b1a_62.plan=(554809622882687/4638564679680000) := by
  change (B6402ProfileSecant.vquotLbQ 5337612941 1 1800 315 (6727/1280)-B6402ProfileSecant.vquotLbQ 5337612941 1 1800 315 (3363/640))/(_-_)=_
  rw [sc_b1a_62_qR,sc_b1a_62_qL]; decide +kernel
private def sc_b1a_62w : Weights := [(0,(6462360807679/1000000)),(1,(3231180403839/1000000)),(4,(4846770605759/1000000)),(5,(5048719381/3125)),(6,(3112556712317197/1080000)),(8,(175979717963279233454483/773094113280000))]
private def sc_b1a_62r : Row := ⟨[(0,(2237477498720597/810000)),(1,(9327201112443151/3240000)),(2,(3112556712317197/1080000)),(3,(898131688491427/324000)),(22,(-176604219004996660695443/773094113280000))],(34897966705703865242971647152419/20752567291713945600000)⟩
private theorem sc_b1a_62c0 : weightedCost sc_b1a_62.plan sc_b1a_62.d 0 1909889933 5=8949909994882388 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889933+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_62_l0.1,sc_b1a_62_l1.1,sc_b1a_62_l0.2,sc_b1a_62_l1.2]; decide +kernel
private theorem sc_b1a_62c1 : weightedCost sc_b1a_62.plan sc_b1a_62.d 1 1909889933 5=9327201112443151 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889933+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_62_l2.1,sc_b1a_62_l3.1,sc_b1a_62_l2.2,sc_b1a_62_l3.2]; decide +kernel
private theorem sc_b1a_62c2 : weightedCost sc_b1a_62.plan sc_b1a_62.d 2 1909889933 5=9337670136951591 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889933+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_62_l4.1,sc_b1a_62_l5.1,sc_b1a_62_l4.2,sc_b1a_62_l5.2]; decide +kernel
private theorem sc_b1a_62c3 : weightedCost sc_b1a_62.plan sc_b1a_62.d 3 1909889933 5=8981316884914270 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889933+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_62_l6.1,sc_b1a_62_l7.1,sc_b1a_62_l6.2,sc_b1a_62_l7.2]; decide +kernel
private theorem sc_b1a_62T : (sc_b1a_62.plan.cap:ℚ)-sc_b1a_62.plan.s*5=1909889933 := by decide +kernel
private theorem sc_b1a_62bound : B6402EndpointBudget.rhs sc_b1a_62.plan 5=(34897966705703865242971647152419/20752567291713945600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_62T]
  change (B6402ProfileSecant.vquotLbQ 5337612941 1 1800 315 (3363/640)-B6402EndpointBudget.slope sc_b1a_62.plan*(3363/640))*(1909889933+1)+
    (5*(varsKerDExact 1048575 5332102187 314:ℚ)-1*((gMoment 1048575 5337612941 315:ℚ)-gMoment 1048575 5332102187 314))/_=_
  rw [sc_b1a_62_qL,sc_b1a_62_slope,sc_b1a_62_cof.1,sc_b1a_62_src.2,sc_b1a_62_cof.2]; decide +kernel
private theorem sc_b1a_62_val : target sc_b1a_62.plan sc_b1a_62.d 5=sc_b1a_62r := by
  unfold target; dsimp only
  rw [sc_b1a_62T,sc_b1a_62bound,sc_b1a_62_slope,sc_b1a_62c0,sc_b1a_62c1,sc_b1a_62c2,sc_b1a_62c3]; decide +kernel
private theorem sc_b1a_62_prf : certifies 23 (slab (3363/640) (6727/1280)) sc_b1a_62w sc_b1a_62r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_62 : Covers1a (3363/640) (6727/1280) := leaf1a sc_b1a_62 sc_b1a_62_valid sc_b1a_62w (BinaryRowFive.checked_as _ _ sc_b1a_62_val sc_b1a_62_prf)
private theorem sc_b1a_63_src : varsKerDExact 1048575 5930452639 350=2761662185910460 ∧ gMoment 1048575 5930452639 350=5520339342363808270 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_cof : varsKerDExact 1048575 5924941066 349=2749002451025842 ∧ gMoment 1048575 5924941066 349=5489333829428382450 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l0 : rankKerD 2576 350=2175657351 ∧ localMoment 2576 350=3995020992025 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l1 : rankKerD 2576 349=2169859524 ∧ localMoment 2576 349=3983617168125 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l2 : rankKerD 2288 350=1702255191 ∧ localMoment 2288 350=2799516308953 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l3 : rankKerD 2287 349=1696219447 ∧ localMoment 2287 349=2787865702778 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l4 : rankKerD 2000 350=1286996775 ∧ localMoment 2000 350=1870077398425 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l5 : rankKerD 1998 349=1280960549 ∧ localMoment 1998 349=1859149750177 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l6 : rankKerD 1712 350=929882103 ∧ localMoment 1712 350=1173213463897 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_l7 : rankKerD 1709 349=924082830 ∧ localMoment 1709 349=1163724988860 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_63_qL : B6402ProfileSecant.vquotLbQ 5930452639 1 2000 350 (6727/1280) = (2319770651375217985059327/1537227206793625600000000) := by
  change ((varsKerDExact 1048575 5930452639 350:ℚ)-varsKerDUpperQ 1048575 ((5930452639:ℚ)-(6727/1280)*1048575) 349) / _ = _
  rw [sc_b1a_63_src.1, show ((5930452639:ℚ)-(6727/1280)*1048575)=(((1516785122779:ℤ):ℚ)/((256:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 1516785122779 256 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 1516785122779 256=1511279082838448323014038019 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_63_qR : B6402ProfileSecant.vquotLbQ 5930452639 1 2000 350 (841/160) = (36248661319848499139743/24019175106150400000000) := by
  change ((varsKerDExact 1048575 5930452639 350:ℚ)-varsKerDUpperQ 1048575 ((5930452639:ℚ)-(841/160)*1048575) 349) / _ = _
  rw [sc_b1a_63_src.1, show ((5930452639:ℚ)-(841/160)*1048575)=(((189598114133:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 349 (by decide) 189598114133 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 349 189598114133 32=23613728934674422892724771 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_63 : Ticket := ⟨⟨5930452639,5511573,2000,350,0,0,1,1728075852,(6727/1280),(841/160)⟩,288,7492502289,7145,9449650,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_63_valid : soundScalarTicket 20972 sc_b1a_63=true := by decide +kernel
private theorem sc_b1a_63_slope : B6402EndpointBudget.slope sc_b1a_63.plan=(411052414236349/3435973836800000) := by
  change (B6402ProfileSecant.vquotLbQ 5930452639 1 2000 350 (841/160)-B6402ProfileSecant.vquotLbQ 5930452639 1 2000 350 (6727/1280))/(_-_)=_
  rw [sc_b1a_63_qR,sc_b1a_63_qL]; decide +kernel
private def sc_b1a_63w : Weights := [(0,(415789190543/1000000)),(1,(207894595271/1000000)),(4,(311841892907/1000000)),(5,(25986824409/250000)),(6,(651940081725611/250000)),(8,(710150452090228801371867/3435973836800000))]
private def sc_b1a_63r : Row := ⟨[(0,(10019074137847901/4000000)),(1,(2607552432307173/1000000)),(2,(417241652304391/160000)),(3,(1252696077433279/500000)),(22,(-710329032017463228169947/3435973836800000))],(292320995900560882491550355788057/192153400849203200000000)⟩
private theorem sc_b1a_63c0 : weightedCost sc_b1a_63.plan sc_b1a_63.d 0 1728074102 5=10019074137847901 := by
  change ((rankKerD 2576 350:ℚ)-rankKerD 2576 349)*(1728074102+1)+5*(rankKerD 2576 349:ℚ)-1*((localMoment 2576 350:ℚ)-localMoment 2576 349)=_
  rw [sc_b1a_63_l0.1,sc_b1a_63_l1.1,sc_b1a_63_l0.2,sc_b1a_63_l1.2]; decide +kernel
private theorem sc_b1a_63c1 : weightedCost sc_b1a_63.plan sc_b1a_63.d 1 1728074102 5=10430209729228692 := by
  change ((rankKerD 2288 350:ℚ)-rankKerD 2287 349)*(1728074102+1)+5*(rankKerD 2287 349:ℚ)-1*((localMoment 2288 350:ℚ)-localMoment 2287 349)=_
  rw [sc_b1a_63_l2.1,sc_b1a_63_l3.1,sc_b1a_63_l2.2,sc_b1a_63_l3.2]; decide +kernel
private theorem sc_b1a_63c2 : weightedCost sc_b1a_63.plan sc_b1a_63.d 2 1728074102 5=10431041307609775 := by
  change ((rankKerD 2000 350:ℚ)-rankKerD 1998 349)*(1728074102+1)+5*(rankKerD 1998 349:ℚ)-1*((localMoment 2000 350:ℚ)-localMoment 1998 349)=_
  rw [sc_b1a_63_l4.1,sc_b1a_63_l5.1,sc_b1a_63_l4.2,sc_b1a_63_l5.2]; decide +kernel
private theorem sc_b1a_63c3 : weightedCost sc_b1a_63.plan sc_b1a_63.d 3 1728074102 5=10021568619466232 := by
  change ((rankKerD 1712 350:ℚ)-rankKerD 1709 349)*(1728074102+1)+5*(rankKerD 1709 349:ℚ)-1*((localMoment 1712 350:ℚ)-localMoment 1709 349)=_
  rw [sc_b1a_63_l6.1,sc_b1a_63_l7.1,sc_b1a_63_l6.2,sc_b1a_63_l7.2]; decide +kernel
private theorem sc_b1a_63T : (sc_b1a_63.plan.cap:ℚ)-sc_b1a_63.plan.s*5=1728074102 := by decide +kernel
private theorem sc_b1a_63bound : B6402EndpointBudget.rhs sc_b1a_63.plan 5=(292320995900560882491550355788057/192153400849203200000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_63T]
  change (B6402ProfileSecant.vquotLbQ 5930452639 1 2000 350 (6727/1280)-B6402EndpointBudget.slope sc_b1a_63.plan*(6727/1280))*(1728074102+1)+
    (5*(varsKerDExact 1048575 5924941066 349:ℚ)-1*((gMoment 1048575 5930452639 350:ℚ)-gMoment 1048575 5924941066 349))/_=_
  rw [sc_b1a_63_qL,sc_b1a_63_slope,sc_b1a_63_cof.1,sc_b1a_63_src.2,sc_b1a_63_cof.2]; decide +kernel
private theorem sc_b1a_63_val : target sc_b1a_63.plan sc_b1a_63.d 5=sc_b1a_63r := by
  unfold target; dsimp only
  rw [sc_b1a_63T,sc_b1a_63bound,sc_b1a_63_slope,sc_b1a_63c0,sc_b1a_63c1,sc_b1a_63c2,sc_b1a_63c3]; decide +kernel
private theorem sc_b1a_63_prf : certifies 23 (slab (6727/1280) (841/160)) sc_b1a_63w sc_b1a_63r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_63 : Covers1a (6727/1280) (841/160) := leaf1a sc_b1a_63 sc_b1a_63_valid sc_b1a_63w (BinaryRowFive.checked_as _ _ sc_b1a_63_val sc_b1a_63_prf)
private theorem sc_b1a_64_src : varsKerDExact 1048575 5337291473 315=2013542107237669 ∧ gMoment 1048575 5337291473 315=3622240593881335876 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_cof : varsKerDExact 1048575 5331779473 314=2003288318864428 ∧ gMoment 1048575 5331779473 314=3599640820631796646 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l0 : rankKerD 2316 315=1582969206 ∧ localMoment 2316 315=2613428305775 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l1 : rankKerD 2316 314=1578283119 ∧ localMoment 2316 314=2605140624310 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l2 : rankKerD 2058 315=1239689241 ∧ localMoment 2058 315=1833854691613 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l3 : rankKerD 2057 314=1234805607 ∧ localMoment 2057 314=1825375166573 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l4 : rankKerD 1800 315=938411160 ∧ localMoment 1800 315=1227160831995 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l5 : rankKerD 1798 314=933522044 ∧ localMoment 1798 314=1219195615022 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l6 : rankKerD 1542 315=679134963 ∧ localMoment 1542 315=771673754777 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_l7 : rankKerD 1539 314=674432430 ∧ localMoment 1539 314=764745504075 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1a_64_qL : B6402ProfileSecant.vquotLbQ 5337291473 1 1800 315 (841/160) = (88076202364124035866803/58366595507945472000000) := by
  change ((varsKerDExact 1048575 5337291473 315:ℚ)-varsKerDUpperQ 1048575 ((5337291473:ℚ)-(841/160)*1048575) 314) / _ = _
  rw [sc_b1a_64_src.1, show ((5337291473:ℚ)-(841/160)*1048575)=(((170616956821:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 170616956821 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 170616956821 32=17208102302108359981694797 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1a_64_qR : B6402ProfileSecant.vquotLbQ 5337291473 1 1800 315 (5512000/1048575) = (4778594259975310199/3166590468096000000) := by
  change ((varsKerDExact 1048575 5337291473 315:ℚ)-varsKerDUpperQ 1048575 ((5337291473:ℚ)-(5512000/1048575)*1048575) 314) / _ = _
  rw [sc_b1a_64_src.1, show ((5337291473:ℚ)-(5512000/1048575)*1048575)=(((5331779473:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 314 (by decide) 5331779473 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 314 5331779473 1=16804784624094354589818 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1a_64 : Ticket := ⟨⟨5337291473,5512000,1800,315,0,0,1,1909891508,(841/160),(5512000/1048575)⟩,258,6743270663,6430,8504685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1a_64_valid : soundScalarTicket 20972 sc_b1a_64=true := by decide +kernel
private theorem sc_b1a_64_slope : B6402EndpointBudget.slope sc_b1a_64.plan=(208040609490809/1739461754880000) := by
  change (B6402ProfileSecant.vquotLbQ 5337291473 1 1800 315 (5512000/1048575)-B6402ProfileSecant.vquotLbQ 5337291473 1 1800 315 (841/160))/(_-_)=_
  rw [sc_b1a_64_qR,sc_b1a_64_qL]; decide +kernel
private def sc_b1a_64w : Weights := [(0,(6462360807679/1000000)),(1,(3231180403839/1000000)),(4,(4846770605759/1000000)),(5,(5048719381/3125)),(6,(3112556712317197/1080000)),(8,(65988256430976127220741/289910292480000))]
private def sc_b1a_64r : Row := ⟨[(0,(2237477498720597/810000)),(1,(9327201112443151/3240000)),(2,(3112556712317197/1080000)),(3,(898131688491427/324000)),(22,(-66222444321620162436101/289910292480000))],(3993233400059002993540246087/2374942851072000000)⟩
private theorem sc_b1a_64c0 : weightedCost sc_b1a_64.plan sc_b1a_64.d 0 1909889933 5=8949909994882388 := by
  change ((rankKerD 2316 315:ℚ)-rankKerD 2316 314)*(1909889933+1)+5*(rankKerD 2316 314:ℚ)-1*((localMoment 2316 315:ℚ)-localMoment 2316 314)=_
  rw [sc_b1a_64_l0.1,sc_b1a_64_l1.1,sc_b1a_64_l0.2,sc_b1a_64_l1.2]; decide +kernel
private theorem sc_b1a_64c1 : weightedCost sc_b1a_64.plan sc_b1a_64.d 1 1909889933 5=9327201112443151 := by
  change ((rankKerD 2058 315:ℚ)-rankKerD 2057 314)*(1909889933+1)+5*(rankKerD 2057 314:ℚ)-1*((localMoment 2058 315:ℚ)-localMoment 2057 314)=_
  rw [sc_b1a_64_l2.1,sc_b1a_64_l3.1,sc_b1a_64_l2.2,sc_b1a_64_l3.2]; decide +kernel
private theorem sc_b1a_64c2 : weightedCost sc_b1a_64.plan sc_b1a_64.d 2 1909889933 5=9337670136951591 := by
  change ((rankKerD 1800 315:ℚ)-rankKerD 1798 314)*(1909889933+1)+5*(rankKerD 1798 314:ℚ)-1*((localMoment 1800 315:ℚ)-localMoment 1798 314)=_
  rw [sc_b1a_64_l4.1,sc_b1a_64_l5.1,sc_b1a_64_l4.2,sc_b1a_64_l5.2]; decide +kernel
private theorem sc_b1a_64c3 : weightedCost sc_b1a_64.plan sc_b1a_64.d 3 1909889933 5=8981316884914270 := by
  change ((rankKerD 1542 315:ℚ)-rankKerD 1539 314)*(1909889933+1)+5*(rankKerD 1539 314:ℚ)-1*((localMoment 1542 315:ℚ)-localMoment 1539 314)=_
  rw [sc_b1a_64_l6.1,sc_b1a_64_l7.1,sc_b1a_64_l6.2,sc_b1a_64_l7.2]; decide +kernel
private theorem sc_b1a_64T : (sc_b1a_64.plan.cap:ℚ)-sc_b1a_64.plan.s*5=1909889933 := by decide +kernel
private theorem sc_b1a_64bound : B6402EndpointBudget.rhs sc_b1a_64.plan 5=(3993233400059002993540246087/2374942851072000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1a_64T]
  change (B6402ProfileSecant.vquotLbQ 5337291473 1 1800 315 (841/160)-B6402EndpointBudget.slope sc_b1a_64.plan*(841/160))*(1909889933+1)+
    (5*(varsKerDExact 1048575 5331779473 314:ℚ)-1*((gMoment 1048575 5337291473 315:ℚ)-gMoment 1048575 5331779473 314))/_=_
  rw [sc_b1a_64_qL,sc_b1a_64_slope,sc_b1a_64_cof.1,sc_b1a_64_src.2,sc_b1a_64_cof.2]; decide +kernel
private theorem sc_b1a_64_val : target sc_b1a_64.plan sc_b1a_64.d 5=sc_b1a_64r := by
  unfold target; dsimp only
  rw [sc_b1a_64T,sc_b1a_64bound,sc_b1a_64_slope,sc_b1a_64c0,sc_b1a_64c1,sc_b1a_64c2,sc_b1a_64c3]; decide +kernel
private theorem sc_b1a_64_prf : certifies 23 (slab (841/160) (5512000/1048575)) sc_b1a_64w sc_b1a_64r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1a_64 : Covers1a (841/160) (5512000/1048575) := leaf1a sc_b1a_64 sc_b1a_64_valid sc_b1a_64w (BinaryRowFive.checked_as _ _ sc_b1a_64_val sc_b1a_64_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b1a_60

section Sec_sc_b1b_0
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers1b slab1b target
private theorem sc_b1b_0_src : varsKerDExact 1048575 1184171399 60=19197405495370 ∧ gMoment 1048575 1184171399 60=7593873863036630 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_cof : varsKerDExact 1048575 1178613951 59=18715574261577 ∧ gMoment 1048575 1178613951 59=7364169028622994 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l0 : rankKerD 480 60=13125830 ∧ localMoment 480 60=4461924895 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l1 : rankKerD 480 59=12921980 ∧ localMoment 480 59=4388134195 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l2 : rankKerD 440 60=10970210 ∧ localMoment 440 60=3437063975 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l3 : rankKerD 439 59=10750210 ∧ localMoment 439 59=3357226505 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l6 : rankKerD 360 60=7239770 ∧ localMoment 360 60=1882958135 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_l7 : rankKerD 357 59=7006787 ∧ localMoment 357 59=1805910653 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_0_qL : B6402ProfileSecant.vquotLbQ 1184171399 1 400 60 (5512000/1048575) = (4029403579204243381/2814747082752000000) := by
  change ((varsKerDExact 1048575 1184171399 60:ℚ)-varsKerDUpperQ 1048575 ((1184171399:ℚ)-(5512000/1048575)*1048575) 59) / _ = _
  rw [sc_b1b_0_src.1, show ((1184171399:ℚ)-(5512000/1048575)*1048575)=(((1178659399:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 1178659399 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 1178659399 1=157009952159256538619 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1b_0_qR : B6402ProfileSecant.vquotLbQ 1184171399 1 400 60 (53/10) = (5389101670339819683/3752996110336000000) := by
  change ((varsKerDExact 1048575 1184171399 60:ℚ)-varsKerDUpperQ 1048575 ((1184171399:ℚ)-(53/10)*1048575) 59) / _ = _
  rw [sc_b1b_0_src.1, show ((1184171399:ℚ)-(53/10)*1048575)=(((2357227903:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 2357227903 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 2357227903 2=627990117942823668951 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1b_0 : Ticket := ⟨⟨1184171399,5557448,400,60,0,0,1,8071037744,(5512000/1048575),(53/10)⟩,40,1454703839,1387,1619940,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1b_0_valid : soundScalarTicket 20972 sc_b1b_0=true := by decide +kernel
private theorem sc_b1b_0_slope : B6402EndpointBudget.slope sc_b1b_0.plan=(109336474399/1073741824000) := by
  change (B6402ProfileSecant.vquotLbQ 1184171399 1 400 60 (53/10)-B6402ProfileSecant.vquotLbQ 1184171399 1 400 60 (5512000/1048575))/(_-_)=_
  rw [sc_b1b_0_qR,sc_b1b_0_qL]; decide +kernel
private def sc_b1b_0w : Weights := [(6,(235051809379361/20000)),(8,(176491755795722574111/214748364800)),(10,(26196565805327/40000))]
private def sc_b1b_0r : Row := ⟨[(0,(32905619479649/3200)),(1,(88781410590679/8000)),(2,(231750755725349/20000)),(3,(235051809379361/20000)),(22,(-176491755795722574111/214748364800))],(1357412270168969571052910863/187649805516800000)⟩
private theorem sc_b1b_0c0 : weightedCost sc_b1b_0.plan sc_b1b_0.d 0 8071037444 5=1645280973982450 := by
  change ((rankKerD 480 60:ℚ)-rankKerD 480 59)*(8071037444+1)+5*(rankKerD 480 59:ℚ)-1*((localMoment 480 60:ℚ)-localMoment 480 59)=_
  rw [sc_b1b_0_l0.1,sc_b1b_0_l1.1,sc_b1b_0_l0.2,sc_b1b_0_l1.2]; decide +kernel
private theorem sc_b1b_0c1 : weightedCost sc_b1b_0.plan sc_b1b_0.d 1 8071037444 5=1775628211813580 := by
  change ((rankKerD 440 60:ℚ)-rankKerD 439 59)*(8071037444+1)+5*(rankKerD 439 59:ℚ)-1*((localMoment 440 60:ℚ)-localMoment 439 59)=_
  rw [sc_b1b_0_l2.1,sc_b1b_0_l3.1,sc_b1b_0_l2.2,sc_b1b_0_l3.2]; decide +kernel
private theorem sc_b1b_0c2 : weightedCost sc_b1b_0.plan sc_b1b_0.d 2 8071037444 5=1854006045802792 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(8071037444+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b1b_0_l4.1,sc_b1b_0_l5.1,sc_b1b_0_l4.2,sc_b1b_0_l5.2]; decide +kernel
private theorem sc_b1b_0c3 : weightedCost sc_b1b_0.plan sc_b1b_0.d 3 8071037444 5=1880414475034888 := by
  change ((rankKerD 360 60:ℚ)-rankKerD 357 59)*(8071037444+1)+5*(rankKerD 357 59:ℚ)-1*((localMoment 360 60:ℚ)-localMoment 357 59)=_
  rw [sc_b1b_0_l6.1,sc_b1b_0_l7.1,sc_b1b_0_l6.2,sc_b1b_0_l7.2]; decide +kernel
private theorem sc_b1b_0T : (sc_b1b_0.plan.cap:ℚ)-sc_b1b_0.plan.s*5=8071037444 := by decide +kernel
private theorem sc_b1b_0bound : B6402EndpointBudget.rhs sc_b1b_0.plan 5=(1357412270168969571052910863/187649805516800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1b_0T]
  change (B6402ProfileSecant.vquotLbQ 1184171399 1 400 60 (5512000/1048575)-B6402EndpointBudget.slope sc_b1b_0.plan*(5512000/1048575))*(8071037444+1)+
    (5*(varsKerDExact 1048575 1178613951 59:ℚ)-1*((gMoment 1048575 1184171399 60:ℚ)-gMoment 1048575 1178613951 59))/_=_
  rw [sc_b1b_0_qL,sc_b1b_0_slope,sc_b1b_0_cof.1,sc_b1b_0_src.2,sc_b1b_0_cof.2]; decide +kernel
private theorem sc_b1b_0_val : target sc_b1b_0.plan sc_b1b_0.d 5=sc_b1b_0r := by
  unfold target; dsimp only
  rw [sc_b1b_0T,sc_b1b_0bound,sc_b1b_0_slope,sc_b1b_0c0,sc_b1b_0c1,sc_b1b_0c2,sc_b1b_0c3]; decide +kernel
private theorem sc_b1b_0_prf : certifies 23 (slab1b (5512000/1048575) (53/10)) sc_b1b_0w sc_b1b_0r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1b_0 : Covers1b (5512000/1048575) (53/10) := leaf1b sc_b1b_0 sc_b1b_0_valid sc_b1b_0w (BinaryRowFive.checked_as _ _ sc_b1b_0_val sc_b1b_0_prf)
private theorem sc_b1b_1_src : varsKerDExact 1048575 1179977119 60=19058086077615 ∧ gMoment 1048575 1179977119 60=7513327271968220 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_cof : varsKerDExact 1048575 1174314814 59=18575753510700 ∧ gMoment 1048575 1174314814 59=7283741558221175 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l0 : rankKerD 480 60=13125830 ∧ localMoment 480 60=4461924895 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l1 : rankKerD 480 59=12921980 ∧ localMoment 480 59=4388134195 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l2 : rankKerD 440 60=10970210 ∧ localMoment 440 60=3437063975 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l3 : rankKerD 439 59=10750210 ∧ localMoment 439 59=3357226505 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l6 : rankKerD 360 60=7239770 ∧ localMoment 360 60=1882958135 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_l7 : rankKerD 357 59=7006787 ∧ localMoment 357 59=1805910653 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_1_qL : B6402ProfileSecant.vquotLbQ 1179977119 1 400 60 (53/10) = (16069938898696323049/11258988331008000000) := by
  change ((varsKerDExact 1048575 1179977119 60:ℚ)-varsKerDUpperQ 1048575 ((1179977119:ℚ)-(53/10)*1048575) 59) / _ = _
  rw [sc_b1b_1_src.1, show ((1179977119:ℚ)-(53/10)*1048575)=(((2348839343:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 2348839343 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 2348839343 2=623412704584028432951 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1b_1_qR : B6402ProfileSecant.vquotLbQ 1179977119 1 400 60 (27/5) = (15804843944392351/10995105792000000) := by
  change ((varsKerDExact 1048575 1179977119 60:ℚ)-varsKerDUpperQ 1048575 ((1179977119:ℚ)-(27/5)*1048575) 59) / _ = _
  rw [sc_b1b_1_src.1, show ((1179977119:ℚ)-(27/5)*1048575)=(((1174314814:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 1174314814 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 1174314814 1=155824620820916747144 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1b_1 : Ticket := ⟨⟨1179977119,5662305,400,60,0,0,1,8071036917,(53/10),(27/5)⟩,40,1456800979,1389,1619940,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1b_1_valid : soundScalarTicket 20972 sc_b1b_1=true := by decide +kernel
private theorem sc_b1b_1_slope : B6402EndpointBudget.slope sc_b1b_1.plan=(4357200977/42949672960) := by
  change (B6402ProfileSecant.vquotLbQ 1179977119 1 400 60 (27/5)-B6402ProfileSecant.vquotLbQ 1179977119 1 400 60 (53/10))/(_-_)=_
  rw [sc_b1b_1_qR,sc_b1b_1_qL]; decide +kernel
private def sc_b1b_1w : Weights := [(6,(11752589264737169/1000000)),(8,(17583564318676187893/21474836480)),(10,(327457039013647/500000))]
private def sc_b1b_1r : Row := ⟨[(0,(3290561610797/320)),(1,(88781401493679/8000)),(2,(370801171166359/32000)),(3,(1880414282357947/160000)),(22,(-17583564318676187893/21474836480))],(20210298232830742144002125383/2814747082752000000)⟩
private theorem sc_b1b_1c0 : weightedCost sc_b1b_1.plan sc_b1b_1.d 0 8071036617 5=1645280805398500 := by
  change ((rankKerD 480 60:ℚ)-rankKerD 480 59)*(8071036617+1)+5*(rankKerD 480 59:ℚ)-1*((localMoment 480 60:ℚ)-localMoment 480 59)=_
  rw [sc_b1b_1_l0.1,sc_b1b_1_l1.1,sc_b1b_1_l0.2,sc_b1b_1_l1.2]; decide +kernel
private theorem sc_b1b_1c1 : weightedCost sc_b1b_1.plan sc_b1b_1.d 1 8071036617 5=1775628029873580 := by
  change ((rankKerD 440 60:ℚ)-rankKerD 439 59)*(8071036617+1)+5*(rankKerD 439 59:ℚ)-1*((localMoment 440 60:ℚ)-localMoment 439 59)=_
  rw [sc_b1b_1_l2.1,sc_b1b_1_l3.1,sc_b1b_1_l2.2,sc_b1b_1_l3.2]; decide +kernel
private theorem sc_b1b_1c2 : weightedCost sc_b1b_1.plan sc_b1b_1.d 2 8071036617 5=1854005855831795 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(8071036617+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b1b_1_l4.1,sc_b1b_1_l5.1,sc_b1b_1_l4.2,sc_b1b_1_l5.2]; decide +kernel
private theorem sc_b1b_1c3 : weightedCost sc_b1b_1.plan sc_b1b_1.d 3 8071036617 5=1880414282357947 := by
  change ((rankKerD 360 60:ℚ)-rankKerD 357 59)*(8071036617+1)+5*(rankKerD 357 59:ℚ)-1*((localMoment 360 60:ℚ)-localMoment 357 59)=_
  rw [sc_b1b_1_l6.1,sc_b1b_1_l7.1,sc_b1b_1_l6.2,sc_b1b_1_l7.2]; decide +kernel
private theorem sc_b1b_1T : (sc_b1b_1.plan.cap:ℚ)-sc_b1b_1.plan.s*5=8071036617 := by decide +kernel
private theorem sc_b1b_1bound : B6402EndpointBudget.rhs sc_b1b_1.plan 5=(20210298232830742144002125383/2814747082752000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1b_1T]
  change (B6402ProfileSecant.vquotLbQ 1179977119 1 400 60 (53/10)-B6402EndpointBudget.slope sc_b1b_1.plan*(53/10))*(8071036617+1)+
    (5*(varsKerDExact 1048575 1174314814 59:ℚ)-1*((gMoment 1048575 1179977119 60:ℚ)-gMoment 1048575 1174314814 59))/_=_
  rw [sc_b1b_1_qL,sc_b1b_1_slope,sc_b1b_1_cof.1,sc_b1b_1_src.2,sc_b1b_1_cof.2]; decide +kernel
private theorem sc_b1b_1_val : target sc_b1b_1.plan sc_b1b_1.d 5=sc_b1b_1r := by
  unfold target; dsimp only
  rw [sc_b1b_1T,sc_b1b_1bound,sc_b1b_1_slope,sc_b1b_1c0,sc_b1b_1c1,sc_b1b_1c2,sc_b1b_1c3]; decide +kernel
private theorem sc_b1b_1_prf : certifies 23 (slab1b (53/10) (27/5)) sc_b1b_1w sc_b1b_1r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1b_1 : Covers1b (53/10) (27/5) := leaf1b sc_b1b_1 sc_b1b_1_valid sc_b1b_1w (BinaryRowFive.checked_as _ _ sc_b1b_1_val sc_b1b_1_prf)
private theorem sc_b1b_2_src : varsKerDExact 1048575 1175782799 60=18919272843700 ∧ gMoment 1048575 1175782799 60=7433351024154530 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_cof : varsKerDExact 1048575 1170015636 59=18436455969481 ∧ gMoment 1048575 1170015636 59=7203900756260767 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l0 : rankKerD 480 60=13125830 ∧ localMoment 480 60=4461924895 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l1 : rankKerD 480 59=12921980 ∧ localMoment 480 59=4388134195 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l2 : rankKerD 440 60=10970210 ∧ localMoment 440 60=3437063975 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l3 : rankKerD 439 59=10750210 ∧ localMoment 439 59=3357226505 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l6 : rankKerD 360 60=7239770 ∧ localMoment 360 60=1882958135 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_l7 : rankKerD 357 59=7006787 ∧ localMoment 357 59=1805910653 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_2_qL : B6402ProfileSecant.vquotLbQ 1175782799 1 400 60 (27/5) = (167569332618595569/117281128448000000) := by
  change ((varsKerDExact 1048575 1175782799 60:ℚ)-varsKerDUpperQ 1048575 ((1175782799:ℚ)-(27/5)*1048575) 59) / _ = _
  rw [sc_b1b_2_src.1, show ((1175782799:ℚ)-(27/5)*1048575)=(((1170120494:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 1170120494 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 1170120494 1=154684548193815526344 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1b_2_qR : B6402ProfileSecant.vquotLbQ 1175782799 1 400 60 (11/2) = (5400149356396712883/3752996110336000000) := by
  change ((varsKerDExact 1048575 1175782799 60:ℚ)-varsKerDUpperQ 1048575 ((1175782799:ℚ)-(11/2)*1048575) 59) / _ = _
  rw [sc_b1b_2_src.1, show ((1175782799:ℚ)-(11/2)*1048575)=(((2340031273:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 2340031273 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 2340031273 2=618624400637457141351 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1b_2 : Ticket := ⟨⟨1175782799,5767163,400,60,0,0,1,8071036090,(27/5),(11/2)⟩,40,1458898139,1391,1619940,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1b_2_valid : soundScalarTicket 20972 sc_b1b_2=true := by decide +kernel
private theorem sc_b1b_2_slope : B6402EndpointBudget.slope sc_b1b_2.plan=(108520742727/1073741824000) := by
  change (B6402ProfileSecant.vquotLbQ 1175782799 1 400 60 (11/2)-B6402ProfileSecant.vquotLbQ 1175782799 1 400 60 (27/5))/(_-_)=_
  rw [sc_b1b_2_qR,sc_b1b_2_qL]; decide +kernel
private def sc_b1b_2w : Weights := [(6,(940207044840503/80000)),(8,(875874798615519942057/1073741824000)),(10,(163728502730353/250000))]
private def sc_b1b_2r : Row := ⟨[(0,(32905612736291/3200)),(1,(88781392396679/8000)),(2,(927002832930399/80000)),(3,(940207044840503/80000)),(22,(-875874798615519942057/1073741824000))],(13373544776336781673213913089/1876498055168000000)⟩
private theorem sc_b1b_2c0 : weightedCost sc_b1b_2.plan sc_b1b_2.d 0 8071035790 5=1645280636814550 := by
  change ((rankKerD 480 60:ℚ)-rankKerD 480 59)*(8071035790+1)+5*(rankKerD 480 59:ℚ)-1*((localMoment 480 60:ℚ)-localMoment 480 59)=_
  rw [sc_b1b_2_l0.1,sc_b1b_2_l1.1,sc_b1b_2_l0.2,sc_b1b_2_l1.2]; decide +kernel
private theorem sc_b1b_2c1 : weightedCost sc_b1b_2.plan sc_b1b_2.d 1 8071035790 5=1775627847933580 := by
  change ((rankKerD 440 60:ℚ)-rankKerD 439 59)*(8071035790+1)+5*(rankKerD 439 59:ℚ)-1*((localMoment 440 60:ℚ)-localMoment 439 59)=_
  rw [sc_b1b_2_l2.1,sc_b1b_2_l3.1,sc_b1b_2_l2.2,sc_b1b_2_l3.2]; decide +kernel
private theorem sc_b1b_2c2 : weightedCost sc_b1b_2.plan sc_b1b_2.d 2 8071035790 5=1854005665860798 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(8071035790+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b1b_2_l4.1,sc_b1b_2_l5.1,sc_b1b_2_l4.2,sc_b1b_2_l5.2]; decide +kernel
private theorem sc_b1b_2c3 : weightedCost sc_b1b_2.plan sc_b1b_2.d 3 8071035790 5=1880414089681006 := by
  change ((rankKerD 360 60:ℚ)-rankKerD 357 59)*(8071035790+1)+5*(rankKerD 357 59:ℚ)-1*((localMoment 360 60:ℚ)-localMoment 357 59)=_
  rw [sc_b1b_2_l6.1,sc_b1b_2_l7.1,sc_b1b_2_l6.2,sc_b1b_2_l7.2]; decide +kernel
private theorem sc_b1b_2T : (sc_b1b_2.plan.cap:ℚ)-sc_b1b_2.plan.s*5=8071035790 := by decide +kernel
private theorem sc_b1b_2bound : B6402EndpointBudget.rhs sc_b1b_2.plan 5=(13373544776336781673213913089/1876498055168000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1b_2T]
  change (B6402ProfileSecant.vquotLbQ 1175782799 1 400 60 (27/5)-B6402EndpointBudget.slope sc_b1b_2.plan*(27/5))*(8071035790+1)+
    (5*(varsKerDExact 1048575 1170015636 59:ℚ)-1*((gMoment 1048575 1175782799 60:ℚ)-gMoment 1048575 1170015636 59))/_=_
  rw [sc_b1b_2_qL,sc_b1b_2_slope,sc_b1b_2_cof.1,sc_b1b_2_src.2,sc_b1b_2_cof.2]; decide +kernel
private theorem sc_b1b_2_val : target sc_b1b_2.plan sc_b1b_2.d 5=sc_b1b_2r := by
  unfold target; dsimp only
  rw [sc_b1b_2T,sc_b1b_2bound,sc_b1b_2_slope,sc_b1b_2c0,sc_b1b_2c1,sc_b1b_2c2,sc_b1b_2c3]; decide +kernel
private theorem sc_b1b_2_prf : certifies 23 (slab1b (27/5) (11/2)) sc_b1b_2w sc_b1b_2r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1b_2 : Covers1b (27/5) (11/2) := leaf1b sc_b1b_2 sc_b1b_2_valid sc_b1b_2w (BinaryRowFive.checked_as _ _ sc_b1b_2_val sc_b1b_2_prf)
private theorem sc_b1b_3_src : varsKerDExact 1048575 1171588519 60=18780968441705 ∧ gMoment 1048575 1171588519 60=7353944615478960 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_cof : varsKerDExact 1048575 1165716499 59=18297683831340 ∧ gMoment 1048575 1165716499 59=7124645478444780 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l0 : rankKerD 480 60=13125830 ∧ localMoment 480 60=4461924895 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l1 : rankKerD 480 59=12921980 ∧ localMoment 480 59=4388134195 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l2 : rankKerD 440 60=10970210 ∧ localMoment 440 60=3437063975 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l3 : rankKerD 439 59=10750210 ∧ localMoment 439 59=3357226505 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l6 : rankKerD 360 60=7239770 ∧ localMoment 360 60=1882958135 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_l7 : rankKerD 357 59=7006787 ∧ localMoment 357 59=1805910653 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b1b_3_qL : B6402ProfileSecant.vquotLbQ 1171588519 1 400 60 (11/2) = (16102807520596780249/11258988331008000000) := by
  change ((varsKerDExact 1048575 1171588519 60:ℚ)-varsKerDUpperQ 1048575 ((1171588519:ℚ)-(11/2)*1048575) 59) / _ = _
  rw [sc_b1b_3_src.1, show ((1171588519:ℚ)-(11/2)*1048575)=(((2331642713:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 2331642713 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 2331642713 2=614081319959749471751 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b1b_3_qR : B6402ProfileSecant.vquotLbQ 1171588519 1 400 60 (28/5) = (4054042624959559381/2814747082752000000) := by
  change ((varsKerDExact 1048575 1171588519 60:ℚ)-varsKerDUpperQ 1048575 ((1171588519:ℚ)-(28/5)*1048575) 59) / _ = _
  rw [sc_b1b_3_src.1, show ((1171588519:ℚ)-(28/5)*1048575)=(((1165716499:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 1165716499 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 1165716499 1=153491989245127003619 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b1b_3 : Ticket := ⟨⟨1171588519,5872020,400,60,0,0,1,8071035263,(11/2),(28/5)⟩,40,1460995279,1393,1619940,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b1b_3_valid : soundScalarTicket 20972 sc_b1b_3=true := by decide +kernel
private theorem sc_b1b_3_slope : B6402EndpointBudget.slope sc_b1b_3.plan=(108111464837/1073741824000) := by
  change (B6402ProfileSecant.vquotLbQ 1171588519 1 400 60 (28/5)-B6402ProfileSecant.vquotLbQ 1171588519 1 400 60 (11/2))/(_-_)=_
  rw [sc_b1b_3_qR,sc_b1b_3_qL]; decide +kernel
private def sc_b1b_3w : Weights := [(6,(376082779400813/32000)),(8,(218142853177170890217/268435456000)),(10,(654913943815531/1000000))]
private def sc_b1b_3r : Row := ⟨[(0,(8226402341153/800)),(1,(88781383299679/8000)),(2,(1854005475889801/160000)),(3,(376082779400813/32000)),(22,(-218142853177170890217/268435456000))],(1659243887368487062944682157/234562256896000000)⟩
private theorem sc_b1b_3c0 : weightedCost sc_b1b_3.plan sc_b1b_3.d 0 8071034963 5=1645280468230600 := by
  change ((rankKerD 480 60:ℚ)-rankKerD 480 59)*(8071034963+1)+5*(rankKerD 480 59:ℚ)-1*((localMoment 480 60:ℚ)-localMoment 480 59)=_
  rw [sc_b1b_3_l0.1,sc_b1b_3_l1.1,sc_b1b_3_l0.2,sc_b1b_3_l1.2]; decide +kernel
private theorem sc_b1b_3c1 : weightedCost sc_b1b_3.plan sc_b1b_3.d 1 8071034963 5=1775627665993580 := by
  change ((rankKerD 440 60:ℚ)-rankKerD 439 59)*(8071034963+1)+5*(rankKerD 439 59:ℚ)-1*((localMoment 440 60:ℚ)-localMoment 439 59)=_
  rw [sc_b1b_3_l2.1,sc_b1b_3_l3.1,sc_b1b_3_l2.2,sc_b1b_3_l3.2]; decide +kernel
private theorem sc_b1b_3c2 : weightedCost sc_b1b_3.plan sc_b1b_3.d 2 8071034963 5=1854005475889801 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(8071034963+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b1b_3_l4.1,sc_b1b_3_l5.1,sc_b1b_3_l4.2,sc_b1b_3_l5.2]; decide +kernel
private theorem sc_b1b_3c3 : weightedCost sc_b1b_3.plan sc_b1b_3.d 3 8071034963 5=1880413897004065 := by
  change ((rankKerD 360 60:ℚ)-rankKerD 357 59)*(8071034963+1)+5*(rankKerD 357 59:ℚ)-1*((localMoment 360 60:ℚ)-localMoment 357 59)=_
  rw [sc_b1b_3_l6.1,sc_b1b_3_l7.1,sc_b1b_3_l6.2,sc_b1b_3_l7.2]; decide +kernel
private theorem sc_b1b_3T : (sc_b1b_3.plan.cap:ℚ)-sc_b1b_3.plan.s*5=8071034963 := by decide +kernel
private theorem sc_b1b_3bound : B6402EndpointBudget.rhs sc_b1b_3.plan 5=(1659243887368487062944682157/234562256896000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b1b_3T]
  change (B6402ProfileSecant.vquotLbQ 1171588519 1 400 60 (11/2)-B6402EndpointBudget.slope sc_b1b_3.plan*(11/2))*(8071034963+1)+
    (5*(varsKerDExact 1048575 1165716499 59:ℚ)-1*((gMoment 1048575 1171588519 60:ℚ)-gMoment 1048575 1165716499 59))/_=_
  rw [sc_b1b_3_qL,sc_b1b_3_slope,sc_b1b_3_cof.1,sc_b1b_3_src.2,sc_b1b_3_cof.2]; decide +kernel
private theorem sc_b1b_3_val : target sc_b1b_3.plan sc_b1b_3.d 5=sc_b1b_3r := by
  unfold target; dsimp only
  rw [sc_b1b_3T,sc_b1b_3bound,sc_b1b_3_slope,sc_b1b_3c0,sc_b1b_3c1,sc_b1b_3c2,sc_b1b_3c3]; decide +kernel
private theorem sc_b1b_3_prf : certifies 23 (slab1b (11/2) (28/5)) sc_b1b_3w sc_b1b_3r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b1b_3 : Covers1b (11/2) (28/5) := leaf1b sc_b1b_3 sc_b1b_3_valid sc_b1b_3w (BinaryRowFive.checked_as _ _ sc_b1b_3_val sc_b1b_3_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b1b_0

section Sec_sc_b2_0
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers2 slab2 target
private theorem sc_b2_0_src : varsKerDExact 1048575 1198113463 60=19664160098244 ∧ gMoment 1048575 1198113463 60=7865746705934354 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_cof : varsKerDExact 1048575 1192870588 59=19183002040794 ∧ gMoment 1048575 1192870588 59=7635117174582557 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_0_qL : B6402ProfileSecant.vquotLbQ 1198113463 1 400 60 (5242874/1048575) = (1345402620502902127/938249027584000000) := by
  change ((varsKerDExact 1048575 1198113463 60:ℚ)-varsKerDUpperQ 1048575 ((1198113463:ℚ)-(5242874/1048575)*1048575) 59) / _ = _
  rw [sc_b2_0_src.1, show ((1198113463:ℚ)-(5242874/1048575)*1048575)=(((1192870589:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 1192870589 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 1192870589 1=160918565538620912019 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_0_qR : B6402ProfileSecant.vquotLbQ 1198113463 1 400 60 5 = (1009052034559390933/703686770688000000) := by
  change ((varsKerDExact 1048575 1198113463 60:ℚ)-varsKerDUpperQ 1048575 ((1198113463:ℚ)-5*1048575) 59) / _ = _
  rw [sc_b2_0_src.1, show ((1198113463:ℚ)-5*1048575)=(((1192870588:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 1192870588 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 1192870588 1=160918565261892054668 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_0 : Ticket := ⟨⟨1198113463,5242875,400,60,0,0,1,78517328,(5242874/1048575),5⟩,44,1449771523,1382,377487180,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_0_valid : soundScalarTicket 27000 sc_b2_0=true := by decide +kernel
private theorem sc_b2_0_slope : B6402EndpointBudget.slope sc_b2_0.plan=(276728857351/2684354560000) := by
  change (B6402ProfileSecant.vquotLbQ 1198113463 1 400 60 5-B6402ProfileSecant.vquotLbQ 1198113463 1 400 60 (5242874/1048575))/(_-_)=_
  rw [sc_b2_0_qR,sc_b2_0_qL]; decide +kernel
private def sc_b2_0w : Weights := [(0,(46598889603/8000)),(1,(2912430600187/1000000)),(4,(4368645900281/1000000)),(5,(728107650047/500000)),(6,(2254523565377/20000)),(8,(3954686098229273127/536870912000))]
private def sc_b2_0r : Row := ⟨[(0,(8288330751251/80000)),(1,(8785099813493/80000)),(2,(2254523565377/20000)),(3,(1797462711737/16000)),(22,(-21727927717765330179/2684354560000))],(67664377446841264770331801/938249027584000000)⟩
private theorem sc_b2_0c0 : weightedCost sc_b2_0.plan sc_b2_0.d 0 78517028 5=16576661502502 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78517028+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_0_l0.1,sc_b2_0_l1.1,sc_b2_0_l0.2,sc_b2_0_l1.2]; decide +kernel
private theorem sc_b2_0c1 : weightedCost sc_b2_0.plan sc_b2_0.d 1 78517028 5=17570199626986 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78517028+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_0_l2.1,sc_b2_0_l3.1,sc_b2_0_l2.2,sc_b2_0_l3.2]; decide +kernel
private theorem sc_b2_0c2 : weightedCost sc_b2_0.plan sc_b2_0.d 2 78517028 5=18036188523016 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78517028+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_0_l4.1,sc_b2_0_l5.1,sc_b2_0_l4.2,sc_b2_0_l5.2]; decide +kernel
private theorem sc_b2_0c3 : weightedCost sc_b2_0.plan sc_b2_0.d 3 78517028 5=17974627117370 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78517028+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_0_l6.1,sc_b2_0_l7.1,sc_b2_0_l6.2,sc_b2_0_l7.2]; decide +kernel
private theorem sc_b2_0T : (sc_b2_0.plan.cap:ℚ)-sc_b2_0.plan.s*5=78517028 := by decide +kernel
private theorem sc_b2_0bound : B6402EndpointBudget.rhs sc_b2_0.plan 5=(67664377446841264770331801/938249027584000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_0T]
  change (B6402ProfileSecant.vquotLbQ 1198113463 1 400 60 (5242874/1048575)-B6402EndpointBudget.slope sc_b2_0.plan*(5242874/1048575))*(78517028+1)+
    (5*(varsKerDExact 1048575 1192870588 59:ℚ)-1*((gMoment 1048575 1198113463 60:ℚ)-gMoment 1048575 1192870588 59))/_=_
  rw [sc_b2_0_qL,sc_b2_0_slope,sc_b2_0_cof.1,sc_b2_0_src.2,sc_b2_0_cof.2]; decide +kernel
private theorem sc_b2_0_val : target sc_b2_0.plan sc_b2_0.d 5=sc_b2_0r := by
  unfold target; dsimp only
  rw [sc_b2_0T,sc_b2_0bound,sc_b2_0_slope,sc_b2_0c0,sc_b2_0c1,sc_b2_0c2,sc_b2_0c3]; decide +kernel
private theorem sc_b2_0_prf : certifies 23 (slab2 (5242874/1048575) 5) sc_b2_0w sc_b2_0r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_0 : Covers2 (5242874/1048575) 5 := leaf2 sc_b2_0 sc_b2_0_valid sc_b2_0w (BinaryRowFive.checked_as _ _ sc_b2_0_val sc_b2_0_prf)
private theorem sc_b2_1_src : varsKerDExact 1048575 2397204607 120=156688149012816 ∧ gMoment 1048575 2397204607 120=125480058024423708 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_cof : varsKerDExact 1048575 2391948624 119=154758256518638 ∧ gMoment 1048575 2391948624 119=123626014434971930 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_1_qL : B6402ProfileSecant.vquotLbQ 2397204607 1 800 120 5 = (2465608960049557/1716309196800000) := by
  change ((varsKerDExact 1048575 2397204607 120:ℚ)-varsKerDUpperQ 1048575 ((2397204607:ℚ)-5*1048575) 119) / _ = _
  rw [sc_b2_1_src.1, show ((2397204607:ℚ)-5*1048575)=(((2391961732:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 2391961732 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 2391961732 1=1298219812030983203680 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_1_qR : B6402ProfileSecant.vquotLbQ 2397204607 1 800 120 (401/80) = (20216501055404347421/14060004940185600000) := by
  change ((varsKerDExact 1048575 2397204607 120:ℚ)-varsKerDUpperQ 1048575 ((2397204607:ℚ)-(401/80)*1048575) 119) / _ = _
  rw [sc_b2_1_src.1, show ((2397204607:ℚ)-(401/80)*1048575)=(((38271177997:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38271177997 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38271177997 16=332340534226722632964295 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_1 : Ticket := ⟨⟨2397204607,5255983,800,120,0,0,1,39208996,5,(401/80)⟩,96,2902093687,2767,756547320,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_1_valid : soundScalarTicket 27000 sc_b2_1=true := by decide +kernel
private theorem sc_b2_1_slope : B6402EndpointBudget.slope sc_b2_1.plan=(17822536342499/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 2397204607 1 800 120 (401/80)-B6402ProfileSecant.vquotLbQ 2397204607 1 800 120 5)/(_-_)=_
  rw [sc_b2_1_qR,sc_b2_1_qL]; decide +kernel
private def sc_b2_1w : Weights := [(0,(1161942660569/1000000)),(1,(116194266057/200000)),(2,(1/1000000)),(4,(871456995427/1000000)),(5,(145242832571/500000)),(6,(450805174251683/8000000)),(8,(134768115125076101723/34359738368000))]
private def sc_b2_1r : Row := ⟨[(0,(8558737614537/160000)),(1,(2230787018047/40000)),(2,(18032206970067/320000)),(3,(4418800699669/80000)),(22,(-698793080463628764103/171798691840000))],(1020129615482935329508273/28346784153600000)⟩
private theorem sc_b2_1c0 : weightedCost sc_b2_1.plan sc_b2_1.d 0 39208396 5=34234950458148 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39208396+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_1_l0.1,sc_b2_1_l1.1,sc_b2_1_l0.2,sc_b2_1_l1.2]; decide +kernel
private theorem sc_b2_1c1 : weightedCost sc_b2_1.plan sc_b2_1.d 1 39208396 5=35692592288752 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39208396+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_1_l2.1,sc_b2_1_l3.1,sc_b2_1_l2.2,sc_b2_1_l3.2]; decide +kernel
private theorem sc_b2_1c2 : weightedCost sc_b2_1.plan sc_b2_1.d 2 39208396 5=36064413940134 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39208396+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_1_l4.1,sc_b2_1_l5.1,sc_b2_1_l4.2,sc_b2_1_l5.2]; decide +kernel
private theorem sc_b2_1c3 : weightedCost sc_b2_1.plan sc_b2_1.d 3 39208396 5=35350405597352 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39208396+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_1_l6.1,sc_b2_1_l7.1,sc_b2_1_l6.2,sc_b2_1_l7.2]; decide +kernel
private theorem sc_b2_1T : (sc_b2_1.plan.cap:ℚ)-sc_b2_1.plan.s*5=39208396 := by decide +kernel
private theorem sc_b2_1bound : B6402EndpointBudget.rhs sc_b2_1.plan 5=(1020129615482935329508273/28346784153600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_1T]
  change (B6402ProfileSecant.vquotLbQ 2397204607 1 800 120 5-B6402EndpointBudget.slope sc_b2_1.plan*5)*(39208396+1)+
    (5*(varsKerDExact 1048575 2391948624 119:ℚ)-1*((gMoment 1048575 2397204607 120:ℚ)-gMoment 1048575 2391948624 119))/_=_
  rw [sc_b2_1_qL,sc_b2_1_slope,sc_b2_1_cof.1,sc_b2_1_src.2,sc_b2_1_cof.2]; decide +kernel
private theorem sc_b2_1_val : target sc_b2_1.plan sc_b2_1.d 5=sc_b2_1r := by
  unfold target; dsimp only
  rw [sc_b2_1T,sc_b2_1bound,sc_b2_1_slope,sc_b2_1c0,sc_b2_1c1,sc_b2_1c2,sc_b2_1c3]; decide +kernel
private theorem sc_b2_1_prf : certifies 23 (slab2 5 (401/80)) sc_b2_1w sc_b2_1r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_1 : Covers2 5 (401/80) := leaf2 sc_b2_1 sc_b2_1_valid sc_b2_1w (BinaryRowFive.checked_as _ _ sc_b2_1_val sc_b2_1_prf)
private theorem sc_b2_2_src : varsKerDExact 1048575 2395946335 120=156519368136569 ∧ gMoment 1048575 2395946335 120=125282221905948438 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_cof : varsKerDExact 1048575 2390677245 119=154589477029730 ∧ gMoment 1048575 2390677245 119=123428646107850380 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_2_qL : B6402ProfileSecant.vquotLbQ 2395946335 1 800 120 (401/80) = (4140640586822436965177/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2395946335 120:ℚ)-varsKerDUpperQ 1048575 ((2395946335:ℚ)-(401/80)*1048575) 119) / _ = _
  rw [sc_b2_2_src.1, show ((2395946335:ℚ)-(401/80)*1048575)=(((38251045645:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38251045645 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38251045645 16=331981822530085777665223 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_2_qR : B6402ProfileSecant.vquotLbQ 2395946335 1 800 120 (201/40) = (1036094050216504617593/720575253184512000000) := by
  change ((varsKerDExact 1048575 2395946335 120:ℚ)-varsKerDUpperQ 1048575 ((2395946335:ℚ)-(201/40)*1048575) 119) / _ = _
  rw [sc_b2_2_src.1, show ((2395946335:ℚ)-(201/40)*1048575)=(((19125417965:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 19125417965 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 19125417965 8=82994521729010549040007 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_2 : Ticket := ⟨⟨2395946335,5269090,800,120,0,0,1,39208996,(401/80),(201/40)⟩,96,2902408255,2767,758120160,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_2_valid : soundScalarTicket 27000 sc_b2_2=true := by decide +kernel
private theorem sc_b2_2_slope : B6402EndpointBudget.slope sc_b2_2.plan=(17812812834473/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 2395946335 1 800 120 (201/40)-B6402ProfileSecant.vquotLbQ 2395946335 1 800 120 (401/80))/(_-_)=_
  rw [sc_b2_2_qR,sc_b2_2_qL]; decide +kernel
private def sc_b2_2w : Weights := [(0,(1161942660569/1000000)),(1,(116194266057/200000)),(2,(1/1000000)),(4,(871456995427/1000000)),(5,(145242832571/500000)),(6,(450805174251683/8000000)),(8,(673459332462464414293/171798691840000))]
private def sc_b2_2r : Row := ⟨[(0,(8558737614537/160000)),(1,(2230787018047/40000)),(2,(18032206970067/320000)),(3,(4418800699669/80000)),(22,(-698411837300712669781/171798691840000))],(1671163169524947242063419517/46488726011904000000)⟩
private theorem sc_b2_2c0 : weightedCost sc_b2_2.plan sc_b2_2.d 0 39208396 5=34234950458148 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39208396+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_2_l0.1,sc_b2_2_l1.1,sc_b2_2_l0.2,sc_b2_2_l1.2]; decide +kernel
private theorem sc_b2_2c1 : weightedCost sc_b2_2.plan sc_b2_2.d 1 39208396 5=35692592288752 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39208396+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_2_l2.1,sc_b2_2_l3.1,sc_b2_2_l2.2,sc_b2_2_l3.2]; decide +kernel
private theorem sc_b2_2c2 : weightedCost sc_b2_2.plan sc_b2_2.d 2 39208396 5=36064413940134 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39208396+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_2_l4.1,sc_b2_2_l5.1,sc_b2_2_l4.2,sc_b2_2_l5.2]; decide +kernel
private theorem sc_b2_2c3 : weightedCost sc_b2_2.plan sc_b2_2.d 3 39208396 5=35350405597352 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39208396+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_2_l6.1,sc_b2_2_l7.1,sc_b2_2_l6.2,sc_b2_2_l7.2]; decide +kernel
private theorem sc_b2_2T : (sc_b2_2.plan.cap:ℚ)-sc_b2_2.plan.s*5=39208396 := by decide +kernel
private theorem sc_b2_2bound : B6402EndpointBudget.rhs sc_b2_2.plan 5=(1671163169524947242063419517/46488726011904000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_2T]
  change (B6402ProfileSecant.vquotLbQ 2395946335 1 800 120 (401/80)-B6402EndpointBudget.slope sc_b2_2.plan*(401/80))*(39208396+1)+
    (5*(varsKerDExact 1048575 2390677245 119:ℚ)-1*((gMoment 1048575 2395946335 120:ℚ)-gMoment 1048575 2390677245 119))/_=_
  rw [sc_b2_2_qL,sc_b2_2_slope,sc_b2_2_cof.1,sc_b2_2_src.2,sc_b2_2_cof.2]; decide +kernel
private theorem sc_b2_2_val : target sc_b2_2.plan sc_b2_2.d 5=sc_b2_2r := by
  unfold target; dsimp only
  rw [sc_b2_2T,sc_b2_2bound,sc_b2_2_slope,sc_b2_2c0,sc_b2_2c1,sc_b2_2c2,sc_b2_2c3]; decide +kernel
private theorem sc_b2_2_prf : certifies 23 (slab2 (401/80) (201/40)) sc_b2_2w sc_b2_2r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_2 : Covers2 (401/80) (201/40) := leaf2 sc_b2_2 sc_b2_2_valid sc_b2_2w (BinaryRowFive.checked_as _ _ sc_b2_2_val sc_b2_2_prf)
private theorem sc_b2_3_src : varsKerDExact 1048575 2394688063 120=156350685281239 ∧ gMoment 1048575 2394688063 120=125084609759523614 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_cof : varsKerDExact 1048575 2389405866 119=154420795540670 ∧ gMoment 1048575 2389405866 119=123231501210238250 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_3_qL : B6402ProfileSecant.vquotLbQ 2394688063 1 800 120 (201/40) = (1035162203089995646073/720575253184512000000) := by
  change ((varsKerDExact 1048575 2394688063 120:ℚ)-varsKerDUpperQ 1048575 ((2394688063:ℚ)-(201/40)*1048575) 119) / _ = _
  rw [sc_b2_3_src.1, show ((2394688063:ℚ)-(201/40)*1048575)=(((19115351789:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 19115351789 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 19115351789 8=82904892744122898779527 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_3_qR : B6402ProfileSecant.vquotLbQ 2394688063 1 800 120 (403/80) = (4144382387238078416897/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2394688063 120:ℚ)-varsKerDUpperQ 1048575 ((2394688063:ℚ)-(403/80)*1048575) 119) / _ = _
  rw [sc_b2_3_src.1, show ((2394688063:ℚ)-(403/80)*1048575)=(((38230493863:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38230493863 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38230493863 16=331615837401613499285503 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_3 : Ticket := ⟨⟨2394688063,5282197,800,120,0,0,1,39194828,(201/40),(403/80)⟩,96,2902722823,2768,759693000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_3_valid : soundScalarTicket 27000 sc_b2_3=true := by decide +kernel
private theorem sc_b2_3_slope : B6402EndpointBudget.slope sc_b2_3.plan=(17803089326447/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 2394688063 1 800 120 (403/80)-B6402ProfileSecant.vquotLbQ 2394688063 1 800 120 (201/40))/(_-_)=_
  rw [sc_b2_3_qR,sc_b2_3_qL]; decide +kernel
private def sc_b2_3w : Weights := [(0,(1161522712193/1000000)),(1,(580761356097/1000000)),(2,(1/1000000)),(4,(174228406829/200000)),(5,(9074396189/31250)),(6,(450642273952583/8000000)),(8,(672834873444075317691/171798691840000))]
private def sc_b2_3r : Row := ⟨[(0,(1711128979197/32000)),(1,(2229980915519/40000)),(2,(18025690958103/320000)),(3,(1104300986647/20000)),(22,(-697778359968219474363/171798691840000))],(17243451940162111744374969563/480383502123008000000)⟩
private theorem sc_b2_3c0 : weightedCost sc_b2_3.plan sc_b2_3.d 0 39194228 5=34222579583940 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39194228+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_3_l0.1,sc_b2_3_l1.1,sc_b2_3_l0.2,sc_b2_3_l1.2]; decide +kernel
private theorem sc_b2_3c1 : weightedCost sc_b2_3.plan sc_b2_3.d 1 39194228 5=35679694648304 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39194228+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_3_l2.1,sc_b2_3_l3.1,sc_b2_3_l2.2,sc_b2_3_l3.2]; decide +kernel
private theorem sc_b2_3c2 : weightedCost sc_b2_3.plan sc_b2_3.d 2 39194228 5=36051381916206 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39194228+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_3_l4.1,sc_b2_3_l5.1,sc_b2_3_l4.2,sc_b2_3_l5.2]; decide +kernel
private theorem sc_b2_3c3 : weightedCost sc_b2_3.plan sc_b2_3.d 3 39194228 5=35337631572704 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39194228+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_3_l6.1,sc_b2_3_l7.1,sc_b2_3_l6.2,sc_b2_3_l7.2]; decide +kernel
private theorem sc_b2_3T : (sc_b2_3.plan.cap:ℚ)-sc_b2_3.plan.s*5=39194228 := by decide +kernel
private theorem sc_b2_3bound : B6402EndpointBudget.rhs sc_b2_3.plan 5=(17243451940162111744374969563/480383502123008000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_3T]
  change (B6402ProfileSecant.vquotLbQ 2394688063 1 800 120 (201/40)-B6402EndpointBudget.slope sc_b2_3.plan*(201/40))*(39194228+1)+
    (5*(varsKerDExact 1048575 2389405866 119:ℚ)-1*((gMoment 1048575 2394688063 120:ℚ)-gMoment 1048575 2389405866 119))/_=_
  rw [sc_b2_3_qL,sc_b2_3_slope,sc_b2_3_cof.1,sc_b2_3_src.2,sc_b2_3_cof.2]; decide +kernel
private theorem sc_b2_3_val : target sc_b2_3.plan sc_b2_3.d 5=sc_b2_3r := by
  unfold target; dsimp only
  rw [sc_b2_3T,sc_b2_3bound,sc_b2_3_slope,sc_b2_3c0,sc_b2_3c1,sc_b2_3c2,sc_b2_3c3]; decide +kernel
private theorem sc_b2_3_prf : certifies 23 (slab2 (201/40) (403/80)) sc_b2_3w sc_b2_3r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_3 : Covers2 (201/40) (403/80) := leaf2 sc_b2_3 sc_b2_3_valid sc_b2_3w (BinaryRowFive.checked_as _ _ sc_b2_3_val sc_b2_3_prf)
private theorem sc_b2_4_src : varsKerDExact 1048575 2393429791 120=156182091004627 ∧ gMoment 1048575 2393429791 120=124887199898878322 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_cof : varsKerDExact 1048575 2388134487 119=154252203441829 ∧ gMoment 1048575 2388134487 119=123034560003336322 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_4_qL : B6402ProfileSecant.vquotLbQ 2393429791 1 800 120 (403/80) = (828129892562568972493/576460202547609600000) := by
  change ((varsKerDExact 1048575 2393429791 120:ℚ)-varsKerDUpperQ 1048575 ((2393429791:ℚ)-(403/80)*1048575) 119) / _ = _
  rw [sc_b2_4_src.1, show ((2393429791:ℚ)-(403/80)*1048575)=(((38210361511:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38210361511 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38210361511 16=331257517219149152500735 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_4_qR : B6402ProfileSecant.vquotLbQ 2393429791 1 800 120 (101/20) = (51804762481568187781/36028762659225600000) := by
  change ((varsKerDExact 1048575 2393429791 120:ℚ)-varsKerDUpperQ 1048575 ((2393429791:ℚ)-(101/20)*1048575) 119) / _ = _
  rw [sc_b2_4_src.1, show ((2393429791:ℚ)-(101/20)*1048575)=(((9552537949:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 9552537949 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 9552537949 4=20703361605214783896295 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_4 : Ticket := ⟨⟨2393429791,5295304,800,120,0,0,1,39194828,(403/80),(101/20)⟩,96,2903037391,2768,761265840,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_4_valid : soundScalarTicket 27000 sc_b2_4=true := by decide +kernel
private theorem sc_b2_4_slope : B6402EndpointBudget.slope sc_b2_4.plan=(17793365818421/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 2393429791 1 800 120 (101/20)-B6402ProfileSecant.vquotLbQ 2393429791 1 800 120 (403/80))/(_-_)=_
  rw [sc_b2_4_qR,sc_b2_4_qL]; decide +kernel
private def sc_b2_4w : Weights := [(0,(1161522712193/1000000)),(1,(580761356097/1000000)),(2,(1/1000000)),(4,(174228406829/200000)),(5,(9074396189/31250)),(6,(450642273952583/8000000)),(8,(672453768043820935737/171798691840000))]
private def sc_b2_4r : Row := ⟨[(0,(1711128979197/32000)),(1,(2229980915519/40000)),(2,(18025690958103/320000)),(3,(1104300986647/20000)),(22,(-697397254567965092409/171798691840000))],(1722443515342604918270895203/48038350212300800000)⟩
private theorem sc_b2_4c0 : weightedCost sc_b2_4.plan sc_b2_4.d 0 39194228 5=34222579583940 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39194228+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_4_l0.1,sc_b2_4_l1.1,sc_b2_4_l0.2,sc_b2_4_l1.2]; decide +kernel
private theorem sc_b2_4c1 : weightedCost sc_b2_4.plan sc_b2_4.d 1 39194228 5=35679694648304 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39194228+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_4_l2.1,sc_b2_4_l3.1,sc_b2_4_l2.2,sc_b2_4_l3.2]; decide +kernel
private theorem sc_b2_4c2 : weightedCost sc_b2_4.plan sc_b2_4.d 2 39194228 5=36051381916206 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39194228+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_4_l4.1,sc_b2_4_l5.1,sc_b2_4_l4.2,sc_b2_4_l5.2]; decide +kernel
private theorem sc_b2_4c3 : weightedCost sc_b2_4.plan sc_b2_4.d 3 39194228 5=35337631572704 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39194228+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_4_l6.1,sc_b2_4_l7.1,sc_b2_4_l6.2,sc_b2_4_l7.2]; decide +kernel
private theorem sc_b2_4T : (sc_b2_4.plan.cap:ℚ)-sc_b2_4.plan.s*5=39194228 := by decide +kernel
private theorem sc_b2_4bound : B6402EndpointBudget.rhs sc_b2_4.plan 5=(1722443515342604918270895203/48038350212300800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_4T]
  change (B6402ProfileSecant.vquotLbQ 2393429791 1 800 120 (403/80)-B6402EndpointBudget.slope sc_b2_4.plan*(403/80))*(39194228+1)+
    (5*(varsKerDExact 1048575 2388134487 119:ℚ)-1*((gMoment 1048575 2393429791 120:ℚ)-gMoment 1048575 2388134487 119))/_=_
  rw [sc_b2_4_qL,sc_b2_4_slope,sc_b2_4_cof.1,sc_b2_4_src.2,sc_b2_4_cof.2]; decide +kernel
private theorem sc_b2_4_val : target sc_b2_4.plan sc_b2_4.d 5=sc_b2_4r := by
  unfold target; dsimp only
  rw [sc_b2_4T,sc_b2_4bound,sc_b2_4_slope,sc_b2_4c0,sc_b2_4c1,sc_b2_4c2,sc_b2_4c3]; decide +kernel
private theorem sc_b2_4_prf : certifies 23 (slab2 (403/80) (101/20)) sc_b2_4w sc_b2_4r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_4 : Covers2 (403/80) (101/20) := leaf2 sc_b2_4 sc_b2_4_valid sc_b2_4w (BinaryRowFive.checked_as _ _ sc_b2_4_val sc_b2_4_prf)
private theorem sc_b2_5_src : varsKerDExact 1048575 2392171519 120=156013585144410 ∧ gMoment 1048575 2392171519 120=124689991851930360 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_cof : varsKerDExact 1048575 2386863108 119=154083700619039 ∧ gMoment 1048575 2386863108 119=122837822121453752 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_5_qL : B6402ProfileSecant.vquotLbQ 2392171519 1 800 120 (101/20) = (258790136849710502681/180143813296128000000) := by
  change ((varsKerDExact 1048575 2392171519 120:ℚ)-varsKerDUpperQ 1048575 ((2392171519:ℚ)-(101/20)*1048575) 119) / _ = _
  rw [sc_b2_5_src.1, show ((2392171519:ℚ)-(101/20)*1048575)=(((9547504861:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 9547504861 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 9547504861 4=20680978828628653113319 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_5_qR : B6402ProfileSecant.vquotLbQ 2392171519 1 800 120 (81/16) = (4144371686142492530321/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2392171519 120:ℚ)-varsKerDUpperQ 1048575 ((2392171519:ℚ)-(81/16)*1048575) 119) / _ = _
  rw [sc_b2_5_src.1, show ((2392171519:ℚ)-(81/16)*1048575)=(((38189809729:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38189809729 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38189809729 16=330891931761511325325679 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_5 : Ticket := ⟨⟨2392171519,5308411,800,120,0,0,1,39194828,(101/20),(81/16)⟩,96,2903351959,2768,762838680,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_5_valid : soundScalarTicket 27000 sc_b2_5=true := by decide +kernel
private theorem sc_b2_5_slope : B6402EndpointBudget.slope sc_b2_5.plan=(3556728462079/34359738368000) := by
  change (B6402ProfileSecant.vquotLbQ 2392171519 1 800 120 (81/16)-B6402ProfileSecant.vquotLbQ 2392171519 1 800 120 (101/20))/(_-_)=_
  rw [sc_b2_5_qR,sc_b2_5_qL]; decide +kernel
private def sc_b2_5w : Weights := [(0,(1161522712193/1000000)),(1,(580761356097/1000000)),(2,(1/1000000)),(4,(174228406829/200000)),(5,(9074396189/31250)),(6,(450642273952583/8000000)),(8,(672072662643566553783/171798691840000))]
private def sc_b2_5r : Row := ⟨[(0,(1711128979197/32000)),(1,(2229980915519/40000)),(2,(18025690958103/320000)),(3,(1104300986647/20000)),(22,(-139403229833542142091/34359738368000))],(8602696624102690579012311257/240191751061504000000)⟩
private theorem sc_b2_5c0 : weightedCost sc_b2_5.plan sc_b2_5.d 0 39194228 5=34222579583940 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39194228+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_5_l0.1,sc_b2_5_l1.1,sc_b2_5_l0.2,sc_b2_5_l1.2]; decide +kernel
private theorem sc_b2_5c1 : weightedCost sc_b2_5.plan sc_b2_5.d 1 39194228 5=35679694648304 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39194228+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_5_l2.1,sc_b2_5_l3.1,sc_b2_5_l2.2,sc_b2_5_l3.2]; decide +kernel
private theorem sc_b2_5c2 : weightedCost sc_b2_5.plan sc_b2_5.d 2 39194228 5=36051381916206 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39194228+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_5_l4.1,sc_b2_5_l5.1,sc_b2_5_l4.2,sc_b2_5_l5.2]; decide +kernel
private theorem sc_b2_5c3 : weightedCost sc_b2_5.plan sc_b2_5.d 3 39194228 5=35337631572704 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39194228+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_5_l6.1,sc_b2_5_l7.1,sc_b2_5_l6.2,sc_b2_5_l7.2]; decide +kernel
private theorem sc_b2_5T : (sc_b2_5.plan.cap:ℚ)-sc_b2_5.plan.s*5=39194228 := by decide +kernel
private theorem sc_b2_5bound : B6402EndpointBudget.rhs sc_b2_5.plan 5=(8602696624102690579012311257/240191751061504000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_5T]
  change (B6402ProfileSecant.vquotLbQ 2392171519 1 800 120 (101/20)-B6402EndpointBudget.slope sc_b2_5.plan*(101/20))*(39194228+1)+
    (5*(varsKerDExact 1048575 2386863108 119:ℚ)-1*((gMoment 1048575 2392171519 120:ℚ)-gMoment 1048575 2386863108 119))/_=_
  rw [sc_b2_5_qL,sc_b2_5_slope,sc_b2_5_cof.1,sc_b2_5_src.2,sc_b2_5_cof.2]; decide +kernel
private theorem sc_b2_5_val : target sc_b2_5.plan sc_b2_5.d 5=sc_b2_5r := by
  unfold target; dsimp only
  rw [sc_b2_5T,sc_b2_5bound,sc_b2_5_slope,sc_b2_5c0,sc_b2_5c1,sc_b2_5c2,sc_b2_5c3]; decide +kernel
private theorem sc_b2_5_prf : certifies 23 (slab2 (101/20) (81/16)) sc_b2_5w sc_b2_5r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_5 : Covers2 (101/20) (81/16) := leaf2 sc_b2_5 sc_b2_5_valid sc_b2_5w (BinaryRowFive.checked_as _ _ sc_b2_5_val sc_b2_5_prf)
private theorem sc_b2_6_src : varsKerDExact 1048575 2390913151 120=155845154805486 ∧ gMoment 1048575 2390913151 120=124492970383168620 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_cof : varsKerDExact 1048575 2385591632 119=153915274116487 ∧ gMoment 1048575 2385591632 119=122641272226824004 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_6_qL : B6402ProfileSecant.vquotLbQ 2390913151 1 800 120 (81/16) = (828125320305796156957/576460202547609600000) := by
  change ((varsKerDExact 1048575 2390913151 120:ℚ)-varsKerDUpperQ 1048575 ((2390913151:ℚ)-(81/16)*1048575) 119) / _ = _
  rw [sc_b2_6_src.1, show ((2390913151:ℚ)-(81/16)*1048575)=(((38169675841:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38169675841 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38169675841 16=330533975792403783272815 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_6_qR : B6402ProfileSecant.vquotLbQ 2390913151 1 800 120 (203/40) = (41443540587566451689/28823010127380480000) := by
  change ((varsKerDExact 1048575 2390913151 120:ℚ)-varsKerDUpperQ 1048575 ((2390913151:ℚ)-(203/40)*1048575) 119) / _ = _
  rw [sc_b2_6_src.1, show ((2390913151:ℚ)-(203/40)*1048575)=(((19084733063:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 19084733063 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 19084733063 8=82632562083794029722175 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_6 : Ticket := ⟨⟨2390913151,5321519,800,120,0,0,1,39180671,(81/16),(203/40)⟩,96,2903666551,2769,764411640,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_6_valid : soundScalarTicket 27000 sc_b2_6=true := by decide +kernel
private theorem sc_b2_6_slope : B6402EndpointBudget.slope sc_b2_6.plan=(17773918068161/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 2390913151 1 800 120 (203/40)-B6402ProfileSecant.vquotLbQ 2390913151 1 800 120 (81/16))/(_-_)=_
  rw [sc_b2_6_qR,sc_b2_6_qL]; decide +kernel
private def sc_b2_6w : Weights := [(0,(232220617973/200000)),(1,(580551544933/1000000)),(2,(1/1000000)),(4,(870827317399/1000000)),(5,(145137886233/500000)),(6,(900959000257741/16000000)),(8,(83931114302598502821/21474836480000))]
private def sc_b2_6r : Row := ⟨[(0,(2138138644653/40000)),(1,(2229175438847/40000)),(2,(36038360010309/640000)),(3,(35324867465777/640000)),(22,(-87047923704081110949/21474836480000))],(429502905420368560070708923/12009587553075200000)⟩
private theorem sc_b2_6c0 : weightedCost sc_b2_6.plan sc_b2_6.d 0 39180071 5=34210218314448 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39180071+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_6_l0.1,sc_b2_6_l1.1,sc_b2_6_l0.2,sc_b2_6_l1.2]; decide +kernel
private theorem sc_b2_6c1 : weightedCost sc_b2_6.plan sc_b2_6.d 1 39180071 5=35666807021552 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39180071+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_6_l2.1,sc_b2_6_l3.1,sc_b2_6_l2.2,sc_b2_6_l3.2]; decide +kernel
private theorem sc_b2_6c2 : weightedCost sc_b2_6.plan sc_b2_6.d 2 39180071 5=36038360010309 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39180071+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_6_l4.1,sc_b2_6_l5.1,sc_b2_6_l4.2,sc_b2_6_l5.2]; decide +kernel
private theorem sc_b2_6c3 : weightedCost sc_b2_6.plan sc_b2_6.d 3 39180071 5=35324867465777 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39180071+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_6_l6.1,sc_b2_6_l7.1,sc_b2_6_l6.2,sc_b2_6_l7.2]; decide +kernel
private theorem sc_b2_6T : (sc_b2_6.plan.cap:ℚ)-sc_b2_6.plan.s*5=39180071 := by decide +kernel
private theorem sc_b2_6bound : B6402EndpointBudget.rhs sc_b2_6.plan 5=(429502905420368560070708923/12009587553075200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_6T]
  change (B6402ProfileSecant.vquotLbQ 2390913151 1 800 120 (81/16)-B6402EndpointBudget.slope sc_b2_6.plan*(81/16))*(39180071+1)+
    (5*(varsKerDExact 1048575 2385591632 119:ℚ)-1*((gMoment 1048575 2390913151 120:ℚ)-gMoment 1048575 2385591632 119))/_=_
  rw [sc_b2_6_qL,sc_b2_6_slope,sc_b2_6_cof.1,sc_b2_6_src.2,sc_b2_6_cof.2]; decide +kernel
private theorem sc_b2_6_val : target sc_b2_6.plan sc_b2_6.d 5=sc_b2_6r := by
  unfold target; dsimp only
  rw [sc_b2_6T,sc_b2_6bound,sc_b2_6_slope,sc_b2_6c0,sc_b2_6c1,sc_b2_6c2,sc_b2_6c3]; decide +kernel
private theorem sc_b2_6_prf : certifies 23 (slab2 (81/16) (203/40)) sc_b2_6w sc_b2_6r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_6 : Covers2 (81/16) (203/40) := leaf2 sc_b2_6 sc_b2_6_valid sc_b2_6w (BinaryRowFive.checked_as _ _ sc_b2_6_val sc_b2_6_prf)
private theorem sc_b2_7_src : varsKerDExact 1048575 2389654879 120=155676828795290 ∧ gMoment 1048575 2389654879 120=124296172537301760 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_cof : varsKerDExact 1048575 2384320253 119=153746958249221 ∧ gMoment 1048575 2384320253 119=122444959800928816 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_7_qL : B6402ProfileSecant.vquotLbQ 2389654879 1 800 120 (203/40) = (94104771488263020259/65506841198592000000) := by
  change ((varsKerDExact 1048575 2389654879 120:ℚ)-varsKerDUpperQ 1048575 ((2389654879:ℚ)-(203/40)*1048575) 119) / _ = _
  rw [sc_b2_7_src.1, show ((2389654879:ℚ)-(203/40)*1048575)=(((19074666887:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 19074666887 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 19074666887 8=82543128859687967193151 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_7_qR : B6402ProfileSecant.vquotLbQ 2389654879 1 800 120 (407/80) = (376757760322341054811/262027364794368000000) := by
  change ((varsKerDExact 1048575 2389654879 120:ℚ)-varsKerDUpperQ 1048575 ((2389654879:ℚ)-(407/80)*1048575) 119) / _ = _
  rw [sc_b2_7_src.1, show ((2389654879:ℚ)-(407/80)*1048575)=(((38149124059:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 38149124059 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 38149124059 16=330168790020689690061079 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_7 : Ticket := ⟨⟨2389654879,5334626,800,120,0,0,1,39180671,(203/40),(407/80)⟩,96,2903981119,2769,765984480,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_7_valid : soundScalarTicket 27000 sc_b2_7=true := by decide +kernel
private theorem sc_b2_7_slope : B6402EndpointBudget.slope sc_b2_7.plan=(3552838912027/34359738368000) := by
  change (B6402ProfileSecant.vquotLbQ 2389654879 1 800 120 (407/80)-B6402ProfileSecant.vquotLbQ 2389654879 1 800 120 (203/40))/(_-_)=_
  rw [sc_b2_7_qR,sc_b2_7_qL]; decide +kernel
private def sc_b2_7w : Weights := [(0,(232220617973/200000)),(1,(580551544933/1000000)),(2,(1/1000000)),(4,(870827317399/1000000)),(5,(145137886233/500000)),(6,(900959000257741/16000000)),(8,(83883493334529595587/21474836480000))]
private def sc_b2_7r : Row := ⟨[(0,(2138138644653/40000)),(1,(2229175438847/40000)),(2,(36038360010309/640000)),(3,(35324867465777/640000)),(22,(-17400060547202440743/4294967296000))],(195012195334375687258584279/5458903433216000000)⟩
private theorem sc_b2_7c0 : weightedCost sc_b2_7.plan sc_b2_7.d 0 39180071 5=34210218314448 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39180071+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_7_l0.1,sc_b2_7_l1.1,sc_b2_7_l0.2,sc_b2_7_l1.2]; decide +kernel
private theorem sc_b2_7c1 : weightedCost sc_b2_7.plan sc_b2_7.d 1 39180071 5=35666807021552 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39180071+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_7_l2.1,sc_b2_7_l3.1,sc_b2_7_l2.2,sc_b2_7_l3.2]; decide +kernel
private theorem sc_b2_7c2 : weightedCost sc_b2_7.plan sc_b2_7.d 2 39180071 5=36038360010309 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39180071+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_7_l4.1,sc_b2_7_l5.1,sc_b2_7_l4.2,sc_b2_7_l5.2]; decide +kernel
private theorem sc_b2_7c3 : weightedCost sc_b2_7.plan sc_b2_7.d 3 39180071 5=35324867465777 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39180071+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_7_l6.1,sc_b2_7_l7.1,sc_b2_7_l6.2,sc_b2_7_l7.2]; decide +kernel
private theorem sc_b2_7T : (sc_b2_7.plan.cap:ℚ)-sc_b2_7.plan.s*5=39180071 := by decide +kernel
private theorem sc_b2_7bound : B6402EndpointBudget.rhs sc_b2_7.plan 5=(195012195334375687258584279/5458903433216000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_7T]
  change (B6402ProfileSecant.vquotLbQ 2389654879 1 800 120 (203/40)-B6402EndpointBudget.slope sc_b2_7.plan*(203/40))*(39180071+1)+
    (5*(varsKerDExact 1048575 2384320253 119:ℚ)-1*((gMoment 1048575 2389654879 120:ℚ)-gMoment 1048575 2384320253 119))/_=_
  rw [sc_b2_7_qL,sc_b2_7_slope,sc_b2_7_cof.1,sc_b2_7_src.2,sc_b2_7_cof.2]; decide +kernel
private theorem sc_b2_7_val : target sc_b2_7.plan sc_b2_7.d 5=sc_b2_7r := by
  unfold target; dsimp only
  rw [sc_b2_7T,sc_b2_7bound,sc_b2_7_slope,sc_b2_7c0,sc_b2_7c1,sc_b2_7c2,sc_b2_7c3]; decide +kernel
private theorem sc_b2_7_prf : certifies 23 (slab2 (203/40) (407/80)) sc_b2_7w sc_b2_7r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_7 : Covers2 (203/40) (407/80) := leaf2 sc_b2_7 sc_b2_7_valid sc_b2_7w (BinaryRowFive.checked_as _ _ sc_b2_7_val sc_b2_7_prf)
private theorem sc_b2_8_src : varsKerDExact 1048575 2985495759 150=303434432628770 ∧ gMoment 1048575 2985495759 150=302723391366175010 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_cof : varsKerDExact 1048575 2980148026 149=300418312706464 ∧ gMoment 1048575 2980148026 149=299106645117718044 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l0 : rankKerD 1240 150=218114895 ∧ localMoment 1240 150=191332671495 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l1 : rankKerD 1240 149=216750880 ∧ localMoment 1240 149=190060852355 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l2 : rankKerD 1120 150=176834235 ∧ localMoment 1120 150=140994492535 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l3 : rankKerD 1119 149=175411835 ∧ localMoment 1119 149=139682413420 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l4 : rankKerD 1000 150=139887975 ∧ localMoment 1000 150=100365369575 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l5 : rankKerD 998 149=138450449 ∧ localMoment 998 149=99101175327 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l6 : rankKerD 880 150=107276115 ∧ localMoment 880 150=68405046615 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_l7 : rankKerD 877 149=105866722 ∧ localMoment 877 149=67257744598 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_8_qL : B6402ProfileSecant.vquotLbQ 2985495759 1 1000 150 (407/80) = (6471202085204932634701/4503595332403200000000) := by
  change ((varsKerDExact 1048575 2985495759 150:ℚ)-varsKerDUpperQ 1048575 ((2985495759:ℚ)-(407/80)*1048575) 149) / _ = _
  rw [sc_b2_8_src.1, show ((2985495759:ℚ)-(407/80)*1048575)=(((47682578139:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 47682578139 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 47682578139 16=645148658791518272997299 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_8_qR : B6402ProfileSecant.vquotLbQ 2985495759 1 1000 150 (51/10) = (101203543031357509309/70368677068800000000) := by
  change ((varsKerDExact 1048575 2985495759 150:ℚ)-varsKerDUpperQ 1048575 ((2985495759:ℚ)-(51/10)*1048575) 149) / _ = _
  rw [sc_b2_8_src.1, show ((2985495759:ℚ)-(51/10)*1048575)=(((5960296053:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 5960296053 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 5960296053 2=10080356783167442578691 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_8 : Ticket := ⟨⟨2985495759,5347733,1000,150,0,0,1,31336613,(407/80),(51/10)⟩,120,3630369609,3462,959446650,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_8_valid : soundScalarTicket 27000 sc_b2_8=true := by decide +kernel
private theorem sc_b2_8_slope : B6402EndpointBudget.slope sc_b2_8.plan=(5554842335501/53687091200000) := by
  change (B6402ProfileSecant.vquotLbQ 2985495759 1 1000 150 (51/10)-B6402ProfileSecant.vquotLbQ 2985495759 1 1000 150 (407/80))/(_-_)=_
  rw [sc_b2_8_qR,sc_b2_8_qL]; decide +kernel
private def sc_b2_8w : Weights := [(0,(947698713601/1000000)),(1,(473849356801/1000000)),(2,(1/1000000)),(4,(710774035201/1000000)),(5,(148077924/625)),(6,(22522773645231/500000)),(8,(20963236452947217483/6710886400000))]
private def sc_b2_8r : Row := ⟨[(0,(2137120023461/50000)),(1,(2228584896683/50000)),(2,(45045547290461/1000000)),(3,(8832785880429/200000)),(22,(-21758222995837713483/6710886400000))],(669219314069573253452180867/23456225689600000000)⟩
private theorem sc_b2_8c0 : weightedCost sc_b2_8.plan sc_b2_8.d 0 31335863 5=42742400469220 := by
  change ((rankKerD 1240 150:ℚ)-rankKerD 1240 149)*(31335863+1)+5*(rankKerD 1240 149:ℚ)-1*((localMoment 1240 150:ℚ)-localMoment 1240 149)=_
  rw [sc_b2_8_l0.1,sc_b2_8_l1.1,sc_b2_8_l0.2,sc_b2_8_l1.2]; decide +kernel
private theorem sc_b2_8c1 : weightedCost sc_b2_8.plan sc_b2_8.d 1 31335863 5=44571697933660 := by
  change ((rankKerD 1120 150:ℚ)-rankKerD 1119 149)*(31335863+1)+5*(rankKerD 1119 149:ℚ)-1*((localMoment 1120 150:ℚ)-localMoment 1119 149)=_
  rw [sc_b2_8_l2.1,sc_b2_8_l3.1,sc_b2_8_l2.2,sc_b2_8_l3.2]; decide +kernel
private theorem sc_b2_8c2 : weightedCost sc_b2_8.plan sc_b2_8.d 2 31335863 5=45045547290461 := by
  change ((rankKerD 1000 150:ℚ)-rankKerD 998 149)*(31335863+1)+5*(rankKerD 998 149:ℚ)-1*((localMoment 1000 150:ℚ)-localMoment 998 149)=_
  rw [sc_b2_8_l4.1,sc_b2_8_l5.1,sc_b2_8_l4.2,sc_b2_8_l5.2]; decide +kernel
private theorem sc_b2_8c3 : weightedCost sc_b2_8.plan sc_b2_8.d 3 31335863 5=44163929402145 := by
  change ((rankKerD 880 150:ℚ)-rankKerD 877 149)*(31335863+1)+5*(rankKerD 877 149:ℚ)-1*((localMoment 880 150:ℚ)-localMoment 877 149)=_
  rw [sc_b2_8_l6.1,sc_b2_8_l7.1,sc_b2_8_l6.2,sc_b2_8_l7.2]; decide +kernel
private theorem sc_b2_8T : (sc_b2_8.plan.cap:ℚ)-sc_b2_8.plan.s*5=31335863 := by decide +kernel
private theorem sc_b2_8bound : B6402EndpointBudget.rhs sc_b2_8.plan 5=(669219314069573253452180867/23456225689600000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_8T]
  change (B6402ProfileSecant.vquotLbQ 2985495759 1 1000 150 (407/80)-B6402EndpointBudget.slope sc_b2_8.plan*(407/80))*(31335863+1)+
    (5*(varsKerDExact 1048575 2980148026 149:ℚ)-1*((gMoment 1048575 2985495759 150:ℚ)-gMoment 1048575 2980148026 149))/_=_
  rw [sc_b2_8_qL,sc_b2_8_slope,sc_b2_8_cof.1,sc_b2_8_src.2,sc_b2_8_cof.2]; decide +kernel
private theorem sc_b2_8_val : target sc_b2_8.plan sc_b2_8.d 5=sc_b2_8r := by
  unfold target; dsimp only
  rw [sc_b2_8T,sc_b2_8bound,sc_b2_8_slope,sc_b2_8c0,sc_b2_8c1,sc_b2_8c2,sc_b2_8c3]; decide +kernel
private theorem sc_b2_8_prf : certifies 23 (slab2 (407/80) (51/10)) sc_b2_8w sc_b2_8r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_8 : Covers2 (407/80) (51/10) := leaf2 sc_b2_8 sc_b2_8_valid sc_b2_8w (BinaryRowFive.checked_as _ _ sc_b2_8_val sc_b2_8_prf)
private theorem sc_b2_9_src : varsKerDExact 1048575 3580707503 180=523430275737096 ∧ gMoment 1048575 3580707503 180=626383123551331902 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_cof : varsKerDExact 1048575 3575346663 179=519086407492210 ∧ gMoment 1048575 3575346663 179=620132696725455450 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l0 : rankKerD 1488 180=376654026 ∧ localMoment 1488 180=396523081193 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l1 : rankKerD 1488 179=374690124 ∧ localMoment 1488 179=394325427637 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l2 : rankKerD 1344 180=305364450 ∧ localMoment 1344 180=292200093305 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l3 : rankKerD 1343 179=303316194 ∧ localMoment 1343 179=289932411127 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l4 : rankKerD 1200 180=241560570 ∧ localMoment 1200 180=207998656265 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l5 : rankKerD 1198 179=239490239 ∧ localMoment 1198 179=205813255467 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l6 : rankKerD 1056 180=185242386 ∧ localMoment 1056 180=141762889625 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_l7 : rankKerD 1053 179=183212259 ∧ localMoment 1053 179=139779047907 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_9_qL : B6402ProfileSecant.vquotLbQ 3580707503 1 1200 180 (51/10) = (145624327685914504913/101330894979072000000) := by
  change ((varsKerDExact 1048575 3580707503 180:ℚ)-varsKerDUpperQ 1048575 ((3580707503:ℚ)-(51/10)*1048575) 179) / _ = _
  rw [sc_b2_9_src.1, show ((3580707503:ℚ)-(51/10)*1048575)=(((7150719541:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 179 (by decide) 7150719541 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 179 7150719541 2=17417764516506899517487 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_9_qR : B6402ProfileSecant.vquotLbQ 3580707503 1 1200 180 (409/80) = (9328346532826438057937/6485177278660608000000) := by
  change ((varsKerDExact 1048575 3580707503 180:ℚ)-varsKerDUpperQ 1048575 ((3580707503:ℚ)-(409/80)*1048575) 179) / _ = _
  rw [sc_b2_9_src.1, show ((3580707503:ℚ)-(409/80)*1048575)=(((57205546613:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 179 (by decide) 57205546613 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 179 57205546613 16=1114728539495513659375663 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_9 : Ticket := ⟨⟨3580707503,5360840,1200,180,0,0,1,26109444,(51/10),(409/80)⟩,144,4356915383,4155,1153695240,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_9_valid : soundScalarTicket 27000 sc_b2_9=true := by decide +kernel
private theorem sc_b2_9_slope : B6402EndpointBudget.slope sc_b2_9.plan=(13334860688569/128849018880000) := by
  change (B6402ProfileSecant.vquotLbQ 3580707503 1 1200 180 (409/80)-B6402ProfileSecant.vquotLbQ 3580707503 1 1200 180 (51/10))/(_-_)=_
  rw [sc_b2_9_qR,sc_b2_9_qL]; decide +kernel
private def sc_b2_9w : Weights := [(0,(800151781223/1000000)),(1,(400075890611/1000000)),(4,(600113835917/1000000)),(5,(100018972653/500000)),(6,(750726974011/20000)),(8,(335266476150841481017/128849018880000))]
private def sc_b2_9r : Row := ⟨[(0,(25637149769827/720000)),(1,(6684529105789/180000)),(2,(750726974011/20000)),(3,(6625324294349/180000)),(22,(-69630762071246944421/25769803776000))],(3848866538151458497819008161/162129431966515200000)⟩
private theorem sc_b2_9c0 : weightedCost sc_b2_9.plan sc_b2_9.d 0 26108544 5=51274299539654 := by
  change ((rankKerD 1488 180:ℚ)-rankKerD 1488 179)*(26108544+1)+5*(rankKerD 1488 179:ℚ)-1*((localMoment 1488 180:ℚ)-localMoment 1488 179)=_
  rw [sc_b2_9_l0.1,sc_b2_9_l1.1,sc_b2_9_l0.2,sc_b2_9_l1.2]; decide +kernel
private theorem sc_b2_9c1 : weightedCost sc_b2_9.plan sc_b2_9.d 1 26108544 5=53476232846312 := by
  change ((rankKerD 1344 180:ℚ)-rankKerD 1343 179)*(26108544+1)+5*(rankKerD 1343 179:ℚ)-1*((localMoment 1344 180:ℚ)-localMoment 1343 179)=_
  rw [sc_b2_9_l2.1,sc_b2_9_l3.1,sc_b2_9_l2.2,sc_b2_9_l3.2]; decide +kernel
private theorem sc_b2_9c2 : weightedCost sc_b2_9.plan sc_b2_9.d 2 26108544 5=54052342128792 := by
  change ((rankKerD 1200 180:ℚ)-rankKerD 1198 179)*(26108544+1)+5*(rankKerD 1198 179:ℚ)-1*((localMoment 1200 180:ℚ)-localMoment 1198 179)=_
  rw [sc_b2_9_l4.1,sc_b2_9_l5.1,sc_b2_9_l4.2,sc_b2_9_l5.2]; decide +kernel
private theorem sc_b2_9c3 : weightedCost sc_b2_9.plan sc_b2_9.d 3 26108544 5=53002594354792 := by
  change ((rankKerD 1056 180:ℚ)-rankKerD 1053 179)*(26108544+1)+5*(rankKerD 1053 179:ℚ)-1*((localMoment 1056 180:ℚ)-localMoment 1053 179)=_
  rw [sc_b2_9_l6.1,sc_b2_9_l7.1,sc_b2_9_l6.2,sc_b2_9_l7.2]; decide +kernel
private theorem sc_b2_9T : (sc_b2_9.plan.cap:ℚ)-sc_b2_9.plan.s*5=26108544 := by decide +kernel
private theorem sc_b2_9bound : B6402EndpointBudget.rhs sc_b2_9.plan 5=(3848866538151458497819008161/162129431966515200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_9T]
  change (B6402ProfileSecant.vquotLbQ 3580707503 1 1200 180 (51/10)-B6402EndpointBudget.slope sc_b2_9.plan*(51/10))*(26108544+1)+
    (5*(varsKerDExact 1048575 3575346663 179:ℚ)-1*((gMoment 1048575 3580707503 180:ℚ)-gMoment 1048575 3575346663 179))/_=_
  rw [sc_b2_9_qL,sc_b2_9_slope,sc_b2_9_cof.1,sc_b2_9_src.2,sc_b2_9_cof.2]; decide +kernel
private theorem sc_b2_9_val : target sc_b2_9.plan sc_b2_9.d 5=sc_b2_9r := by
  unfold target; dsimp only
  rw [sc_b2_9T,sc_b2_9bound,sc_b2_9_slope,sc_b2_9c0,sc_b2_9c1,sc_b2_9c2,sc_b2_9c3]; decide +kernel
private theorem sc_b2_9_prf : certifies 23 (slab2 (51/10) (409/80)) sc_b2_9w sc_b2_9r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_9 : Covers2 (51/10) (409/80) := leaf2 sc_b2_9 sc_b2_9_valid sc_b2_9w (BinaryRowFive.checked_as _ _ sc_b2_9_val sc_b2_9_prf)
private theorem sc_b2_10_src : varsKerDExact 1048575 1788951941 90=65534325260799 ∧ gMoment 1048575 1788951941 90=39166253080491492 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_cof : varsKerDExact 1048575 1783584547 89=64450171084831 ∧ gMoment 1048575 1783584547 89=38387539983452320 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_10_qL : B6402ProfileSecant.vquotLbQ 1788951941 1 600 90 (409/80) = (465426766014944678113/324258863933030400000) := by
  change ((varsKerDExact 1048575 1788951941 90:ℚ)-varsKerDUpperQ 1048575 ((1788951941:ℚ)-(409/80)*1048575) 89) / _ = _
  rw [sc_b2_10_src.1, show ((1788951941:ℚ)-(409/80)*1048575)=(((28537457621:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28537457621 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28537457621 16=138406623835906330407835 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_10_qR : B6402ProfileSecant.vquotLbQ 1788951941 1 600 90 (819/160) = (1862542033998979228153/1297035455732121600000) := by
  change ((varsKerDExact 1048575 1788951941 90:ℚ)-varsKerDUpperQ 1048575 ((1788951941:ℚ)-(819/160)*1048575) 89) / _ = _
  rw [sc_b2_10_src.1, show ((1788951941:ℚ)-(819/160)*1048575)=(((57074705527:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 57074705527 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 57074705527 32=553622320493929319052835 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_10 : Ticket := ⟨⟨1788951941,5367394,600,90,0,0,1,52262919,(409/80),(819/160)⟩,66,2177645741,2076,577437480,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_10_valid : soundScalarTicket 27000 sc_b2_10=true := by decide +kernel
private theorem sc_b2_10_slope : B6402EndpointBudget.slope sc_b2_10.plan=(2211917070523/21474836480000) := by
  change (B6402ProfileSecant.vquotLbQ 1788951941 1 600 90 (819/160)-B6402ProfileSecant.vquotLbQ 1788951941 1 600 90 (409/80))/(_-_)=_
  rw [sc_b2_10_qR,sc_b2_10_qL]; decide +kernel
private def sc_b2_10w : Weights := [(0,(3983379441677/1000000)),(1,(1991689720839/1000000)),(2,(1/1000000)),(4,(1493767290629/500000)),(5,(995844860419/1000000)),(6,(337885774518967/4500000)),(8,(52453728484837158929/10737418240000))]
private def sc_b2_10r : Row := ⟨[(0,(6201991473749/90000)),(1,(1754256910801/24000)),(2,(27030861961517/360000)),(3,(269589871939/3600)),(22,(-11560024954069617181/2147483648000))],(3080053781246731707627520211/64851772786606080000)⟩
private theorem sc_b2_10c0 : weightedCost sc_b2_10.plan sc_b2_10.d 0 52262469 5=24807965894996 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52262469+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_10_l0.1,sc_b2_10_l1.1,sc_b2_10_l0.2,sc_b2_10_l1.2]; decide +kernel
private theorem sc_b2_10c1 : weightedCost sc_b2_10.plan sc_b2_10.d 1 52262469 5=26313853662015 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52262469+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_10_l2.1,sc_b2_10_l3.1,sc_b2_10_l2.2,sc_b2_10_l3.2]; decide +kernel
private theorem sc_b2_10c2 : weightedCost sc_b2_10.plan sc_b2_10.d 2 52262469 5=27030861961517 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52262469+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_10_l4.1,sc_b2_10_l5.1,sc_b2_10_l4.2,sc_b2_10_l5.2]; decide +kernel
private theorem sc_b2_10c3 : weightedCost sc_b2_10.plan sc_b2_10.d 3 52262469 5=26958987193900 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52262469+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_10_l6.1,sc_b2_10_l7.1,sc_b2_10_l6.2,sc_b2_10_l7.2]; decide +kernel
private theorem sc_b2_10T : (sc_b2_10.plan.cap:ℚ)-sc_b2_10.plan.s*5=52262469 := by decide +kernel
private theorem sc_b2_10bound : B6402EndpointBudget.rhs sc_b2_10.plan 5=(3080053781246731707627520211/64851772786606080000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_10T]
  change (B6402ProfileSecant.vquotLbQ 1788951941 1 600 90 (409/80)-B6402EndpointBudget.slope sc_b2_10.plan*(409/80))*(52262469+1)+
    (5*(varsKerDExact 1048575 1783584547 89:ℚ)-1*((gMoment 1048575 1788951941 90:ℚ)-gMoment 1048575 1783584547 89))/_=_
  rw [sc_b2_10_qL,sc_b2_10_slope,sc_b2_10_cof.1,sc_b2_10_src.2,sc_b2_10_cof.2]; decide +kernel
private theorem sc_b2_10_val : target sc_b2_10.plan sc_b2_10.d 5=sc_b2_10r := by
  unfold target; dsimp only
  rw [sc_b2_10T,sc_b2_10bound,sc_b2_10_slope,sc_b2_10c0,sc_b2_10c1,sc_b2_10c2,sc_b2_10c3]; decide +kernel
private theorem sc_b2_10_prf : certifies 23 (slab2 (409/80) (819/160)) sc_b2_10w sc_b2_10r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_10 : Covers2 (409/80) (819/160) := leaf2 sc_b2_10 sc_b2_10_valid sc_b2_10w (BinaryRowFive.checked_as _ _ sc_b2_10_val sc_b2_10_prf)
private theorem sc_b2_11_src : varsKerDExact 1048575 1788519443 90=65501809959186 ∧ gMoment 1048575 1788519443 90=39137809859799702 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_cof : varsKerDExact 1048575 1783145496 89=64417620063642 ∧ gMoment 1048575 1783145496 89=38359158047803920 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_11_qL : B6402ProfileSecant.vquotLbQ 1788519443 1 600 90 (819/160) = (9308886432623088558173/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1788519443 90:ℚ)-varsKerDUpperQ 1048575 ((1788519443:ℚ)-(819/160)*1048575) 89) / _ = _
  rw [sc_b2_11_src.1, show ((1788519443:ℚ)-(819/160)*1048575)=(((57060865591:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 57060865591 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 57060865591 32=553346840183571655352227 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_11_qR : B6402ProfileSecant.vquotLbQ 1788519443 1 600 90 (41/8) = (582066264218738428013/405323579916288000000) := by
  change ((varsKerDExact 1048575 1788519443 90:ℚ)-varsKerDUpperQ 1048575 ((1788519443:ℚ)-(41/8)*1048575) 89) / _ = _
  rw [sc_b2_11_src.1, show ((1788519443:ℚ)-(41/8)*1048575)=(((14265163969:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14265163969 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14265163969 8=34583916649293433066387 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_11 : Ticket := ⟨⟨1788519443,5373947,600,90,0,0,1,52262919,(819/160),(41/8)⟩,66,2177803013,2076,578027250,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_11_valid : soundScalarTicket 27000 sc_b2_11=true := by decide +kernel
private theorem sc_b2_11_slope : B6402EndpointBudget.slope sc_b2_11.plan=(6634074619883/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1788519443 1 600 90 (41/8)-B6402ProfileSecant.vquotLbQ 1788519443 1 600 90 (819/160))/(_-_)=_
  rw [sc_b2_11_qR,sc_b2_11_qL]; decide +kernel
private def sc_b2_11w : Weights := [(0,(3983379441677/1000000)),(1,(1991689720839/1000000)),(2,(1/1000000)),(4,(1493767290629/500000)),(5,(995844860419/1000000)),(6,(337885774518967/4500000)),(8,(157317374043165564577/32212254720000))]
private def sc_b2_11r : Row := ⟨[(0,(6201991473749/90000)),(1,(1754256910801/24000)),(2,(27030861961517/360000)),(3,(269589871939/3600)),(22,(-34671312579939669101/6442450944000))],(7696267217093791344757889099/162129431966515200000)⟩
private theorem sc_b2_11c0 : weightedCost sc_b2_11.plan sc_b2_11.d 0 52262469 5=24807965894996 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52262469+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_11_l0.1,sc_b2_11_l1.1,sc_b2_11_l0.2,sc_b2_11_l1.2]; decide +kernel
private theorem sc_b2_11c1 : weightedCost sc_b2_11.plan sc_b2_11.d 1 52262469 5=26313853662015 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52262469+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_11_l2.1,sc_b2_11_l3.1,sc_b2_11_l2.2,sc_b2_11_l3.2]; decide +kernel
private theorem sc_b2_11c2 : weightedCost sc_b2_11.plan sc_b2_11.d 2 52262469 5=27030861961517 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52262469+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_11_l4.1,sc_b2_11_l5.1,sc_b2_11_l4.2,sc_b2_11_l5.2]; decide +kernel
private theorem sc_b2_11c3 : weightedCost sc_b2_11.plan sc_b2_11.d 3 52262469 5=26958987193900 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52262469+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_11_l6.1,sc_b2_11_l7.1,sc_b2_11_l6.2,sc_b2_11_l7.2]; decide +kernel
private theorem sc_b2_11T : (sc_b2_11.plan.cap:ℚ)-sc_b2_11.plan.s*5=52262469 := by decide +kernel
private theorem sc_b2_11bound : B6402EndpointBudget.rhs sc_b2_11.plan 5=(7696267217093791344757889099/162129431966515200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_11T]
  change (B6402ProfileSecant.vquotLbQ 1788519443 1 600 90 (819/160)-B6402EndpointBudget.slope sc_b2_11.plan*(819/160))*(52262469+1)+
    (5*(varsKerDExact 1048575 1783145496 89:ℚ)-1*((gMoment 1048575 1788519443 90:ℚ)-gMoment 1048575 1783145496 89))/_=_
  rw [sc_b2_11_qL,sc_b2_11_slope,sc_b2_11_cof.1,sc_b2_11_src.2,sc_b2_11_cof.2]; decide +kernel
private theorem sc_b2_11_val : target sc_b2_11.plan sc_b2_11.d 5=sc_b2_11r := by
  unfold target; dsimp only
  rw [sc_b2_11T,sc_b2_11bound,sc_b2_11_slope,sc_b2_11c0,sc_b2_11c1,sc_b2_11c2,sc_b2_11c3]; decide +kernel
private theorem sc_b2_11_prf : certifies 23 (slab2 (819/160) (41/8)) sc_b2_11w sc_b2_11r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_11 : Covers2 (819/160) (41/8) := leaf2 sc_b2_11 sc_b2_11_valid sc_b2_11w (BinaryRowFive.checked_as _ _ sc_b2_11_val sc_b2_11_prf)
private theorem sc_b2_12_src : varsKerDExact 1048575 1788086879 90=65469293474460 ∧ gMoment 1048575 1788086879 90=39109368745222530 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_cof : varsKerDExact 1048575 1782706378 89=64385064074681 ∧ gMoment 1048575 1782706378 89=38330771780657570 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_12_qL : B6402ProfileSecant.vquotLbQ 1788086879 1 600 90 (41/8) = (581824921153869238829/405323579916288000000) := by
  change ((varsKerDExact 1048575 1788086879 90:ℚ)-varsKerDUpperQ 1048575 ((1788086879:ℚ)-(41/8)*1048575) 89) / _ = _
  rw [sc_b2_12_src.1, show ((1788086879:ℚ)-(41/8)*1048575)=(((14261703457:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14261703457 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14261703457 8=34566700854196860745171 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_12_qR : B6402ProfileSecant.vquotLbQ 1788086879 1 600 90 (821/160) = (9313371478360793150189/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1788086879 90:ℚ)-varsKerDUpperQ 1048575 ((1788086879:ℚ)-(821/160)*1048575) 89) / _ = _
  rw [sc_b2_12_src.1, show ((1788086879:ℚ)-(821/160)*1048575)=(((57046604113:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 57046604113 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 57046604113 32=553063040927250886593811 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_12 : Ticket := ⟨⟨1788086879,5380501,600,90,0,0,1,52237750,(41/8),(821/160)⟩,66,2177960309,2077,578617110,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_12_valid : soundScalarTicket 27000 sc_b2_12=true := by decide +kernel
private theorem sc_b2_12_slope : B6402EndpointBudget.slope sc_b2_12.plan=(1326479555233/12884901888000) := by
  change (B6402ProfileSecant.vquotLbQ 1788086879 1 600 90 (821/160)-B6402ProfileSecant.vquotLbQ 1788086879 1 600 90 (41/8))/(_-_)=_
  rw [sc_b2_12_qR,sc_b2_12_qL]; decide +kernel
private def sc_b2_12w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(314395630553659370857/64424509440000))]
private def sc_b2_12r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-69291711797052346133/12884901888000))],(76886476079490185096625111991/1621294319665152000000)⟩
private theorem sc_b2_12c0 : weightedCost sc_b2_12.plan sc_b2_12.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_12_l0.1,sc_b2_12_l1.1,sc_b2_12_l0.2,sc_b2_12_l1.2]; decide +kernel
private theorem sc_b2_12c1 : weightedCost sc_b2_12.plan sc_b2_12.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_12_l2.1,sc_b2_12_l3.1,sc_b2_12_l2.2,sc_b2_12_l3.2]; decide +kernel
private theorem sc_b2_12c2 : weightedCost sc_b2_12.plan sc_b2_12.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_12_l4.1,sc_b2_12_l5.1,sc_b2_12_l4.2,sc_b2_12_l5.2]; decide +kernel
private theorem sc_b2_12c3 : weightedCost sc_b2_12.plan sc_b2_12.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_12_l6.1,sc_b2_12_l7.1,sc_b2_12_l6.2,sc_b2_12_l7.2]; decide +kernel
private theorem sc_b2_12T : (sc_b2_12.plan.cap:ℚ)-sc_b2_12.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_12bound : B6402EndpointBudget.rhs sc_b2_12.plan 5=(76886476079490185096625111991/1621294319665152000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_12T]
  change (B6402ProfileSecant.vquotLbQ 1788086879 1 600 90 (41/8)-B6402EndpointBudget.slope sc_b2_12.plan*(41/8))*(52237300+1)+
    (5*(varsKerDExact 1048575 1782706378 89:ℚ)-1*((gMoment 1048575 1788086879 90:ℚ)-gMoment 1048575 1782706378 89))/_=_
  rw [sc_b2_12_qL,sc_b2_12_slope,sc_b2_12_cof.1,sc_b2_12_src.2,sc_b2_12_cof.2]; decide +kernel
private theorem sc_b2_12_val : target sc_b2_12.plan sc_b2_12.d 5=sc_b2_12r := by
  unfold target; dsimp only
  rw [sc_b2_12T,sc_b2_12bound,sc_b2_12_slope,sc_b2_12c0,sc_b2_12c1,sc_b2_12c2,sc_b2_12c3]; decide +kernel
private theorem sc_b2_12_prf : certifies 23 (slab2 (41/8) (821/160)) sc_b2_12w sc_b2_12r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_12 : Covers2 (41/8) (821/160) := leaf2 sc_b2_12 sc_b2_12_valid sc_b2_12w (BinaryRowFive.checked_as _ _ sc_b2_12_val sc_b2_12_prf)
private theorem sc_b2_13_src : varsKerDExact 1048575 1787654315 90=65436784460364 ∧ gMoment 1048575 1787654315 90=39080940368069508 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_cof : varsKerDExact 1048575 1782267260 89=64352521889375 ∧ gMoment 1048575 1782267260 89=38302408979724720 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_13_qL : B6402ProfileSecant.vquotLbQ 1787654315 1 600 90 (821/160) = (9309504528631048591853/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1787654315 90:ℚ)-varsKerDUpperQ 1048575 ((1787654315:ℚ)-(821/160)*1048575) 89) / _ = _
  rw [sc_b2_13_src.1, show ((1787654315:ℚ)-(821/160)*1048575)=(((57032762065:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 57032762065 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 57032762065 32=552787657838559428617747 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_13_qR : B6402ProfileSecant.vquotLbQ 1787654315 1 600 90 (411/80) = (2328419053388023239917/1621294319665152000000) := by
  change ((varsKerDExact 1048575 1787654315 90:ℚ)-varsKerDUpperQ 1048575 ((1787654315:ℚ)-(411/80)*1048575) 89) / _ = _
  rw [sc_b2_13_src.1, show ((1787654315:ℚ)-(411/80)*1048575)=(((28516276175:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28516276175 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28516276175 16=138195871538409596062483 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_13 : Ticket := ⟨⟨1787654315,5387055,600,90,0,0,1,52237750,(821/160),(411/80)⟩,66,2178117605,2077,579206970,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_13_valid : soundScalarTicket 27000 sc_b2_13=true := by decide +kernel
private theorem sc_b2_13_slope : B6402EndpointBudget.slope sc_b2_13.plan=(6630720932447/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1787654315 1 600 90 (411/80)-B6402ProfileSecant.vquotLbQ 1787654315 1 600 90 (821/160))/(_-_)=_
  rw [sc_b2_13_qR,sc_b2_13_qL]; decide +kernel
private def sc_b2_13w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(314308036763632245739/64424509440000))]
private def sc_b2_13r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-346370965195234605547/64424509440000))],(153694574557856539086464819969/3242588639330304000000)⟩
private theorem sc_b2_13c0 : weightedCost sc_b2_13.plan sc_b2_13.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_13_l0.1,sc_b2_13_l1.1,sc_b2_13_l0.2,sc_b2_13_l1.2]; decide +kernel
private theorem sc_b2_13c1 : weightedCost sc_b2_13.plan sc_b2_13.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_13_l2.1,sc_b2_13_l3.1,sc_b2_13_l2.2,sc_b2_13_l3.2]; decide +kernel
private theorem sc_b2_13c2 : weightedCost sc_b2_13.plan sc_b2_13.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_13_l4.1,sc_b2_13_l5.1,sc_b2_13_l4.2,sc_b2_13_l5.2]; decide +kernel
private theorem sc_b2_13c3 : weightedCost sc_b2_13.plan sc_b2_13.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_13_l6.1,sc_b2_13_l7.1,sc_b2_13_l6.2,sc_b2_13_l7.2]; decide +kernel
private theorem sc_b2_13T : (sc_b2_13.plan.cap:ℚ)-sc_b2_13.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_13bound : B6402EndpointBudget.rhs sc_b2_13.plan 5=(153694574557856539086464819969/3242588639330304000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_13T]
  change (B6402ProfileSecant.vquotLbQ 1787654315 1 600 90 (821/160)-B6402EndpointBudget.slope sc_b2_13.plan*(821/160))*(52237300+1)+
    (5*(varsKerDExact 1048575 1782267260 89:ℚ)-1*((gMoment 1048575 1787654315 90:ℚ)-gMoment 1048575 1782267260 89))/_=_
  rw [sc_b2_13_qL,sc_b2_13_slope,sc_b2_13_cof.1,sc_b2_13_src.2,sc_b2_13_cof.2]; decide +kernel
private theorem sc_b2_13_val : target sc_b2_13.plan sc_b2_13.d 5=sc_b2_13r := by
  unfold target; dsimp only
  rw [sc_b2_13T,sc_b2_13bound,sc_b2_13_slope,sc_b2_13c0,sc_b2_13c1,sc_b2_13c2,sc_b2_13c3]; decide +kernel
private theorem sc_b2_13_prf : certifies 23 (slab2 (821/160) (411/80)) sc_b2_13w sc_b2_13r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_13 : Covers2 (821/160) (411/80) := leaf2 sc_b2_13 sc_b2_13_valid sc_b2_13w (BinaryRowFive.checked_as _ _ sc_b2_13_val sc_b2_13_prf)
private theorem sc_b2_14_src : varsKerDExact 1048575 1787221817 90=65404292399367 ∧ gMoment 1048575 1787221817 90=39052536776406204 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_cof : varsKerDExact 1048575 1781828209 89=64319990405105 ∧ gMoment 1048575 1781828209 89=38274060257561970 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_14_qL : B6402ProfileSecant.vquotLbQ 1787221817 1 600 90 (411/80) = (93098432551378841909/64851772786606080000) := by
  change ((varsKerDExact 1048575 1787221817 90:ℚ)-varsKerDUpperQ 1048575 ((1787221817:ℚ)-(411/80)*1048575) 89) / _ = _
  rw [sc_b2_14_src.1, show ((1787221817:ℚ)-(411/80)*1048575)=(((28509356207:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28509356207 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28509356207 16=138127053674876013099475 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_14_qR : B6402ProfileSecant.vquotLbQ 1787221817 1 600 90 (823/160) = (1862802777047930454049/1297035455732121600000) := by
  change ((varsKerDExact 1048575 1787221817 90:ℚ)-varsKerDUpperQ 1048575 ((1787221817:ℚ)-(823/160)*1048575) 89) / _ = _
  rw [sc_b2_14_src.1, show ((1787221817:ℚ)-(823/160)*1048575)=(((57018502699:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 57018502699 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 57018502699 32=552504044069402284318555 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_14 : Ticket := ⟨⟨1787221817,5393608,600,90,0,0,1,52237750,(411/80),(823/160)⟩,66,2178274877,2077,579796740,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_14_valid : soundScalarTicket 27000 sc_b2_14=true := by decide +kernel
private theorem sc_b2_14_slope : B6402EndpointBudget.slope sc_b2_14.plan=(6629044340761/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1787221817 1 600 90 (823/160)-B6402ProfileSecant.vquotLbQ 1787221817 1 600 90 (411/80))/(_-_)=_
  rw [sc_b2_14_qR,sc_b2_14_qL]; decide +kernel
private def sc_b2_14w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(314220456139076566253/64424509440000))]
private def sc_b2_14r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-346283384570678926061/64424509440000))],(30723421773711292579680721471/648517727866060800000)⟩
private theorem sc_b2_14c0 : weightedCost sc_b2_14.plan sc_b2_14.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_14_l0.1,sc_b2_14_l1.1,sc_b2_14_l0.2,sc_b2_14_l1.2]; decide +kernel
private theorem sc_b2_14c1 : weightedCost sc_b2_14.plan sc_b2_14.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_14_l2.1,sc_b2_14_l3.1,sc_b2_14_l2.2,sc_b2_14_l3.2]; decide +kernel
private theorem sc_b2_14c2 : weightedCost sc_b2_14.plan sc_b2_14.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_14_l4.1,sc_b2_14_l5.1,sc_b2_14_l4.2,sc_b2_14_l5.2]; decide +kernel
private theorem sc_b2_14c3 : weightedCost sc_b2_14.plan sc_b2_14.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_14_l6.1,sc_b2_14_l7.1,sc_b2_14_l6.2,sc_b2_14_l7.2]; decide +kernel
private theorem sc_b2_14T : (sc_b2_14.plan.cap:ℚ)-sc_b2_14.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_14bound : B6402EndpointBudget.rhs sc_b2_14.plan 5=(30723421773711292579680721471/648517727866060800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_14T]
  change (B6402ProfileSecant.vquotLbQ 1787221817 1 600 90 (411/80)-B6402EndpointBudget.slope sc_b2_14.plan*(411/80))*(52237300+1)+
    (5*(varsKerDExact 1048575 1781828209 89:ℚ)-1*((gMoment 1048575 1787221817 90:ℚ)-gMoment 1048575 1781828209 89))/_=_
  rw [sc_b2_14_qL,sc_b2_14_slope,sc_b2_14_cof.1,sc_b2_14_src.2,sc_b2_14_cof.2]; decide +kernel
private theorem sc_b2_14_val : target sc_b2_14.plan sc_b2_14.d 5=sc_b2_14r := by
  unfold target; dsimp only
  rw [sc_b2_14T,sc_b2_14bound,sc_b2_14_slope,sc_b2_14c0,sc_b2_14c1,sc_b2_14c2,sc_b2_14c3]; decide +kernel
private theorem sc_b2_14_prf : certifies 23 (slab2 (411/80) (823/160)) sc_b2_14w sc_b2_14r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_14 : Covers2 (411/80) (823/160) := leaf2 sc_b2_14 sc_b2_14_valid sc_b2_14w (BinaryRowFive.checked_as _ _ sc_b2_14_val sc_b2_14_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b2_0

section Sec_sc_b2_15
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers2 slab2 target
private theorem sc_b2_15_src : varsKerDExact 1048575 1786789253 90=65371795380021 ∧ gMoment 1048575 1786789253 90=39024128850301932 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_cof : varsKerDExact 1048575 1781389091 89=64287460247355 ∧ gMoment 1048575 1781389091 89=38245717897183860 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_15_qL : B6402ProfileSecant.vquotLbQ 1786789253 1 600 90 (823/160) = (9310110714288112909733/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1786789253 90:ℚ)-varsKerDUpperQ 1048575 ((1786789253:ℚ)-(823/160)*1048575) 89) / _ = _
  rw [sc_b2_15_src.1, show ((1786789253:ℚ)-(823/160)*1048575)=(((57004660651:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 57004660651 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 57004660651 32=552228800235952307544667 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_15_qR : B6402ProfileSecant.vquotLbQ 1786789253 1 600 90 (103/20) = (145535629522063125437/101330894979072000000) := by
  change ((varsKerDExact 1048575 1786789253 90:ℚ)-varsKerDUpperQ 1048575 ((1786789253:ℚ)-(103/20)*1048575) 89) / _ = _
  rw [sc_b2_15_src.1, show ((1786789253:ℚ)-(103/20)*1048575)=(((7125556367:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 7125556367 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 7125556367 4=8628509854075443444163 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_15 : Ticket := ⟨⟨1786789253,5400162,600,90,0,0,1,52237750,(823/160),(103/20)⟩,66,2178432173,2077,580386600,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_15_valid : soundScalarTicket 27000 sc_b2_15=true := by decide +kernel
private theorem sc_b2_15_slope : B6402EndpointBudget.slope sc_b2_15.plan=(6627367497043/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1786789253 1 600 90 (103/20)-B6402ProfileSecant.vquotLbQ 1786789253 1 600 90 (823/160))/(_-_)=_
  rw [sc_b2_15_qR,sc_b2_15_qL]; decide +kernel
private def sc_b2_15w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(62826572469809888227/12884901888000))]
private def sc_b2_15r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-346195790780651800943/64424509440000))],(38384460081852033787939561991/810647159832576000000)⟩
private theorem sc_b2_15c0 : weightedCost sc_b2_15.plan sc_b2_15.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_15_l0.1,sc_b2_15_l1.1,sc_b2_15_l0.2,sc_b2_15_l1.2]; decide +kernel
private theorem sc_b2_15c1 : weightedCost sc_b2_15.plan sc_b2_15.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_15_l2.1,sc_b2_15_l3.1,sc_b2_15_l2.2,sc_b2_15_l3.2]; decide +kernel
private theorem sc_b2_15c2 : weightedCost sc_b2_15.plan sc_b2_15.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_15_l4.1,sc_b2_15_l5.1,sc_b2_15_l4.2,sc_b2_15_l5.2]; decide +kernel
private theorem sc_b2_15c3 : weightedCost sc_b2_15.plan sc_b2_15.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_15_l6.1,sc_b2_15_l7.1,sc_b2_15_l6.2,sc_b2_15_l7.2]; decide +kernel
private theorem sc_b2_15T : (sc_b2_15.plan.cap:ℚ)-sc_b2_15.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_15bound : B6402EndpointBudget.rhs sc_b2_15.plan 5=(38384460081852033787939561991/810647159832576000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_15T]
  change (B6402ProfileSecant.vquotLbQ 1786789253 1 600 90 (823/160)-B6402EndpointBudget.slope sc_b2_15.plan*(823/160))*(52237300+1)+
    (5*(varsKerDExact 1048575 1781389091 89:ℚ)-1*((gMoment 1048575 1786789253 90:ℚ)-gMoment 1048575 1781389091 89))/_=_
  rw [sc_b2_15_qL,sc_b2_15_slope,sc_b2_15_cof.1,sc_b2_15_src.2,sc_b2_15_cof.2]; decide +kernel
private theorem sc_b2_15_val : target sc_b2_15.plan sc_b2_15.d 5=sc_b2_15r := by
  unfold target; dsimp only
  rw [sc_b2_15T,sc_b2_15bound,sc_b2_15_slope,sc_b2_15c0,sc_b2_15c1,sc_b2_15c2,sc_b2_15c3]; decide +kernel
private theorem sc_b2_15_prf : certifies 23 (slab2 (823/160) (103/20)) sc_b2_15w sc_b2_15r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_15 : Covers2 (823/160) (103/20) := leaf2 sc_b2_15 sc_b2_15_valid sc_b2_15w (BinaryRowFive.checked_as _ _ sc_b2_15_val sc_b2_15_prf)
private theorem sc_b2_16_src : varsKerDExact 1048575 1786356755 90=65339322201456 ∧ gMoment 1048575 1786356755 90=38995757434302756 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_cof : varsKerDExact 1048575 1780950040 89=64254948521230 ∧ gMoment 1048575 1780950040 89=38217402743386965 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_16_qL : B6402ProfileSecant.vquotLbQ 1786356755 1 600 90 (103/20) = (145476098370388277837/101330894979072000000) := by
  change ((varsKerDExact 1048575 1786356755 90:ℚ)-varsKerDUpperQ 1048575 ((1786356755:ℚ)-(103/20)*1048575) 89) / _ = _
  rw [sc_b2_16_src.1, show ((1786356755:ℚ)-(103/20)*1048575)=(((7123826375:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 7123826375 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 7123826375 4=8624210913135752547763 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_16_qR : B6402ProfileSecant.vquotLbQ 1786356755 1 600 90 (165/32) = (9314638816009500611333/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1786356755 90:ℚ)-varsKerDUpperQ 1048575 ((1786356755:ℚ)-(165/32)*1048575) 89) / _ = _
  rw [sc_b2_16_src.1, show ((1786356755:ℚ)-(165/32)*1048575)=(((56990401285:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56990401285 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56990401285 32=551945329920383512227067 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_16 : Ticket := ⟨⟨1786356755,5406715,600,90,0,0,1,52237750,(103/20),(165/32)⟩,66,2178589445,2077,580976370,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_16_valid : soundScalarTicket 27000 sc_b2_16=true := by decide +kernel
private theorem sc_b2_16_slope : B6402EndpointBudget.slope sc_b2_16.plan=(2208563635119/21474836480000) := by
  change (B6402ProfileSecant.vquotLbQ 1786356755 1 600 90 (165/32)-B6402ProfileSecant.vquotLbQ 1786356755 1 600 90 (103/20))/(_-_)=_
  rw [sc_b2_16_qR,sc_b2_16_qL]; decide +kernel
private def sc_b2_16w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(104681760574831253883/21474836480000))]
private def sc_b2_16r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-115369403385365373819/21474836480000))],(38365257388145612980960311401/810647159832576000000)⟩
private theorem sc_b2_16c0 : weightedCost sc_b2_16.plan sc_b2_16.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_16_l0.1,sc_b2_16_l1.1,sc_b2_16_l0.2,sc_b2_16_l1.2]; decide +kernel
private theorem sc_b2_16c1 : weightedCost sc_b2_16.plan sc_b2_16.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_16_l2.1,sc_b2_16_l3.1,sc_b2_16_l2.2,sc_b2_16_l3.2]; decide +kernel
private theorem sc_b2_16c2 : weightedCost sc_b2_16.plan sc_b2_16.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_16_l4.1,sc_b2_16_l5.1,sc_b2_16_l4.2,sc_b2_16_l5.2]; decide +kernel
private theorem sc_b2_16c3 : weightedCost sc_b2_16.plan sc_b2_16.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_16_l6.1,sc_b2_16_l7.1,sc_b2_16_l6.2,sc_b2_16_l7.2]; decide +kernel
private theorem sc_b2_16T : (sc_b2_16.plan.cap:ℚ)-sc_b2_16.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_16bound : B6402EndpointBudget.rhs sc_b2_16.plan 5=(38365257388145612980960311401/810647159832576000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_16T]
  change (B6402ProfileSecant.vquotLbQ 1786356755 1 600 90 (103/20)-B6402EndpointBudget.slope sc_b2_16.plan*(103/20))*(52237300+1)+
    (5*(varsKerDExact 1048575 1780950040 89:ℚ)-1*((gMoment 1048575 1786356755 90:ℚ)-gMoment 1048575 1780950040 89))/_=_
  rw [sc_b2_16_qL,sc_b2_16_slope,sc_b2_16_cof.1,sc_b2_16_src.2,sc_b2_16_cof.2]; decide +kernel
private theorem sc_b2_16_val : target sc_b2_16.plan sc_b2_16.d 5=sc_b2_16r := by
  unfold target; dsimp only
  rw [sc_b2_16T,sc_b2_16bound,sc_b2_16_slope,sc_b2_16c0,sc_b2_16c1,sc_b2_16c2,sc_b2_16c3]; decide +kernel
private theorem sc_b2_16_prf : certifies 23 (slab2 (103/20) (165/32)) sc_b2_16w sc_b2_16r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_16 : Covers2 (103/20) (165/32) := leaf2 sc_b2_16 sc_b2_16_valid sc_b2_16w (BinaryRowFive.checked_as _ _ sc_b2_16_val sc_b2_16_prf)
private theorem sc_b2_17_src : varsKerDExact 1048575 1785924191 90=65306844863772 ∧ gMoment 1048575 1785924191 90=38967383045750532 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_cof : varsKerDExact 1048575 1780510922 89=64222431833330 ∧ gMoment 1048575 1780510922 89=38189083268284005 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_17_qL : B6402ProfileSecant.vquotLbQ 1785924191 1 600 90 (165/32) = (1862153090768897945089/1297035455732121600000) := by
  change ((varsKerDExact 1048575 1785924191 90:ℚ)-varsKerDUpperQ 1048575 ((1785924191:ℚ)-(165/32)*1048575) 89) / _ = _
  rw [sc_b2_17_src.1, show ((1785924191:ℚ)-(165/32)*1048575)=(((56976559237:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56976559237 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56976559237 32=551670225342175016655355 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_17_qR : B6402ProfileSecant.vquotLbQ 1785924191 1 600 90 (413/80) = (93149329191712995941/64851772786606080000) := by
  change ((varsKerDExact 1048575 1785924191 90:ℚ)-varsKerDUpperQ 1048575 ((1785924191:ℚ)-(413/80)*1048575) 89) / _ = _
  rw [sc_b2_17_src.1, show ((1785924191:ℚ)-(413/80)*1048575)=(((28488174761:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28488174761 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28488174761 16=137916514469212051696675 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_17 : Ticket := ⟨⟨1785924191,5413269,600,90,0,0,1,52237750,(165/32),(413/80)⟩,66,2178746741,2077,581566230,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_17_valid : soundScalarTicket 27000 sc_b2_17=true := by decide +kernel
private theorem sc_b2_17_slope : B6402EndpointBudget.slope sc_b2_17.plan=(2208004687213/21474836480000) := by
  change (B6402ProfileSecant.vquotLbQ 1785924191 1 600 90 (413/80)-B6402ProfileSecant.vquotLbQ 1785924191 1 600 90 (165/32))/(_-_)=_
  rw [sc_b2_17_qR,sc_b2_17_qL]; decide +kernel
private def sc_b2_17w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(104652562644822212177/21474836480000))]
private def sc_b2_17r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-115340205455356332113/21474836480000))],(30676518928088888481401614327/648517727866060800000)⟩
private theorem sc_b2_17c0 : weightedCost sc_b2_17.plan sc_b2_17.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_17_l0.1,sc_b2_17_l1.1,sc_b2_17_l0.2,sc_b2_17_l1.2]; decide +kernel
private theorem sc_b2_17c1 : weightedCost sc_b2_17.plan sc_b2_17.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_17_l2.1,sc_b2_17_l3.1,sc_b2_17_l2.2,sc_b2_17_l3.2]; decide +kernel
private theorem sc_b2_17c2 : weightedCost sc_b2_17.plan sc_b2_17.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_17_l4.1,sc_b2_17_l5.1,sc_b2_17_l4.2,sc_b2_17_l5.2]; decide +kernel
private theorem sc_b2_17c3 : weightedCost sc_b2_17.plan sc_b2_17.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_17_l6.1,sc_b2_17_l7.1,sc_b2_17_l6.2,sc_b2_17_l7.2]; decide +kernel
private theorem sc_b2_17T : (sc_b2_17.plan.cap:ℚ)-sc_b2_17.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_17bound : B6402EndpointBudget.rhs sc_b2_17.plan 5=(30676518928088888481401614327/648517727866060800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_17T]
  change (B6402ProfileSecant.vquotLbQ 1785924191 1 600 90 (165/32)-B6402EndpointBudget.slope sc_b2_17.plan*(165/32))*(52237300+1)+
    (5*(varsKerDExact 1048575 1780510922 89:ℚ)-1*((gMoment 1048575 1785924191 90:ℚ)-gMoment 1048575 1780510922 89))/_=_
  rw [sc_b2_17_qL,sc_b2_17_slope,sc_b2_17_cof.1,sc_b2_17_src.2,sc_b2_17_cof.2]; decide +kernel
private theorem sc_b2_17_val : target sc_b2_17.plan sc_b2_17.d 5=sc_b2_17r := by
  unfold target; dsimp only
  rw [sc_b2_17T,sc_b2_17bound,sc_b2_17_slope,sc_b2_17c0,sc_b2_17c1,sc_b2_17c2,sc_b2_17c3]; decide +kernel
private theorem sc_b2_17_prf : certifies 23 (slab2 (165/32) (413/80)) sc_b2_17w sc_b2_17r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_17 : Covers2 (165/32) (413/80) := leaf2 sc_b2_17 sc_b2_17_valid sc_b2_17w (BinaryRowFive.checked_as _ _ sc_b2_17_val sc_b2_17_prf)
private theorem sc_b2_18_src : varsKerDExact 1048575 1785491627 90=65274377945928 ∧ gMoment 1048575 1785491627 90=38939026402185828 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_cof : varsKerDExact 1048575 1780071804 89=64189933323702 ∧ gMoment 1048575 1780071804 89=38160794659886901 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_18_qL : B6402ProfileSecant.vquotLbQ 1785491627 1 600 90 (413/80) = (15017870048082724711/10459963352678400000) := by
  change ((varsKerDExact 1048575 1785491627 90:ℚ)-varsKerDUpperQ 1048575 ((1785491627:ℚ)-(413/80)*1048575) 89) / _ = _
  rw [sc_b2_18_src.1, show ((1785491627:ℚ)-(413/80)*1048575)=(((28481253737:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28481253737 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28481253737 16=137847755732873352594595 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_18_qR : B6402ProfileSecant.vquotLbQ 1785491627 1 600 90 (827/160) = (60098360259098440183/41839853410713600000) := by
  change ((varsKerDExact 1048575 1785491627 90:ℚ)-varsKerDUpperQ 1048575 ((1785491627:ℚ)-(827/160)*1048575) 89) / _ = _
  rw [sc_b2_18_src.1, show ((1785491627:ℚ)-(827/160)*1048575)=(((56962297759:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56962297759 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56962297759 32=551386856521144441470835 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_18 : Ticket := ⟨⟨1785491627,5419823,600,90,0,0,1,52237750,(413/80),(827/160)⟩,66,2178904037,2077,582156090,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_18_valid : soundScalarTicket 27000 sc_b2_18=true := by decide +kernel
private theorem sc_b2_18_slope : B6402EndpointBudget.slope sc_b2_18.plan=(2207445739307/21474836480000) := by
  change (B6402ProfileSecant.vquotLbQ 1785491627 1 600 90 (827/160)-B6402ProfileSecant.vquotLbQ 1785491627 1 600 90 (413/80))/(_-_)=_
  rw [sc_b2_18_qR,sc_b2_18_qL]; decide +kernel
private def sc_b2_18w : Weights := [(0,(3981461004567/1000000)),(1,(1990730502283/1000000)),(4,(119443830137/40000)),(5,(497682625571/500000)),(6,(3001982683557/40000)),(8,(104623364714813170471/21474836480000))]
private def sc_b2_18r : Row := ⟨[(0,(24796018648907/360000)),(1,(8767060390397/120000)),(2,(3001982683557/40000)),(3,(26946003991771/360000)),(22,(-115311007525347290407/21474836480000))],(197812524374838560350023887/4183985341071360000)⟩
private theorem sc_b2_18c0 : weightedCost sc_b2_18.plan sc_b2_18.d 0 52237300 5=24796018648907 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52237300+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_18_l0.1,sc_b2_18_l1.1,sc_b2_18_l0.2,sc_b2_18_l1.2]; decide +kernel
private theorem sc_b2_18c1 : weightedCost sc_b2_18.plan sc_b2_18.d 1 52237300 5=26301181171191 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52237300+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_18_l2.1,sc_b2_18_l3.1,sc_b2_18_l2.2,sc_b2_18_l3.2]; decide +kernel
private theorem sc_b2_18c2 : weightedCost sc_b2_18.plan sc_b2_18.d 2 52237300 5=27017844152013 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52237300+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_18_l4.1,sc_b2_18_l5.1,sc_b2_18_l4.2,sc_b2_18_l5.2]; decide +kernel
private theorem sc_b2_18c3 : weightedCost sc_b2_18.plan sc_b2_18.d 3 52237300 5=26946003991771 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52237300+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_18_l6.1,sc_b2_18_l7.1,sc_b2_18_l6.2,sc_b2_18_l7.2]; decide +kernel
private theorem sc_b2_18T : (sc_b2_18.plan.cap:ℚ)-sc_b2_18.plan.s*5=52237300 := by decide +kernel
private theorem sc_b2_18bound : B6402EndpointBudget.rhs sc_b2_18.plan 5=(197812524374838560350023887/4183985341071360000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_18T]
  change (B6402ProfileSecant.vquotLbQ 1785491627 1 600 90 (413/80)-B6402EndpointBudget.slope sc_b2_18.plan*(413/80))*(52237300+1)+
    (5*(varsKerDExact 1048575 1780071804 89:ℚ)-1*((gMoment 1048575 1785491627 90:ℚ)-gMoment 1048575 1780071804 89))/_=_
  rw [sc_b2_18_qL,sc_b2_18_slope,sc_b2_18_cof.1,sc_b2_18_src.2,sc_b2_18_cof.2]; decide +kernel
private theorem sc_b2_18_val : target sc_b2_18.plan sc_b2_18.d 5=sc_b2_18r := by
  unfold target; dsimp only
  rw [sc_b2_18T,sc_b2_18bound,sc_b2_18_slope,sc_b2_18c0,sc_b2_18c1,sc_b2_18c2,sc_b2_18c3]; decide +kernel
private theorem sc_b2_18_prf : certifies 23 (slab2 (413/80) (827/160)) sc_b2_18w sc_b2_18r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_18 : Covers2 (413/80) (827/160) := leaf2 sc_b2_18 sc_b2_18_valid sc_b2_18w (BinaryRowFive.checked_as _ _ sc_b2_18_val sc_b2_18_prf)
private theorem sc_b2_19_src : varsKerDExact 1048575 1785059129 90=65241925026000 ∧ gMoment 1048575 1785059129 90=38910689487441690 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_cof : varsKerDExact 1048575 1779632753 89=64157441134497 ∧ gMoment 1048575 1779632753 89=38132512680501816 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_19_qL : B6402ProfileSecant.vquotLbQ 1785059129 1 600 90 (827/160) = (9311401010430530450189/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1785059129 90:ℚ)-varsKerDUpperQ 1048575 ((1785059129:ℚ)-(827/160)*1048575) 89) / _ = _
  rw [sc_b2_19_src.1, show ((1785059129:ℚ)-(827/160)*1048575)=(((56948457823:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56948457823 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56948457823 32=551111933157227555949811 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_19_qR : B6402ProfileSecant.vquotLbQ 1785059129 1 600 90 (207/40) = (582222897872513941829/405323579916288000000) := by
  change ((varsKerDExact 1048575 1785059129 90:ℚ)-varsKerDUpperQ 1048575 ((1785059129:ℚ)-(207/40)*1048575) 89) / _ = _
  rw [sc_b2_19_src.1, show ((1785059129:ℚ)-(207/40)*1048575)=(((14237062027:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14237062027 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14237062027 8=34444235487606116458171 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_19 : Ticket := ⟨⟨1785059129,5426376,600,90,0,0,1,52212605,(827/160),(207/40)⟩,66,2179061309,2078,582745860,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_19_valid : soundScalarTicket 27000 sc_b2_19=true := by decide +kernel
private theorem sc_b2_19_slope : B6402EndpointBudget.slope sc_b2_19.plan=(1324132125247/12884901888000) := by
  change (B6402ProfileSecant.vquotLbQ 1785059129 1 600 90 (207/40)-B6402ProfileSecant.vquotLbQ 1785059129 1 600 90 (827/160))/(_-_)=_
  rw [sc_b2_19_qR,sc_b2_19_qL]; decide +kernel
private def sc_b2_19w : Weights := [(0,(3979544396789/1000000)),(1,(397954439679/200000)),(2,(1/1000000)),(4,(373082287199/125000)),(5,(994886099197/1000000)),(6,(337560484446167/4500000)),(8,(26135955963184960711/5368709120000))]
private def sc_b2_19r : Row := ⟨[(0,(12392041397581/180000)),(1,(8762840254757/120000)),(2,(27004838755693/360000)),(3,(13466516584913/180000)),(22,(-5761316090667325211/1073741824000))],(6381387912906430305366890083/135107859972096000000)⟩
private theorem sc_b2_19c0 : weightedCost sc_b2_19.plan sc_b2_19.d 0 52212155 5=24784082795162 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52212155+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_19_l0.1,sc_b2_19_l1.1,sc_b2_19_l0.2,sc_b2_19_l1.2]; decide +kernel
private theorem sc_b2_19c1 : weightedCost sc_b2_19.plan sc_b2_19.d 1 52212155 5=26288520764271 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52212155+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_19_l2.1,sc_b2_19_l3.1,sc_b2_19_l2.2,sc_b2_19_l3.2]; decide +kernel
private theorem sc_b2_19c2 : weightedCost sc_b2_19.plan sc_b2_19.d 2 52212155 5=27004838755693 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52212155+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_19_l4.1,sc_b2_19_l5.1,sc_b2_19_l4.2,sc_b2_19_l5.2]; decide +kernel
private theorem sc_b2_19c3 : weightedCost sc_b2_19.plan sc_b2_19.d 3 52212155 5=26933033169826 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52212155+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_19_l6.1,sc_b2_19_l7.1,sc_b2_19_l6.2,sc_b2_19_l7.2]; decide +kernel
private theorem sc_b2_19T : (sc_b2_19.plan.cap:ℚ)-sc_b2_19.plan.s*5=52212155 := by decide +kernel
private theorem sc_b2_19bound : B6402EndpointBudget.rhs sc_b2_19.plan 5=(6381387912906430305366890083/135107859972096000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_19T]
  change (B6402ProfileSecant.vquotLbQ 1785059129 1 600 90 (827/160)-B6402EndpointBudget.slope sc_b2_19.plan*(827/160))*(52212155+1)+
    (5*(varsKerDExact 1048575 1779632753 89:ℚ)-1*((gMoment 1048575 1785059129 90:ℚ)-gMoment 1048575 1779632753 89))/_=_
  rw [sc_b2_19_qL,sc_b2_19_slope,sc_b2_19_cof.1,sc_b2_19_src.2,sc_b2_19_cof.2]; decide +kernel
private theorem sc_b2_19_val : target sc_b2_19.plan sc_b2_19.d 5=sc_b2_19r := by
  unfold target; dsimp only
  rw [sc_b2_19T,sc_b2_19bound,sc_b2_19_slope,sc_b2_19c0,sc_b2_19c1,sc_b2_19c2,sc_b2_19c3]; decide +kernel
private theorem sc_b2_19_prf : certifies 23 (slab2 (827/160) (207/40)) sc_b2_19w sc_b2_19r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_19 : Covers2 (827/160) (207/40) := leaf2 sc_b2_19 sc_b2_19_valid sc_b2_19w (BinaryRowFive.checked_as _ _ sc_b2_19_val sc_b2_19_prf)
private theorem sc_b2_20_src : varsKerDExact 1048575 2379502087 120=154321988367405 ∧ gMoment 1048575 2379502087 120=122715878661103650 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_cof : varsKerDExact 1048575 2374069157 119=152393184670883 ∧ gMoment 1048575 2374069157 119=120869712250654276 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_20_qL : B6402ProfileSecant.vquotLbQ 2379502087 1 800 120 (207/40) = (207009382140848683477/144115050636902400000) := by
  change ((varsKerDExact 1048575 2379502087 120:ℚ)-varsKerDUpperQ 1048575 ((2379502087:ℚ)-(207/40)*1048575) 119) / _ = _
  rw [sc_b2_20_src.1, show ((2379502087:ℚ)-(207/40)*1048575)=(((18992605691:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 18992605691 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 18992605691 8=81815860712899825894615 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_20_qR : B6402ProfileSecant.vquotLbQ 2379502087 1 800 120 (829/160) = (3313633702681786443661/2305840810190438400000) := by
  change ((varsKerDExact 1048575 2379502087 120:ℚ)-varsKerDUpperQ 1048575 ((2379502087:ℚ)-(829/160)*1048575) 119) / _ = _
  rw [sc_b2_20_src.1, show ((2379502087:ℚ)-(829/160)*1048575)=(((75970213049:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75970213049 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75970213049 32=1309046353464256176773695 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_20 : Ticket := ⟨⟨2379502087,5432930,800,120,0,0,1,39152387,(207/40),(829/160)⟩,88,2905624807,2771,777780960,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_20_valid : soundScalarTicket 27000 sc_b2_20=true := by decide +kernel
private theorem sc_b2_20_slope : B6402EndpointBudget.slope sc_b2_20.plan=(35371538235403/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2379502087 1 800 120 (829/160)-B6402ProfileSecant.vquotLbQ 2379502087 1 800 120 (207/40))/(_-_)=_
  rw [sc_b2_20_qR,sc_b2_20_qL]; decide +kernel
private def sc_b2_20w : Weights := [(0,(94495785763/31250)),(1,(94495785763/62500)),(4,(283487357289/125000)),(5,(94495785763/125000)),(6,(225077148707157/4000000)),(8,(313746267764024573913/85899345920000))]
private def sc_b2_20r : Row := ⟨[(0,(4128408526037/80000)),(1,(8761176736733/160000)),(2,(7202468758629/128000)),(3,(35930170241257/640000)),(22,(-346214741556598087641/85899345920000))],(339917670213481263290704421/9607670042460160000)⟩
private theorem sc_b2_20c0 : weightedCost sc_b2_20.plan sc_b2_20.d 0 39151787 5=33027268208296 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39151787+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_20_l0.1,sc_b2_20_l1.1,sc_b2_20_l0.2,sc_b2_20_l1.2]; decide +kernel
private theorem sc_b2_20c1 : weightedCost sc_b2_20.plan sc_b2_20.d 1 39151787 5=35044706946932 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39151787+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_20_l2.1,sc_b2_20_l3.1,sc_b2_20_l2.2,sc_b2_20_l3.2]; decide +kernel
private theorem sc_b2_20c2 : weightedCost sc_b2_20.plan sc_b2_20.d 2 39151787 5=36012343793145 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39151787+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_20_l4.1,sc_b2_20_l5.1,sc_b2_20_l4.2,sc_b2_20_l5.2]; decide +kernel
private theorem sc_b2_20c3 : weightedCost sc_b2_20.plan sc_b2_20.d 3 39151787 5=35930170241257 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39151787+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_20_l6.1,sc_b2_20_l7.1,sc_b2_20_l6.2,sc_b2_20_l7.2]; decide +kernel
private theorem sc_b2_20T : (sc_b2_20.plan.cap:ℚ)-sc_b2_20.plan.s*5=39151787 := by decide +kernel
private theorem sc_b2_20bound : B6402EndpointBudget.rhs sc_b2_20.plan 5=(339917670213481263290704421/9607670042460160000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_20T]
  change (B6402ProfileSecant.vquotLbQ 2379502087 1 800 120 (207/40)-B6402EndpointBudget.slope sc_b2_20.plan*(207/40))*(39151787+1)+
    (5*(varsKerDExact 1048575 2374069157 119:ℚ)-1*((gMoment 1048575 2379502087 120:ℚ)-gMoment 1048575 2374069157 119))/_=_
  rw [sc_b2_20_qL,sc_b2_20_slope,sc_b2_20_cof.1,sc_b2_20_src.2,sc_b2_20_cof.2]; decide +kernel
private theorem sc_b2_20_val : target sc_b2_20.plan sc_b2_20.d 5=sc_b2_20r := by
  unfold target; dsimp only
  rw [sc_b2_20T,sc_b2_20bound,sc_b2_20_slope,sc_b2_20c0,sc_b2_20c1,sc_b2_20c2,sc_b2_20c3]; decide +kernel
private theorem sc_b2_20_prf : certifies 23 (slab2 (207/40) (829/160)) sc_b2_20w sc_b2_20r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_20 : Covers2 (207/40) (829/160) := leaf2 sc_b2_20 sc_b2_20_valid sc_b2_20w (BinaryRowFive.checked_as _ _ sc_b2_20_val sc_b2_20_prf)
private theorem sc_b2_21_src : varsKerDExact 1048575 2378925423 120=154245212935645 ∧ gMoment 1048575 2378925423 120=122626523703517070 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_cof : varsKerDExact 1048575 2373485940 119=152316349485830 ∧ gMoment 1048575 2373485940 119=120780511425638810 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_21_qL : B6402ProfileSecant.vquotLbQ 2378925423 1 800 120 (829/160) = (16561310662705651429313/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2378925423 120:ℚ)-varsKerDUpperQ 1048575 ((2378925423:ℚ)-(829/160)*1048575) 119) / _ = _
  rw [sc_b2_21_src.1, show ((2378925423:ℚ)-(829/160)*1048575)=(((75951759801:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75951759801 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75951759801 32=1308393716006812835098687 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_21_qR : B6402ProfileSecant.vquotLbQ 2378925423 1 800 120 (83/16) = (4142181683500229619737/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2378925423 120:ℚ)-varsKerDUpperQ 1048575 ((2378925423:ℚ)-(83/16)*1048575) 119) / _ = _
  rw [sc_b2_21_src.1, show ((2378925423:ℚ)-(83/16)*1048575)=(((37975775043:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37975775043 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37975775043 16=327096574983879392012263 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_21 : Ticket := ⟨⟨2378925423,5439483,800,120,0,0,1,39152387,(829/160),(83/16)⟩,88,2905834503,2771,778567320,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_21_valid : soundScalarTicket 27000 sc_b2_21=true := by decide +kernel
private theorem sc_b2_21_slope : B6402EndpointBudget.slope sc_b2_21.plan=(35362617339089/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2378925423 1 800 120 (83/16)-B6402ProfileSecant.vquotLbQ 2378925423 1 800 120 (829/160))/(_-_)=_
  rw [sc_b2_21_qR,sc_b2_21_qL]; decide +kernel
private def sc_b2_21w : Weights := [(0,(94495785763/31250)),(1,(94495785763/62500)),(4,(283487357289/125000)),(5,(94495785763/125000)),(6,(225077148707157/4000000)),(8,(62731790100742129311/17179869184000))]
private def sc_b2_21r : Row := ⟨[(0,(4128408526037/80000)),(1,(8761176736733/160000)),(2,(7202468758629/128000)),(3,(35930170241257/640000)),(22,(-346127424296284160283/85899345920000))],(16987226120441404533431717901/480383502123008000000)⟩
private theorem sc_b2_21c0 : weightedCost sc_b2_21.plan sc_b2_21.d 0 39151787 5=33027268208296 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39151787+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_21_l0.1,sc_b2_21_l1.1,sc_b2_21_l0.2,sc_b2_21_l1.2]; decide +kernel
private theorem sc_b2_21c1 : weightedCost sc_b2_21.plan sc_b2_21.d 1 39151787 5=35044706946932 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39151787+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_21_l2.1,sc_b2_21_l3.1,sc_b2_21_l2.2,sc_b2_21_l3.2]; decide +kernel
private theorem sc_b2_21c2 : weightedCost sc_b2_21.plan sc_b2_21.d 2 39151787 5=36012343793145 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39151787+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_21_l4.1,sc_b2_21_l5.1,sc_b2_21_l4.2,sc_b2_21_l5.2]; decide +kernel
private theorem sc_b2_21c3 : weightedCost sc_b2_21.plan sc_b2_21.d 3 39151787 5=35930170241257 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39151787+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_21_l6.1,sc_b2_21_l7.1,sc_b2_21_l6.2,sc_b2_21_l7.2]; decide +kernel
private theorem sc_b2_21T : (sc_b2_21.plan.cap:ℚ)-sc_b2_21.plan.s*5=39151787 := by decide +kernel
private theorem sc_b2_21bound : B6402EndpointBudget.rhs sc_b2_21.plan 5=(16987226120441404533431717901/480383502123008000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_21T]
  change (B6402ProfileSecant.vquotLbQ 2378925423 1 800 120 (829/160)-B6402EndpointBudget.slope sc_b2_21.plan*(829/160))*(39151787+1)+
    (5*(varsKerDExact 1048575 2373485940 119:ℚ)-1*((gMoment 1048575 2378925423 120:ℚ)-gMoment 1048575 2373485940 119))/_=_
  rw [sc_b2_21_qL,sc_b2_21_slope,sc_b2_21_cof.1,sc_b2_21_src.2,sc_b2_21_cof.2]; decide +kernel
private theorem sc_b2_21_val : target sc_b2_21.plan sc_b2_21.d 5=sc_b2_21r := by
  unfold target; dsimp only
  rw [sc_b2_21T,sc_b2_21bound,sc_b2_21_slope,sc_b2_21c0,sc_b2_21c1,sc_b2_21c2,sc_b2_21c3]; decide +kernel
private theorem sc_b2_21_prf : certifies 23 (slab2 (829/160) (83/16)) sc_b2_21w sc_b2_21r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_21 : Covers2 (829/160) (83/16) := leaf2 sc_b2_21 sc_b2_21_valid sc_b2_21w (BinaryRowFive.checked_as _ _ sc_b2_21_val sc_b2_21_prf)
private theorem sc_b2_22_src : varsKerDExact 1048575 2378348671 120=154168442918805 ∧ gMoment 1048575 2378348671 120=122537193980422590 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_cof : varsKerDExact 1048575 2372902634 119=152239509605026 ∧ gMoment 1048575 2372902634 119=120691312902356026 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_22_qL : B6402ProfileSecant.vquotLbQ 2378348671 1 800 120 (83/16) = (828092516684913294853/576460202547609600000) := by
  change ((varsKerDExact 1048575 2378348671 120:ℚ)-varsKerDUpperQ 1048575 ((2378348671:ℚ)-(83/16)*1048575) 119) / _ = _
  rw [sc_b2_22_src.1, show ((2378348671:ℚ)-(83/16)*1048575)=(((37966547011:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37966547011 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37966547011 16=326933431885359465013735 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_22_qR : B6402ProfileSecant.vquotLbQ 2378348671 1 800 120 (831/160) = (3313852906773095199973/2305840810190438400000) := by
  change ((varsKerDExact 1048575 2378348671 120:ℚ)-varsKerDUpperQ 1048575 ((2378348671:ℚ)-(831/160)*1048575) 119) / _ = _
  rw [sc_b2_22_src.1, show ((2378348671:ℚ)-(831/160)*1048575)=(((75932884307:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75932884307 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75932884307 32=1307726313341270649952135 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_22 : Ticket := ⟨⟨2378348671,5446037,800,120,0,0,1,39152387,(83/16),(831/160)⟩,88,2906044231,2771,779353800,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_22_valid : soundScalarTicket 27000 sc_b2_22=true := by decide +kernel
private theorem sc_b2_22_slope : B6402EndpointBudget.slope sc_b2_22.plan=(35353695096727/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2378348671 1 800 120 (831/160)-B6402ProfileSecant.vquotLbQ 2378348671 1 800 120 (83/16))/(_-_)=_
  rw [sc_b2_22_qR,sc_b2_22_qL]; decide +kernel
private def sc_b2_22w : Weights := [(0,(94495785763/31250)),(1,(94495785763/62500)),(4,(283487357289/125000)),(5,(94495785763/125000)),(6,(225077148707157/4000000)),(8,(313571620068350235741/85899345920000))]
private def sc_b2_22r : Row := ⟨[(0,(4128408526037/80000)),(1,(8761176736733/160000)),(2,(7202468758629/128000)),(3,(35930170241257/640000)),(22,(-346040093860923749469/85899345920000))],(3395708379149738184868943779/96076700424601600000)⟩
private theorem sc_b2_22c0 : weightedCost sc_b2_22.plan sc_b2_22.d 0 39151787 5=33027268208296 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39151787+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_22_l0.1,sc_b2_22_l1.1,sc_b2_22_l0.2,sc_b2_22_l1.2]; decide +kernel
private theorem sc_b2_22c1 : weightedCost sc_b2_22.plan sc_b2_22.d 1 39151787 5=35044706946932 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39151787+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_22_l2.1,sc_b2_22_l3.1,sc_b2_22_l2.2,sc_b2_22_l3.2]; decide +kernel
private theorem sc_b2_22c2 : weightedCost sc_b2_22.plan sc_b2_22.d 2 39151787 5=36012343793145 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39151787+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_22_l4.1,sc_b2_22_l5.1,sc_b2_22_l4.2,sc_b2_22_l5.2]; decide +kernel
private theorem sc_b2_22c3 : weightedCost sc_b2_22.plan sc_b2_22.d 3 39151787 5=35930170241257 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39151787+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_22_l6.1,sc_b2_22_l7.1,sc_b2_22_l6.2,sc_b2_22_l7.2]; decide +kernel
private theorem sc_b2_22T : (sc_b2_22.plan.cap:ℚ)-sc_b2_22.plan.s*5=39151787 := by decide +kernel
private theorem sc_b2_22bound : B6402EndpointBudget.rhs sc_b2_22.plan 5=(3395708379149738184868943779/96076700424601600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_22T]
  change (B6402ProfileSecant.vquotLbQ 2378348671 1 800 120 (83/16)-B6402EndpointBudget.slope sc_b2_22.plan*(83/16))*(39151787+1)+
    (5*(varsKerDExact 1048575 2372902634 119:ℚ)-1*((gMoment 1048575 2378348671 120:ℚ)-gMoment 1048575 2372902634 119))/_=_
  rw [sc_b2_22_qL,sc_b2_22_slope,sc_b2_22_cof.1,sc_b2_22_src.2,sc_b2_22_cof.2]; decide +kernel
private theorem sc_b2_22_val : target sc_b2_22.plan sc_b2_22.d 5=sc_b2_22r := by
  unfold target; dsimp only
  rw [sc_b2_22T,sc_b2_22bound,sc_b2_22_slope,sc_b2_22c0,sc_b2_22c1,sc_b2_22c2,sc_b2_22c3]; decide +kernel
private theorem sc_b2_22_prf : certifies 23 (slab2 (83/16) (831/160)) sc_b2_22w sc_b2_22r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_22 : Covers2 (83/16) (831/160) := leaf2 sc_b2_22 sc_b2_22_valid sc_b2_22w (BinaryRowFive.checked_as _ _ sc_b2_22_val sc_b2_22_prf)
private theorem sc_b2_23_src : varsKerDExact 1048575 2377772007 120=154091708575331 ∧ gMoment 1048575 2377772007 120=122447932228197038 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_cof : varsKerDExact 1048575 2372319417 119=152162715089202 ∧ gMoment 1048575 2372319417 119=120602204118764552 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_23_qL : B6402ProfileSecant.vquotLbQ 2377772007 1 800 120 (831/160) = (132499442917214005933/92233632407617536000) := by
  change ((varsKerDExact 1048575 2377772007 120:ℚ)-varsKerDUpperQ 1048575 ((2377772007:ℚ)-(831/160)*1048575) 119) / _ = _
  rw [sc_b2_23_src.1, show ((2377772007:ℚ)-(831/160)*1048575)=(((75914431059:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75914431059 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75914431059 32=1307074005147690394896775 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_23_qR : B6402ProfileSecant.vquotLbQ 2377772007 1 800 120 (26/5) = (3236297401166638741/2251797666201600000) := by
  change ((varsKerDExact 1048575 2377772007 120:ℚ)-varsKerDUpperQ 1048575 ((2377772007:ℚ)-(26/5)*1048575) 119) / _ = _
  rw [sc_b2_23_src.1, show ((2377772007:ℚ)-(26/5)*1048575)=(((2372319417:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 2372319417 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 2372319417 1=1276432219549188432895 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_23 : Ticket := ⟨⟨2377772007,5452590,800,120,0,0,1,39152387,(831/160),(26/5)⟩,88,2906253927,2771,780140160,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_23_valid : soundScalarTicket 27000 sc_b2_23=true := by decide +kernel
private theorem sc_b2_23_slope : B6402EndpointBudget.slope sc_b2_23.plan=(35344774200413/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2377772007 1 800 120 (26/5)-B6402ProfileSecant.vquotLbQ 2377772007 1 800 120 (831/160))/(_-_)=_
  rw [sc_b2_23_qR,sc_b2_23_qL]; decide +kernel
private def sc_b2_23w : Weights := [(0,(94495785763/31250)),(1,(94495785763/62500)),(4,(283487357289/125000)),(5,(94495785763/125000)),(6,(225077148707157/4000000)),(8,(313484302808036308383/85899345920000))]
private def sc_b2_23r : Row := ⟨[(0,(4128408526037/80000)),(1,(8761176736733/160000)),(2,(7202468758629/128000)),(3,(35930170241257/640000)),(22,(-345952776600609822111/85899345920000))],(106062057757996340161465001/3002396888268800000)⟩
private theorem sc_b2_23c0 : weightedCost sc_b2_23.plan sc_b2_23.d 0 39151787 5=33027268208296 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39151787+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_23_l0.1,sc_b2_23_l1.1,sc_b2_23_l0.2,sc_b2_23_l1.2]; decide +kernel
private theorem sc_b2_23c1 : weightedCost sc_b2_23.plan sc_b2_23.d 1 39151787 5=35044706946932 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39151787+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_23_l2.1,sc_b2_23_l3.1,sc_b2_23_l2.2,sc_b2_23_l3.2]; decide +kernel
private theorem sc_b2_23c2 : weightedCost sc_b2_23.plan sc_b2_23.d 2 39151787 5=36012343793145 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39151787+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_23_l4.1,sc_b2_23_l5.1,sc_b2_23_l4.2,sc_b2_23_l5.2]; decide +kernel
private theorem sc_b2_23c3 : weightedCost sc_b2_23.plan sc_b2_23.d 3 39151787 5=35930170241257 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39151787+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_23_l6.1,sc_b2_23_l7.1,sc_b2_23_l6.2,sc_b2_23_l7.2]; decide +kernel
private theorem sc_b2_23T : (sc_b2_23.plan.cap:ℚ)-sc_b2_23.plan.s*5=39151787 := by decide +kernel
private theorem sc_b2_23bound : B6402EndpointBudget.rhs sc_b2_23.plan 5=(106062057757996340161465001/3002396888268800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_23T]
  change (B6402ProfileSecant.vquotLbQ 2377772007 1 800 120 (831/160)-B6402EndpointBudget.slope sc_b2_23.plan*(831/160))*(39151787+1)+
    (5*(varsKerDExact 1048575 2372319417 119:ℚ)-1*((gMoment 1048575 2377772007 120:ℚ)-gMoment 1048575 2372319417 119))/_=_
  rw [sc_b2_23_qL,sc_b2_23_slope,sc_b2_23_cof.1,sc_b2_23_src.2,sc_b2_23_cof.2]; decide +kernel
private theorem sc_b2_23_val : target sc_b2_23.plan sc_b2_23.d 5=sc_b2_23r := by
  unfold target; dsimp only
  rw [sc_b2_23T,sc_b2_23bound,sc_b2_23_slope,sc_b2_23c0,sc_b2_23c1,sc_b2_23c2,sc_b2_23c3]; decide +kernel
private theorem sc_b2_23_prf : certifies 23 (slab2 (831/160) (26/5)) sc_b2_23w sc_b2_23r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_23 : Covers2 (831/160) (26/5) := leaf2 sc_b2_23 sc_b2_23_valid sc_b2_23w (BinaryRowFive.checked_as _ _ sc_b2_23_val sc_b2_23_prf)
private theorem sc_b2_24_src : varsKerDExact 1048575 2377195255 120=154014973451987 ∧ gMoment 1048575 2377195255 120=122358681643551486 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_cof : varsKerDExact 1048575 2371736111 119=152085917213429 ∧ gMoment 1048575 2371736111 119=120513100644508450 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_24_qL : B6402ProfileSecant.vquotLbQ 2377195255 1 800 120 (26/5) = (16174742882933253257/11258988331008000000) := by
  change ((varsKerDExact 1048575 2377195255 120:ℚ)-varsKerDUpperQ 1048575 ((2377195255:ℚ)-(26/5)*1048575) 119) / _ = _
  rw [sc_b2_24_src.1, show ((2377195255:ℚ)-(26/5)*1048575)=(((2371742665:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 2371742665 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 2371742665 1=1275795263416404894943 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_24_qR : B6402ProfileSecant.vquotLbQ 2377195255 1 800 120 (833/160) = (16570347170317034000633/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2377195255 120:ℚ)-varsKerDUpperQ 1048575 ((2377195255:ℚ)-(833/160)*1048575) 119) / _ = _
  rw [sc_b2_24_src.1, show ((2377195255:ℚ)-(833/160)*1048575)=(((75895555565:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75895555565 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75895555565 32=1306406939280205229756167 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_24 : Ticket := ⟨⟨2377195255,5459144,800,120,0,0,1,39152387,(26/5),(833/160)⟩,88,2906463655,2771,780926640,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_24_valid : soundScalarTicket 27000 sc_b2_24=true := by decide +kernel
private theorem sc_b2_24_slope : B6402EndpointBudget.slope sc_b2_24.plan=(35335851958051/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2377195255 1 800 120 (833/160)-B6402ProfileSecant.vquotLbQ 2377195255 1 800 120 (26/5))/(_-_)=_
  rw [sc_b2_24_qR,sc_b2_24_qL]; decide +kernel
private def sc_b2_24w : Weights := [(0,(94495785763/31250)),(1,(94495785763/62500)),(4,(283487357289/125000)),(5,(94495785763/125000)),(6,(225077148707157/4000000)),(8,(313396972372675897569/85899345920000))]
private def sc_b2_24r : Row := ⟨[(0,(4128408526037/80000)),(1,(8761176736733/160000)),(2,(7202468758629/128000)),(3,(35930170241257/640000)),(22,(-345865446165249411297/85899345920000))],(530037589690261998888189683/15011984441344000000)⟩
private theorem sc_b2_24c0 : weightedCost sc_b2_24.plan sc_b2_24.d 0 39151787 5=33027268208296 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39151787+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_24_l0.1,sc_b2_24_l1.1,sc_b2_24_l0.2,sc_b2_24_l1.2]; decide +kernel
private theorem sc_b2_24c1 : weightedCost sc_b2_24.plan sc_b2_24.d 1 39151787 5=35044706946932 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39151787+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_24_l2.1,sc_b2_24_l3.1,sc_b2_24_l2.2,sc_b2_24_l3.2]; decide +kernel
private theorem sc_b2_24c2 : weightedCost sc_b2_24.plan sc_b2_24.d 2 39151787 5=36012343793145 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39151787+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_24_l4.1,sc_b2_24_l5.1,sc_b2_24_l4.2,sc_b2_24_l5.2]; decide +kernel
private theorem sc_b2_24c3 : weightedCost sc_b2_24.plan sc_b2_24.d 3 39151787 5=35930170241257 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39151787+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_24_l6.1,sc_b2_24_l7.1,sc_b2_24_l6.2,sc_b2_24_l7.2]; decide +kernel
private theorem sc_b2_24T : (sc_b2_24.plan.cap:ℚ)-sc_b2_24.plan.s*5=39151787 := by decide +kernel
private theorem sc_b2_24bound : B6402EndpointBudget.rhs sc_b2_24.plan 5=(530037589690261998888189683/15011984441344000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_24T]
  change (B6402ProfileSecant.vquotLbQ 2377195255 1 800 120 (26/5)-B6402EndpointBudget.slope sc_b2_24.plan*(26/5))*(39151787+1)+
    (5*(varsKerDExact 1048575 2371736111 119:ℚ)-1*((gMoment 1048575 2377195255 120:ℚ)-gMoment 1048575 2371736111 119))/_=_
  rw [sc_b2_24_qL,sc_b2_24_slope,sc_b2_24_cof.1,sc_b2_24_src.2,sc_b2_24_cof.2]; decide +kernel
private theorem sc_b2_24_val : target sc_b2_24.plan sc_b2_24.d 5=sc_b2_24r := by
  unfold target; dsimp only
  rw [sc_b2_24T,sc_b2_24bound,sc_b2_24_slope,sc_b2_24c0,sc_b2_24c1,sc_b2_24c2,sc_b2_24c3]; decide +kernel
private theorem sc_b2_24_prf : certifies 23 (slab2 (26/5) (833/160)) sc_b2_24w sc_b2_24r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_24 : Covers2 (26/5) (833/160) := leaf2 sc_b2_24 sc_b2_24_valid sc_b2_24w (BinaryRowFive.checked_as _ _ sc_b2_24_val sc_b2_24_prf)
private theorem sc_b2_25_src : varsKerDExact 1048575 2376618503 120=153938268386303 ∧ gMoment 1048575 2376618503 120=122269499199621154 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_cof : varsKerDExact 1048575 2371152805 119=152009145685892 ∧ gMoment 1048575 2371152805 119=120424056769962180 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_25_qL : B6402ProfileSecant.vquotLbQ 2376618503 1 800 120 (833/160) = (16563534712078594622713/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2376618503 120:ℚ)-varsKerDUpperQ 1048575 ((2376618503:ℚ)-(833/160)*1048575) 119) / _ = _
  rw [sc_b2_25_src.1, show ((2376618503:ℚ)-(833/160)*1048575)=(((75877099501:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75877099501 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75877099501 32=1305754860869710943476487 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_25_qR : B6402ProfileSecant.vquotLbQ 2376618503 1 800 120 (417/80) = (4142735824785980085337/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2376618503 120:ℚ)-varsKerDUpperQ 1048575 ((2376618503:ℚ)-(417/80)*1048575) 119) / _ = _
  rw [sc_b2_25_src.1, show ((2376618503:ℚ)-(417/80)*1048575)=(((37938444893:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37938444893 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37938444893 16=326436863070661404439463 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_25 : Ticket := ⟨⟨2376618503,5465698,800,120,0,0,1,39138260,(833/160),(417/80)⟩,88,2906673383,2772,781713120,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_25_valid : soundScalarTicket 27000 sc_b2_25=true := by decide +kernel
private theorem sc_b2_25_slope : B6402EndpointBudget.slope sc_b2_25.plan=(35326929715689/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2376618503 1 800 120 (417/80)-B6402ProfileSecant.vquotLbQ 2376618503 1 800 120 (833/160))/(_-_)=_
  rw [sc_b2_25_qR,sc_b2_25_qL]; decide +kernel
private def sc_b2_25w : Weights := [(0,(3022773966107/1000000)),(1,(1511386983053/1000000)),(4,(113354023729/50000)),(5,(755693491527/1000000)),(6,(17999674740939/320000)),(8,(1252786369919943391173/343597383680000))]
private def sc_b2_25r : Row := ⟨[(0,(8253837766663/160000)),(1,(8758015453181/160000)),(2,(17999674740939/320000)),(3,(8979301392109/160000)),(22,(-1382613399383462463429/343597383680000))],(67786060070869636593981986073/1921534008492032000000)⟩
private theorem sc_b2_25c0 : weightedCost sc_b2_25.plan sc_b2_25.d 0 39137660 5=33015351066652 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39137660+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_25_l0.1,sc_b2_25_l1.1,sc_b2_25_l0.2,sc_b2_25_l1.2]; decide +kernel
private theorem sc_b2_25c1 : weightedCost sc_b2_25.plan sc_b2_25.d 1 39137660 5=35032061812724 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39137660+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_25_l2.1,sc_b2_25_l3.1,sc_b2_25_l2.2,sc_b2_25_l3.2]; decide +kernel
private theorem sc_b2_25c2 : weightedCost sc_b2_25.plan sc_b2_25.d 2 39137660 5=35999349481878 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39137660+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_25_l4.1,sc_b2_25_l5.1,sc_b2_25_l4.2,sc_b2_25_l5.2]; decide +kernel
private theorem sc_b2_25c3 : weightedCost sc_b2_25.plan sc_b2_25.d 3 39137660 5=35917205568436 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39137660+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_25_l6.1,sc_b2_25_l7.1,sc_b2_25_l6.2,sc_b2_25_l7.2]; decide +kernel
private theorem sc_b2_25T : (sc_b2_25.plan.cap:ℚ)-sc_b2_25.plan.s*5=39137660 := by decide +kernel
private theorem sc_b2_25bound : B6402EndpointBudget.rhs sc_b2_25.plan 5=(67786060070869636593981986073/1921534008492032000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_25T]
  change (B6402ProfileSecant.vquotLbQ 2376618503 1 800 120 (833/160)-B6402EndpointBudget.slope sc_b2_25.plan*(833/160))*(39137660+1)+
    (5*(varsKerDExact 1048575 2371152805 119:ℚ)-1*((gMoment 1048575 2376618503 120:ℚ)-gMoment 1048575 2371152805 119))/_=_
  rw [sc_b2_25_qL,sc_b2_25_slope,sc_b2_25_cof.1,sc_b2_25_src.2,sc_b2_25_cof.2]; decide +kernel
private theorem sc_b2_25_val : target sc_b2_25.plan sc_b2_25.d 5=sc_b2_25r := by
  unfold target; dsimp only
  rw [sc_b2_25T,sc_b2_25bound,sc_b2_25_slope,sc_b2_25c0,sc_b2_25c1,sc_b2_25c2,sc_b2_25c3]; decide +kernel
private theorem sc_b2_25_prf : certifies 23 (slab2 (833/160) (417/80)) sc_b2_25w sc_b2_25r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_25 : Covers2 (833/160) (417/80) := leaf2 sc_b2_25 sc_b2_25_valid sc_b2_25w (BinaryRowFive.checked_as _ _ sc_b2_25_val sc_b2_25_prf)
private theorem sc_b2_26_src : varsKerDExact 1048575 2376442879 120=153914912677415 ∧ gMoment 1048575 2376442879 120=122242345818256410 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_cof : varsKerDExact 1048575 2370970628 119=151985168551691 ∧ gMoment 1048575 2370970628 119=120396246760189480 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_26_qL : B6402ProfileSecant.vquotLbQ 2376442879 1 800 120 (417/80) = (4142211965761892312921/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2376442879 120:ℚ)-varsKerDUpperQ 1048575 ((2376442879:ℚ)-(417/80)*1048575) 119) / _ = _
  rw [sc_b2_26_src.1, show ((2376442879:ℚ)-(417/80)*1048575)=(((37935634909:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37935634909 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37935634909 16=326387230974593555751079 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_26_qR : B6402ProfileSecant.vquotLbQ 2376442879 1 800 120 (167/32) = (16576255865723493145409/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2376442879 120:ℚ)-varsKerDUpperQ 1048575 ((2376442879:ℚ)-(167/32)*1048575) 119) / _ = _
  rw [sc_b2_26_src.1, show ((2376442879:ℚ)-(167/32)*1048575)=(((75871060103:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75871060103 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75871060103 32=1305541515895698299110591 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_26 : Ticket := ⟨⟨2376442879,5472251,800,120,0,0,1,39138260,(417/80),(167/32)⟩,96,2907284119,2772,782499480,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_26_valid : soundScalarTicket 27000 sc_b2_26=true := by decide +kernel
private theorem sc_b2_26_slope : B6402EndpointBudget.slope sc_b2_26.plan=(7064828625443/68719476736000) := by
  change (B6402ProfileSecant.vquotLbQ 2376442879 1 800 120 (167/32)-B6402ProfileSecant.vquotLbQ 2376442879 1 800 120 (417/80))/(_-_)=_
  rw [sc_b2_26_qR,sc_b2_26_qL]; decide +kernel
private def sc_b2_26w : Weights := [(0,(1159846001319/1000000)),(1,(579923000659/1000000)),(4,(869884500989/1000000)),(5,(28996150033/100000)),(6,(17999674740939/320000)),(8,(10661515039160440239/2748779069440))]
private def sc_b2_26r : Row := ⟨[(0,(8543296723833/160000)),(1,(2226762422591/40000)),(2,(17999674740939/320000)),(3,(4410828655207/80000)),(22,(-276500867765684108823/68719476736000))],(67775569705073265712619237579/1921534008492032000000)⟩
private theorem sc_b2_26c0 : weightedCost sc_b2_26.plan sc_b2_26.d 0 39137660 5=34173186895332 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39137660+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_26_l0.1,sc_b2_26_l1.1,sc_b2_26_l0.2,sc_b2_26_l1.2]; decide +kernel
private theorem sc_b2_26c1 : weightedCost sc_b2_26.plan sc_b2_26.d 1 39137660 5=35628198761456 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39137660+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_26_l2.1,sc_b2_26_l3.1,sc_b2_26_l2.2,sc_b2_26_l3.2]; decide +kernel
private theorem sc_b2_26c2 : weightedCost sc_b2_26.plan sc_b2_26.d 2 39137660 5=35999349481878 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39137660+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_26_l4.1,sc_b2_26_l5.1,sc_b2_26_l4.2,sc_b2_26_l5.2]; decide +kernel
private theorem sc_b2_26c3 : weightedCost sc_b2_26.plan sc_b2_26.d 3 39137660 5=35286629241656 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39137660+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_26_l6.1,sc_b2_26_l7.1,sc_b2_26_l6.2,sc_b2_26_l7.2]; decide +kernel
private theorem sc_b2_26T : (sc_b2_26.plan.cap:ℚ)-sc_b2_26.plan.s*5=39137660 := by decide +kernel
private theorem sc_b2_26bound : B6402EndpointBudget.rhs sc_b2_26.plan 5=(67775569705073265712619237579/1921534008492032000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_26T]
  change (B6402ProfileSecant.vquotLbQ 2376442879 1 800 120 (417/80)-B6402EndpointBudget.slope sc_b2_26.plan*(417/80))*(39137660+1)+
    (5*(varsKerDExact 1048575 2370970628 119:ℚ)-1*((gMoment 1048575 2376442879 120:ℚ)-gMoment 1048575 2370970628 119))/_=_
  rw [sc_b2_26_qL,sc_b2_26_slope,sc_b2_26_cof.1,sc_b2_26_src.2,sc_b2_26_cof.2]; decide +kernel
private theorem sc_b2_26_val : target sc_b2_26.plan sc_b2_26.d 5=sc_b2_26r := by
  unfold target; dsimp only
  rw [sc_b2_26T,sc_b2_26bound,sc_b2_26_slope,sc_b2_26c0,sc_b2_26c1,sc_b2_26c2,sc_b2_26c3]; decide +kernel
private theorem sc_b2_26_prf : certifies 23 (slab2 (417/80) (167/32)) sc_b2_26w sc_b2_26r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_26 : Covers2 (417/80) (167/32) := leaf2 sc_b2_26 sc_b2_26_valid sc_b2_26w (BinaryRowFive.checked_as _ _ sc_b2_26_val sc_b2_26_prf)
private theorem sc_b2_27_src : varsKerDExact 1048575 2375813695 120=153831254945014 ∧ gMoment 1048575 2375813695 120=122145102385134368 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_cof : varsKerDExact 1048575 2370334890 119=151901525800130 ∧ gMoment 1048575 2370334890 119=120299265839065610 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_27_qL : B6402ProfileSecant.vquotLbQ 2375813695 1 800 120 (167/32) = (16568756549625312308033/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2375813695 120:ℚ)-varsKerDUpperQ 1048575 ((2375813695:ℚ)-(167/32)*1048575) 119) / _ = _
  rw [sc_b2_27_src.1, show ((2375813695:ℚ)-(167/32)*1048575)=(((75850926215:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75850926215 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75850926215 32=1304830401447680994661567 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_27_qR : B6402ProfileSecant.vquotLbQ 2375813695 1 800 120 (209/40) = (1036010157061361006153/720575253184512000000) := by
  change ((varsKerDExact 1048575 2375813695 120:ℚ)-varsKerDUpperQ 1048575 ((2375813695:ℚ)-(209/40)*1048575) 119) / _ = _
  rw [sc_b2_27_src.1, show ((2375813695:ℚ)-(209/40)*1048575)=(((18962679125:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 18962679125 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 18962679125 8=81551437217770283179447 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_27 : Ticket := ⟨⟨2375813695,5478805,800,120,0,0,1,39138260,(167/32),(209/40)⟩,96,2907441415,2772,783285960,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_27_valid : soundScalarTicket 27000 sc_b2_27=true := by decide +kernel
private theorem sc_b2_27_slope : B6402EndpointBudget.slope sc_b2_27.plan=(35314418884981/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2375813695 1 800 120 (209/40)-B6402ProfileSecant.vquotLbQ 2375813695 1 800 120 (167/32))/(_-_)=_
  rw [sc_b2_27_qR,sc_b2_27_qL]; decide +kernel
private def sc_b2_27w : Weights := [(0,(1159846001319/1000000)),(1,(579923000659/1000000)),(4,(869884500989/1000000)),(5,(28996150033/100000)),(6,(17999674740939/320000)),(8,(1332308795799018855201/343597383680000))]
private def sc_b2_27r : Row := ⟨[(0,(8543296723833/160000)),(1,(2226762422591/40000)),(2,(17999674740939/320000)),(3,(4410828655207/80000)),(22,(-1382123754732384369441/343597383680000))],(33868879671127515280687854299/960767004246016000000)⟩
private theorem sc_b2_27c0 : weightedCost sc_b2_27.plan sc_b2_27.d 0 39137660 5=34173186895332 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39137660+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_27_l0.1,sc_b2_27_l1.1,sc_b2_27_l0.2,sc_b2_27_l1.2]; decide +kernel
private theorem sc_b2_27c1 : weightedCost sc_b2_27.plan sc_b2_27.d 1 39137660 5=35628198761456 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39137660+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_27_l2.1,sc_b2_27_l3.1,sc_b2_27_l2.2,sc_b2_27_l3.2]; decide +kernel
private theorem sc_b2_27c2 : weightedCost sc_b2_27.plan sc_b2_27.d 2 39137660 5=35999349481878 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39137660+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_27_l4.1,sc_b2_27_l5.1,sc_b2_27_l4.2,sc_b2_27_l5.2]; decide +kernel
private theorem sc_b2_27c3 : weightedCost sc_b2_27.plan sc_b2_27.d 3 39137660 5=35286629241656 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39137660+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_27_l6.1,sc_b2_27_l7.1,sc_b2_27_l6.2,sc_b2_27_l7.2]; decide +kernel
private theorem sc_b2_27T : (sc_b2_27.plan.cap:ℚ)-sc_b2_27.plan.s*5=39137660 := by decide +kernel
private theorem sc_b2_27bound : B6402EndpointBudget.rhs sc_b2_27.plan 5=(33868879671127515280687854299/960767004246016000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_27T]
  change (B6402ProfileSecant.vquotLbQ 2375813695 1 800 120 (167/32)-B6402EndpointBudget.slope sc_b2_27.plan*(167/32))*(39137660+1)+
    (5*(varsKerDExact 1048575 2370334890 119:ℚ)-1*((gMoment 1048575 2375813695 120:ℚ)-gMoment 1048575 2370334890 119))/_=_
  rw [sc_b2_27_qL,sc_b2_27_slope,sc_b2_27_cof.1,sc_b2_27_src.2,sc_b2_27_cof.2]; decide +kernel
private theorem sc_b2_27_val : target sc_b2_27.plan sc_b2_27.d 5=sc_b2_27r := by
  unfold target; dsimp only
  rw [sc_b2_27T,sc_b2_27bound,sc_b2_27_slope,sc_b2_27c0,sc_b2_27c1,sc_b2_27c2,sc_b2_27c3]; decide +kernel
private theorem sc_b2_27_prf : certifies 23 (slab2 (167/32) (209/40)) sc_b2_27w sc_b2_27r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_27 : Covers2 (167/32) (209/40) := leaf2 sc_b2_27 sc_b2_27_valid sc_b2_27w (BinaryRowFive.checked_as _ _ sc_b2_27_val sc_b2_27_prf)
private theorem sc_b2_28_src : varsKerDExact 1048575 2375184607 120=153747632478982 ∧ gMoment 1048575 2375184607 120=122047924778789024 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_cof : varsKerDExact 1048575 2369699249 119=151817909136965 ∧ gMoment 1048575 2369699249 119=120202329841794160 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_28_qL : B6402ProfileSecant.vquotLbQ 2375184607 1 800 120 (209/40) = (41421654723538759601/28823010127380480000) := by
  change ((varsKerDExact 1048575 2375184607 120:ℚ)-varsKerDUpperQ 1048575 ((2375184607:ℚ)-(209/40)*1048575) 119) / _ = _
  rw [sc_b2_28_src.1, show ((2375184607:ℚ)-(209/40)*1048575)=(((18957646421:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 18957646421 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 18957646421 8=81507011579955588942775 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_28_qR : B6402ProfileSecant.vquotLbQ 2375184607 1 800 120 (837/160) = (3315213162752091277789/2305840810190438400000) := by
  change ((varsKerDExact 1048575 2375184607 120:ℚ)-varsKerDUpperQ 1048575 ((2375184607:ℚ)-(837/160)*1048575) 119) / _ = _
  rw [sc_b2_28_src.1, show ((2375184607:ℚ)-(837/160)*1048575)=(((75830375969:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75830375969 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75830375969 32=1304104781354944470535855 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_28 : Ticket := ⟨⟨2375184607,5485358,800,120,0,0,1,39138260,(209/40),(837/160)⟩,96,2907598687,2772,784072320,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_28_valid : soundScalarTicket 27000 sc_b2_28=true := by decide +kernel
private theorem sc_b2_28_slope : B6402EndpointBudget.slope sc_b2_28.plan=(35304696111163/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2375184607 1 800 120 (837/160)-B6402ProfileSecant.vquotLbQ 2375184607 1 800 120 (209/40))/(_-_)=_
  rw [sc_b2_28_qR,sc_b2_28_qL]; decide +kernel
private def sc_b2_28w : Weights := [(0,(1159846001319/1000000)),(1,(579923000659/1000000)),(4,(869884500989/1000000)),(5,(28996150033/100000)),(6,(17999674740939/320000)),(8,(1331928269173350295503/343597383680000))]
private def sc_b2_28r : Row := ⟨[(0,(8543296723833/160000)),(1,(2226762422591/40000)),(2,(17999674740939/320000)),(3,(4410828655207/80000)),(22,(-1381743228106715809743/343597383680000))],(6769995204422209992758841033/192153400849203200000)⟩
private theorem sc_b2_28c0 : weightedCost sc_b2_28.plan sc_b2_28.d 0 39137660 5=34173186895332 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39137660+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_28_l0.1,sc_b2_28_l1.1,sc_b2_28_l0.2,sc_b2_28_l1.2]; decide +kernel
private theorem sc_b2_28c1 : weightedCost sc_b2_28.plan sc_b2_28.d 1 39137660 5=35628198761456 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39137660+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_28_l2.1,sc_b2_28_l3.1,sc_b2_28_l2.2,sc_b2_28_l3.2]; decide +kernel
private theorem sc_b2_28c2 : weightedCost sc_b2_28.plan sc_b2_28.d 2 39137660 5=35999349481878 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39137660+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_28_l4.1,sc_b2_28_l5.1,sc_b2_28_l4.2,sc_b2_28_l5.2]; decide +kernel
private theorem sc_b2_28c3 : weightedCost sc_b2_28.plan sc_b2_28.d 3 39137660 5=35286629241656 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39137660+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_28_l6.1,sc_b2_28_l7.1,sc_b2_28_l6.2,sc_b2_28_l7.2]; decide +kernel
private theorem sc_b2_28T : (sc_b2_28.plan.cap:ℚ)-sc_b2_28.plan.s*5=39137660 := by decide +kernel
private theorem sc_b2_28bound : B6402EndpointBudget.rhs sc_b2_28.plan 5=(6769995204422209992758841033/192153400849203200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_28T]
  change (B6402ProfileSecant.vquotLbQ 2375184607 1 800 120 (209/40)-B6402EndpointBudget.slope sc_b2_28.plan*(209/40))*(39137660+1)+
    (5*(varsKerDExact 1048575 2369699249 119:ℚ)-1*((gMoment 1048575 2375184607 120:ℚ)-gMoment 1048575 2369699249 119))/_=_
  rw [sc_b2_28_qL,sc_b2_28_slope,sc_b2_28_cof.1,sc_b2_28_src.2,sc_b2_28_cof.2]; decide +kernel
private theorem sc_b2_28_val : target sc_b2_28.plan sc_b2_28.d 5=sc_b2_28r := by
  unfold target; dsimp only
  rw [sc_b2_28T,sc_b2_28bound,sc_b2_28_slope,sc_b2_28c0,sc_b2_28c1,sc_b2_28c2,sc_b2_28c3]; decide +kernel
private theorem sc_b2_28_prf : certifies 23 (slab2 (209/40) (837/160)) sc_b2_28w sc_b2_28r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_28 : Covers2 (209/40) (837/160) := leaf2 sc_b2_28 sc_b2_28_valid sc_b2_28w (BinaryRowFive.checked_as _ _ sc_b2_28_val sc_b2_28_prf)
private theorem sc_b2_29_src : varsKerDExact 1048575 2374555423 120=153664025265466 ∧ gMoment 1048575 2374555423 120=121950795793446932 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_cof : varsKerDExact 1048575 2369063511 119=151734312768655 ∧ gMoment 1048575 2369063511 119=120105453755374390 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l0 : rankKerD 992 120=111785308 ∧ localMoment 992 120=78436333842 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l1 : rankKerD 992 119=110912152 ∧ localMoment 992 119=77785140298 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l2 : rankKerD 896 120=90630316 ∧ localMoment 896 120=57800553650 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l3 : rankKerD 895 119=89719980 ∧ localMoment 895 119=57128951110 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l6 : rankKerD 704 120=54983500 ∧ localMoment 704 120=28042947570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_l7 : rankKerD 701 119=54081889 ∧ localMoment 701 119=27456107910 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_29_qL : B6402ProfileSecant.vquotLbQ 2374555423 1 800 120 (837/160) = (16568608907123110445393/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2374555423 120:ℚ)-varsKerDUpperQ 1048575 ((2374555423:ℚ)-(837/160)*1048575) 119) / _ = _
  rw [sc_b2_29_src.1, show ((2374555423:ℚ)-(837/160)*1048575)=(((75810242081:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75810242081 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75810242081 32=1303394058450970291257007 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_29_qR : B6402ProfileSecant.vquotLbQ 2374555423 1 800 120 (419/80) = (4144002698037150722657/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2374555423 120:ℚ)-varsKerDUpperQ 1048575 ((2374555423:ℚ)-(419/80)*1048575) 119) / _ = _
  rw [sc_b2_29_src.1, show ((2374555423:ℚ)-(419/80)*1048575)=(((37905016183:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37905016183 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37905016183 16=325846664141486199702943 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_29 : Ticket := ⟨⟨2374555423,5491912,800,120,0,0,1,39124143,(837/160),(419/80)⟩,96,2907755983,2773,784858800,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_29_valid : soundScalarTicket 27000 sc_b2_29=true := by decide +kernel
private theorem sc_b2_29_slope : B6402EndpointBudget.slope sc_b2_29.plan=(35294971868929/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2374555423 1 800 120 (419/80)-B6402ProfileSecant.vquotLbQ 2374555423 1 800 120 (837/160))/(_-_)=_
  rw [sc_b2_29_qR,sc_b2_29_qL]; decide +kernel
private def sc_b2_29w : Weights := [(0,(144928445577/125000)),(1,(144928445577/250000)),(4,(434785336731/500000)),(5,(144928445577/500000)),(6,(56228694326283/1000000)),(8,(166383424707736567883/42949672960000))]
private def sc_b2_29r : Row := ⟨[(0,(427010756901/8000)),(1,(2225959221759/40000)),(2,(35986364368821/640000)),(3,(35273901199169/640000)),(22,(-172608048111600745547/42949672960000))],(25364264408707124529208702307/720575253184512000000)⟩
private theorem sc_b2_29c0 : weightedCost sc_b2_29.plan sc_b2_29.d 0 39123543 5=34160860552080 := by
  change ((rankKerD 992 120:ℚ)-rankKerD 992 119)*(39123543+1)+5*(rankKerD 992 119:ℚ)-1*((localMoment 992 120:ℚ)-localMoment 992 119)=_
  rw [sc_b2_29_l0.1,sc_b2_29_l1.1,sc_b2_29_l0.2,sc_b2_29_l1.2]; decide +kernel
private theorem sc_b2_29c1 : weightedCost sc_b2_29.plan sc_b2_29.d 1 39123543 5=35615347548144 := by
  change ((rankKerD 896 120:ℚ)-rankKerD 895 119)*(39123543+1)+5*(rankKerD 895 119:ℚ)-1*((localMoment 896 120:ℚ)-localMoment 895 119)=_
  rw [sc_b2_29_l2.1,sc_b2_29_l3.1,sc_b2_29_l2.2,sc_b2_29_l3.2]; decide +kernel
private theorem sc_b2_29c2 : weightedCost sc_b2_29.plan sc_b2_29.d 2 39123543 5=35986364368821 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39123543+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_29_l4.1,sc_b2_29_l5.1,sc_b2_29_l4.2,sc_b2_29_l5.2]; decide +kernel
private theorem sc_b2_29c3 : weightedCost sc_b2_29.plan sc_b2_29.d 3 39123543 5=35273901199169 := by
  change ((rankKerD 704 120:ℚ)-rankKerD 701 119)*(39123543+1)+5*(rankKerD 701 119:ℚ)-1*((localMoment 704 120:ℚ)-localMoment 701 119)=_
  rw [sc_b2_29_l6.1,sc_b2_29_l7.1,sc_b2_29_l6.2,sc_b2_29_l7.2]; decide +kernel
private theorem sc_b2_29T : (sc_b2_29.plan.cap:ℚ)-sc_b2_29.plan.s*5=39123543 := by decide +kernel
private theorem sc_b2_29bound : B6402EndpointBudget.rhs sc_b2_29.plan 5=(25364264408707124529208702307/720575253184512000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_29T]
  change (B6402ProfileSecant.vquotLbQ 2374555423 1 800 120 (837/160)-B6402EndpointBudget.slope sc_b2_29.plan*(837/160))*(39123543+1)+
    (5*(varsKerDExact 1048575 2369063511 119:ℚ)-1*((gMoment 1048575 2374555423 120:ℚ)-gMoment 1048575 2369063511 119))/_=_
  rw [sc_b2_29_qL,sc_b2_29_slope,sc_b2_29_cof.1,sc_b2_29_src.2,sc_b2_29_cof.2]; decide +kernel
private theorem sc_b2_29_val : target sc_b2_29.plan sc_b2_29.d 5=sc_b2_29r := by
  unfold target; dsimp only
  rw [sc_b2_29T,sc_b2_29bound,sc_b2_29_slope,sc_b2_29c0,sc_b2_29c1,sc_b2_29c2,sc_b2_29c3]; decide +kernel
private theorem sc_b2_29_prf : certifies 23 (slab2 (837/160) (419/80)) sc_b2_29w sc_b2_29r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_29 : Covers2 (837/160) (419/80) := leaf2 sc_b2_29 sc_b2_29_valid sc_b2_29w (BinaryRowFive.checked_as _ _ sc_b2_29_val sc_b2_29_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b2_15

section Sec_sc_b2_30
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers2 slab2 target
private theorem sc_b2_30_src : varsKerDExact 1048575 2967407799 150=299671861090175 ∧ gMoment 1048575 2967407799 150=297244810939208450 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_cof : varsKerDExact 1048575 2961909333 149=296655973565629 ∧ gMoment 1048575 2961909333 149=293639070049060948 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l0 : rankKerD 1240 150=218114895 ∧ localMoment 1240 150=191332671495 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l1 : rankKerD 1240 149=216750880 ∧ localMoment 1240 149=190060852355 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l2 : rankKerD 1120 150=176834235 ∧ localMoment 1120 150=140994492535 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l3 : rankKerD 1119 149=175411835 ∧ localMoment 1119 149=139682413420 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l4 : rankKerD 1000 150=139887975 ∧ localMoment 1000 150=100365369575 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l5 : rankKerD 998 149=138450449 ∧ localMoment 998 149=99101175327 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l6 : rankKerD 880 150=107276115 ∧ localMoment 880 150=68405046615 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_l7 : rankKerD 877 149=105866722 ∧ localMoment 877 149=67257744598 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_30_qL : B6402ProfileSecant.vquotLbQ 2967407799 1 1000 150 (419/80) = (6473643889270851348901/4503595332403200000000) := by
  change ((varsKerDExact 1048575 2967407799 150:ℚ)-varsKerDUpperQ 1048575 ((2967407799:ℚ)-(419/80)*1048575) 149) / _ = _
  rw [sc_b2_30_src.1, show ((2967407799:ℚ)-(419/80)*1048575)=(((47390654199:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 47390654199 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 47390654199 16=637066163839635901931099 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_30_qR : B6402ProfileSecant.vquotLbQ 2967407799 1 1000 150 (839/160) = (25906151687725859092429/18014381329612800000000) := by
  change ((varsKerDExact 1048575 2967407799 150:ℚ)-varsKerDUpperQ 1048575 ((2967407799:ℚ)-(839/160)*1048575) 149) / _ = _
  rw [sc_b2_30_src.1, show ((2967407799:ℚ)-(839/160)*1048575)=(((94781098683:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 94781098683 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 94781098683 32=2548253079227901154027571 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_30 : Ticket := ⟨⟨2967407799,5498466,1000,150,0,0,1,31300443,(419/80),(839/160)⟩,120,3634891599,3466,982056600,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_30_valid : soundScalarTicket 27000 sc_b2_30=true := by decide +kernel
private theorem sc_b2_30_slope : B6402EndpointBudget.slope sc_b2_30.plan=(11039869005511/107374182400000) := by
  change (B6402ProfileSecant.vquotLbQ 2967407799 1 1000 150 (839/160)-B6402ProfileSecant.vquotLbQ 2967407799 1 1000 150 (419/80))/(_-_)=_
  rw [sc_b2_30_qR,sc_b2_30_qL]; decide +kernel
private def sc_b2_30w : Weights := [(0,(946604498761/1000000)),(1,(473302249381/1000000)),(2,(1/1000000)),(4,(709953374071/1000000)),(5,(23665112469/100000)),(6,(22496775987521/500000)),(8,(166419711637650798017/53687091200000))]
private def sc_b2_30r : Row := ⟨[(0,(4269306404667/100000)),(1,(2226012486283/50000)),(2,(44993551975041/1000000)),(3,(8822590331467/200000)),(22,(-172772260836289306817/53687091200000))],(126710516695868729235335815369/4503595332403200000000)⟩
private theorem sc_b2_30c0 : weightedCost sc_b2_30.plan sc_b2_30.d 0 31299693 5=42693064046670 := by
  change ((rankKerD 1240 150:ℚ)-rankKerD 1240 149)*(31299693+1)+5*(rankKerD 1240 149:ℚ)-1*((localMoment 1240 150:ℚ)-localMoment 1240 149)=_
  rw [sc_b2_30_l0.1,sc_b2_30_l1.1,sc_b2_30_l0.2,sc_b2_30_l1.2]; decide +kernel
private theorem sc_b2_30c1 : weightedCost sc_b2_30.plan sc_b2_30.d 1 31299693 5=44520249725660 := by
  change ((rankKerD 1120 150:ℚ)-rankKerD 1119 149)*(31299693+1)+5*(rankKerD 1119 149:ℚ)-1*((localMoment 1120 150:ℚ)-localMoment 1119 149)=_
  rw [sc_b2_30_l2.1,sc_b2_30_l3.1,sc_b2_30_l2.2,sc_b2_30_l3.2]; decide +kernel
private theorem sc_b2_30c2 : weightedCost sc_b2_30.plan sc_b2_30.d 2 31299693 5=44993551975041 := by
  change ((rankKerD 1000 150:ℚ)-rankKerD 998 149)*(31299693+1)+5*(rankKerD 998 149:ℚ)-1*((localMoment 1000 150:ℚ)-localMoment 998 149)=_
  rw [sc_b2_30_l4.1,sc_b2_30_l5.1,sc_b2_30_l4.2,sc_b2_30_l5.2]; decide +kernel
private theorem sc_b2_30c3 : weightedCost sc_b2_30.plan sc_b2_30.d 3 31299693 5=44112951657335 := by
  change ((rankKerD 880 150:ℚ)-rankKerD 877 149)*(31299693+1)+5*(rankKerD 877 149:ℚ)-1*((localMoment 880 150:ℚ)-localMoment 877 149)=_
  rw [sc_b2_30_l6.1,sc_b2_30_l7.1,sc_b2_30_l6.2,sc_b2_30_l7.2]; decide +kernel
private theorem sc_b2_30T : (sc_b2_30.plan.cap:ℚ)-sc_b2_30.plan.s*5=31299693 := by decide +kernel
private theorem sc_b2_30bound : B6402EndpointBudget.rhs sc_b2_30.plan 5=(126710516695868729235335815369/4503595332403200000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_30T]
  change (B6402ProfileSecant.vquotLbQ 2967407799 1 1000 150 (419/80)-B6402EndpointBudget.slope sc_b2_30.plan*(419/80))*(31299693+1)+
    (5*(varsKerDExact 1048575 2961909333 149:ℚ)-1*((gMoment 1048575 2967407799 150:ℚ)-gMoment 1048575 2961909333 149))/_=_
  rw [sc_b2_30_qL,sc_b2_30_slope,sc_b2_30_cof.1,sc_b2_30_src.2,sc_b2_30_cof.2]; decide +kernel
private theorem sc_b2_30_val : target sc_b2_30.plan sc_b2_30.d 5=sc_b2_30r := by
  unfold target; dsimp only
  rw [sc_b2_30T,sc_b2_30bound,sc_b2_30_slope,sc_b2_30c0,sc_b2_30c1,sc_b2_30c2,sc_b2_30c3]; decide +kernel
private theorem sc_b2_30_prf : certifies 23 (slab2 (419/80) (839/160)) sc_b2_30w sc_b2_30r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_30 : Covers2 (419/80) (839/160) := leaf2 sc_b2_30 sc_b2_30_valid sc_b2_30w (BinaryRowFive.checked_as _ _ sc_b2_30_val sc_b2_30_prf)
private theorem sc_b2_31_src : varsKerDExact 1048575 3559945727 180=517217508989697 ∧ gMoment 1048575 3559945727 180=615531360777595434 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_cof : varsKerDExact 1048575 3554440708 179=512873942446365 ∧ gMoment 1048575 3554440708 179=609299089173014445 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l0 : rankKerD 1488 180=376654026 ∧ localMoment 1488 180=396523081193 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l1 : rankKerD 1488 179=374690124 ∧ localMoment 1488 179=394325427637 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l2 : rankKerD 1344 180=305364450 ∧ localMoment 1344 180=292200093305 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l3 : rankKerD 1343 179=303316194 ∧ localMoment 1343 179=289932411127 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l4 : rankKerD 1200 180=241560570 ∧ localMoment 1200 180=207998656265 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l5 : rankKerD 1198 179=239490239 ∧ localMoment 1198 179=205813255467 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l6 : rankKerD 1056 180=185242386 ∧ localMoment 1056 180=141762889625 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_l7 : rankKerD 1053 179=183212259 ∧ localMoment 1053 179=139779047907 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_31_qL : B6402ProfileSecant.vquotLbQ 3559945727 1 1200 180 (839/160) = (7458820747314959931517/5188141822928486400000) := by
  change ((varsKerDExact 1048575 3559945727 180:ℚ)-varsKerDUpperQ 1048575 ((3559945727:ℚ)-(839/160)*1048575) 179) / _ = _
  rw [sc_b2_31_src.1, show ((3559945727:ℚ)-(839/160)*1048575)=(((113742312379:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 179 (by decide) 113742312379 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 179 113742312379 32=4405566231276260788643215 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_31_qR : B6402ProfileSecant.vquotLbQ 3559945727 1 1200 180 (21/4) = (116596194091063320709/81064715983257600000) := by
  change ((varsKerDExact 1048575 3559945727 180:ℚ)-varsKerDUpperQ 1048575 ((3559945727:ℚ)-(21/4)*1048575) 179) / _ = _
  rw [sc_b2_31_src.1, show ((3559945727:ℚ)-(21/4)*1048575)=(((14217762833:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 179 (by decide) 14217762833 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 179 14217762833 4=68836711764120239463655 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_31 : Ticket := ⟨⟨3559945727,5505019,1200,180,0,0,1,26078059,(839/160),(21/4)⟩,144,4362105827,4160,1179647460,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_31_valid : soundScalarTicket 27000 sc_b2_31=true := by decide +kernel
private theorem sc_b2_31_slope : B6402EndpointBudget.slope sc_b2_31.plan=(26509584540071/257698037760000) := by
  change (B6402ProfileSecant.vquotLbQ 3559945727 1 1200 180 (21/4)-B6402ProfileSecant.vquotLbQ 3559945727 1 1200 180 (839/160))/(_-_)=_
  rw [sc_b2_31_qR,sc_b2_31_qL]; decide +kernel
private def sc_b2_31w : Weights := [(0,(9989869073/12500)),(1,(9989869073/25000)),(4,(29969607219/50000)),(5,(9989869073/50000)),(6,(53987364790357/1440000)),(8,(3327755027800730051/1288490188800))]
private def sc_b2_31r : Row := ⟨[(0,(6401582809423/180000)),(1,(6676493541469/180000)),(2,(53987364790357/1440000)),(3,(52938878818897/1440000)),(22,(-17282366939623946959/6442450944000))],(379744420148357624025896677/16212943196651520000)⟩
private theorem sc_b2_31c0 : weightedCost sc_b2_31.plan sc_b2_31.d 0 26077159 5=51212662475384 := by
  change ((rankKerD 1488 180:ℚ)-rankKerD 1488 179)*(26077159+1)+5*(rankKerD 1488 179:ℚ)-1*((localMoment 1488 180:ℚ)-localMoment 1488 179)=_
  rw [sc_b2_31_l0.1,sc_b2_31_l1.1,sc_b2_31_l0.2,sc_b2_31_l1.2]; decide +kernel
private theorem sc_b2_31c1 : weightedCost sc_b2_31.plan sc_b2_31.d 1 26077159 5=53411948331752 := by
  change ((rankKerD 1344 180:ℚ)-rankKerD 1343 179)*(26077159+1)+5*(rankKerD 1343 179:ℚ)-1*((localMoment 1344 180:ℚ)-localMoment 1343 179)=_
  rw [sc_b2_31_l2.1,sc_b2_31_l3.1,sc_b2_31_l2.2,sc_b2_31_l3.2]; decide +kernel
private theorem sc_b2_31c2 : weightedCost sc_b2_31.plan sc_b2_31.d 2 26077159 5=53987364790357 := by
  change ((rankKerD 1200 180:ℚ)-rankKerD 1198 179)*(26077159+1)+5*(rankKerD 1198 179:ℚ)-1*((localMoment 1200 180:ℚ)-localMoment 1198 179)=_
  rw [sc_b2_31_l4.1,sc_b2_31_l5.1,sc_b2_31_l4.2,sc_b2_31_l5.2]; decide +kernel
private theorem sc_b2_31c3 : weightedCost sc_b2_31.plan sc_b2_31.d 3 26077159 5=52938878818897 := by
  change ((rankKerD 1056 180:ℚ)-rankKerD 1053 179)*(26077159+1)+5*(rankKerD 1053 179:ℚ)-1*((localMoment 1056 180:ℚ)-localMoment 1053 179)=_
  rw [sc_b2_31_l6.1,sc_b2_31_l7.1,sc_b2_31_l6.2,sc_b2_31_l7.2]; decide +kernel
private theorem sc_b2_31T : (sc_b2_31.plan.cap:ℚ)-sc_b2_31.plan.s*5=26077159 := by decide +kernel
private theorem sc_b2_31bound : B6402EndpointBudget.rhs sc_b2_31.plan 5=(379744420148357624025896677/16212943196651520000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_31T]
  change (B6402ProfileSecant.vquotLbQ 3559945727 1 1200 180 (839/160)-B6402EndpointBudget.slope sc_b2_31.plan*(839/160))*(26077159+1)+
    (5*(varsKerDExact 1048575 3554440708 179:ℚ)-1*((gMoment 1048575 3559945727 180:ℚ)-gMoment 1048575 3554440708 179))/_=_
  rw [sc_b2_31_qL,sc_b2_31_slope,sc_b2_31_cof.1,sc_b2_31_src.2,sc_b2_31_cof.2]; decide +kernel
private theorem sc_b2_31_val : target sc_b2_31.plan sc_b2_31.d 5=sc_b2_31r := by
  unfold target; dsimp only
  rw [sc_b2_31T,sc_b2_31bound,sc_b2_31_slope,sc_b2_31c0,sc_b2_31c1,sc_b2_31c2,sc_b2_31c3]; decide +kernel
private theorem sc_b2_31_prf : certifies 23 (slab2 (839/160) (21/4)) sc_b2_31w sc_b2_31r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_31 : Covers2 (839/160) (21/4) := leaf2 sc_b2_31 sc_b2_31_valid sc_b2_31w (BinaryRowFive.checked_as _ _ sc_b2_31_val sc_b2_31_prf)
private theorem sc_b2_32_src : varsKerDExact 1048575 1779652409 90=64836888906705 ∧ gMoment 1048575 1779652409 90=38557572385660920 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_cof : varsKerDExact 1048575 1774144113 89=63751968242403 ∧ gMoment 1048575 1774144113 89=37780170769352310 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_32_qL : B6402ProfileSecant.vquotLbQ 1779652409 1 600 90 (21/4) = (145581561665523227501/101330894979072000000) := by
  change ((varsKerDExact 1048575 1779652409 90:ℚ)-varsKerDUpperQ 1048575 ((1779652409:ℚ)-(21/4)*1048575) 89) / _ = _
  rw [sc_b2_32_src.1, show ((1779652409:ℚ)-(21/4)*1048575)=(((7096589561:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 7096589561 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 7096589561 4=8556670058859045780499 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_32_qR : B6402ProfileSecant.vquotLbQ 1779652409 1 600 90 (1681/320) = (37277184116700465937781/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1779652409 90:ℚ)-varsKerDUpperQ 1048575 ((1779652409:ℚ)-(1681/320)*1048575) 89) / _ = _
  rw [sc_b2_32_src.1, show ((1779652409:ℚ)-(1681/320)*1048575)=(((113545223261:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113545223261 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113545223261 64=2190499230737589200110219 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_32 : Ticket := ⟨⟨1779652409,5508296,600,90,0,0,1,52187485,(21/4),(1681/320)⟩,66,2181027389,2079,590118660,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_32_valid : soundScalarTicket 27000 sc_b2_32=true := by decide +kernel
private theorem sc_b2_32_slope : B6402EndpointBudget.slope sc_b2_32.plan=(2639878033369/25769803776000) := by
  change (B6402ProfileSecant.vquotLbQ 1779652409 1 600 90 (1681/320)-B6402ProfileSecant.vquotLbQ 1779652409 1 600 90 (21/4))/(_-_)=_
  rw [sc_b2_32_qR,sc_b2_32_qL]; decide +kernel
private def sc_b2_32w : Weights := [(0,(3977629694567/1000000)),(1,(1988814847283/1000000)),(4,(119328890837/40000)),(5,(497203711821/500000)),(6,(2999094032197/40000)),(8,(156193225114987005451/32212254720000))]
private def sc_b2_32r : Row := ⟨[(0,(12386079404221/180000)),(1,(8758624314917/120000)),(2,(2999094032197/40000)),(3,(13460037621953/180000)),(22,(-34441852490759301071/6442450944000))],(1728495631120401860251110479/36847598174208000000)⟩
private theorem sc_b2_32c0 : weightedCost sc_b2_32.plan sc_b2_32.d 0 52187035 5=24772158808442 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52187035+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_32_l0.1,sc_b2_32_l1.1,sc_b2_32_l0.2,sc_b2_32_l1.2]; decide +kernel
private theorem sc_b2_32c1 : weightedCost sc_b2_32.plan sc_b2_32.d 1 52187035 5=26275872944751 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52187035+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_32_l2.1,sc_b2_32_l3.1,sc_b2_32_l2.2,sc_b2_32_l3.2]; decide +kernel
private theorem sc_b2_32c2 : weightedCost sc_b2_32.plan sc_b2_32.d 2 52187035 5=26991846289773 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52187035+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_32_l4.1,sc_b2_32_l5.1,sc_b2_32_l4.2,sc_b2_32_l5.2]; decide +kernel
private theorem sc_b2_32c3 : weightedCost sc_b2_32.plan sc_b2_32.d 3 52187035 5=26920075243906 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52187035+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_32_l6.1,sc_b2_32_l7.1,sc_b2_32_l6.2,sc_b2_32_l7.2]; decide +kernel
private theorem sc_b2_32T : (sc_b2_32.plan.cap:ℚ)-sc_b2_32.plan.s*5=52187035 := by decide +kernel
private theorem sc_b2_32bound : B6402EndpointBudget.rhs sc_b2_32.plan 5=(1728495631120401860251110479/36847598174208000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_32T]
  change (B6402ProfileSecant.vquotLbQ 1779652409 1 600 90 (21/4)-B6402EndpointBudget.slope sc_b2_32.plan*(21/4))*(52187035+1)+
    (5*(varsKerDExact 1048575 1774144113 89:ℚ)-1*((gMoment 1048575 1779652409 90:ℚ)-gMoment 1048575 1774144113 89))/_=_
  rw [sc_b2_32_qL,sc_b2_32_slope,sc_b2_32_cof.1,sc_b2_32_src.2,sc_b2_32_cof.2]; decide +kernel
private theorem sc_b2_32_val : target sc_b2_32.plan sc_b2_32.d 5=sc_b2_32r := by
  unfold target; dsimp only
  rw [sc_b2_32T,sc_b2_32bound,sc_b2_32_slope,sc_b2_32c0,sc_b2_32c1,sc_b2_32c2,sc_b2_32c3]; decide +kernel
private theorem sc_b2_32_prf : certifies 23 (slab2 (21/4) (1681/320)) sc_b2_32w sc_b2_32r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_32 : Covers2 (21/4) (1681/320) := leaf2 sc_b2_32 sc_b2_32_valid sc_b2_32w (BinaryRowFive.checked_as _ _ sc_b2_32_val sc_b2_32_prf)
private theorem sc_b2_33_src : varsKerDExact 1048575 1779436127 90=64820708958426 ∧ gMoment 1048575 1779436127 90=38543485045539978 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_cof : varsKerDExact 1048575 1773924554 89=63735778620843 ∧ gMoment 1048575 1773924554 89=37766127515892330 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_33_qL : B6402ProfileSecant.vquotLbQ 1779436127 1 600 90 (1681/320) = (7453866163512907837873/5188141822928486400000) := by
  change ((varsKerDExact 1048575 1779436127 90:ℚ)-varsKerDUpperQ 1048575 ((1779436127:ℚ)-(1681/320)*1048575) 89) / _ = _
  rw [sc_b2_33_src.1, show ((1779436127:ℚ)-(1681/320)*1048575)=(((113531381213:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113531381213 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113531381213 64=2189951145777235460196235 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_33_qR : B6402ProfileSecant.vquotLbQ 1779436127 1 600 90 (841/160) = (1863881704645660896289/1297035455732121600000) := by
  change ((varsKerDExact 1048575 1779436127 90:ℚ)-varsKerDUpperQ 1048575 ((1779436127:ℚ)-(841/160)*1048575) 89) / _ = _
  rw [sc_b2_33_src.1, show ((1779436127:ℚ)-(841/160)*1048575)=(((56765585749:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56765585749 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56765585749 32=547485710625471695364955 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_33 : Ticket := ⟨⟨1779436127,5511573,600,90,0,0,1,52162389,(1681/320),(841/160)⟩,66,2181106037,2080,590413590,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_33_valid : soundScalarTicket 27000 sc_b2_33=true := by decide +kernel
private theorem sc_b2_33_slope : B6402EndpointBudget.slope sc_b2_33.plan=(13197713323127/128849018880000) := by
  change (B6402ProfileSecant.vquotLbQ 1779436127 1 600 90 (841/160)-B6402ProfileSecant.vquotLbQ 1779436127 1 600 90 (1681/320))/(_-_)=_
  rw [sc_b2_33_qR,sc_b2_33_qL]; decide +kernel
private def sc_b2_33w : Weights := [(0,(3975716821677/1000000)),(1,(1987858410839/1000000)),(2,(1/1000000)),(4,(1490893808129/500000)),(5,(993929205419/1000000)),(6,(337235827962967/4500000)),(8,(156096247521988375667/32212254720000))]
private def sc_b2_33r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-34420916524907559319/6442450944000))],(6079793030115894334675908151/129703545573212160000)⟩
private theorem sc_b2_33c0 : weightedCost sc_b2_33.plan sc_b2_33.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_33_l0.1,sc_b2_33_l1.1,sc_b2_33_l0.2,sc_b2_33_l1.2]; decide +kernel
private theorem sc_b2_33c1 : weightedCost sc_b2_33.plan sc_b2_33.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_33_l2.1,sc_b2_33_l3.1,sc_b2_33_l2.2,sc_b2_33_l3.2]; decide +kernel
private theorem sc_b2_33c2 : weightedCost sc_b2_33.plan sc_b2_33.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_33_l4.1,sc_b2_33_l5.1,sc_b2_33_l4.2,sc_b2_33_l5.2]; decide +kernel
private theorem sc_b2_33c3 : weightedCost sc_b2_33.plan sc_b2_33.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_33_l6.1,sc_b2_33_l7.1,sc_b2_33_l6.2,sc_b2_33_l7.2]; decide +kernel
private theorem sc_b2_33T : (sc_b2_33.plan.cap:ℚ)-sc_b2_33.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_33bound : B6402EndpointBudget.rhs sc_b2_33.plan 5=(6079793030115894334675908151/129703545573212160000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_33T]
  change (B6402ProfileSecant.vquotLbQ 1779436127 1 600 90 (1681/320)-B6402EndpointBudget.slope sc_b2_33.plan*(1681/320))*(52161939+1)+
    (5*(varsKerDExact 1048575 1773924554 89:ℚ)-1*((gMoment 1048575 1779436127 90:ℚ)-gMoment 1048575 1773924554 89))/_=_
  rw [sc_b2_33_qL,sc_b2_33_slope,sc_b2_33_cof.1,sc_b2_33_src.2,sc_b2_33_cof.2]; decide +kernel
private theorem sc_b2_33_val : target sc_b2_33.plan sc_b2_33.d 5=sc_b2_33r := by
  unfold target; dsimp only
  rw [sc_b2_33T,sc_b2_33bound,sc_b2_33_slope,sc_b2_33c0,sc_b2_33c1,sc_b2_33c2,sc_b2_33c3]; decide +kernel
private theorem sc_b2_33_prf : certifies 23 (slab2 (1681/320) (841/160)) sc_b2_33w sc_b2_33r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_33 : Covers2 (1681/320) (841/160) := leaf2 sc_b2_33 sc_b2_33_valid sc_b2_33w (BinaryRowFive.checked_as _ _ sc_b2_33_val sc_b2_33_prf)
private theorem sc_b2_34_src : varsKerDExact 1048575 1779219845 90=64804538544927 ∧ gMoment 1048575 1779219845 90=38529413885940696 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_cof : varsKerDExact 1048575 1773704995 89=63719588998437 ∧ gMoment 1048575 1773704995 89=37752084261717480 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_34_qL : B6402ProfileSecant.vquotLbQ 1779219845 1 600 90 (841/160) = (9317509693289338195493/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1779219845 90:ℚ)-varsKerDUpperQ 1048575 ((1779219845:ℚ)-(841/160)*1048575) 89) / _ = _
  rw [sc_b2_34_src.1, show ((1779219845:ℚ)-(841/160)*1048575)=(((56758664725:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56758664725 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56758664725 32=547348706793596685177307 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_34_qR : B6402ProfileSecant.vquotLbQ 1779219845 1 600 90 (1683/320) = (37278340993528190557277/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1779219845 90:ℚ)-varsKerDUpperQ 1048575 ((1779219845:ℚ)-(1683/320)*1048575) 89) / _ = _
  rw [sc_b2_34_src.1, show ((1779219845:ℚ)-(1683/320)*1048575)=(((113517119735:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113517119735 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113517119735 64=2189386524954015902933923 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_34 : Ticket := ⟨⟨1779219845,5514850,600,90,0,0,1,52162389,(841/160),(1683/320)⟩,66,2181184685,2080,590708520,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_34_valid : soundScalarTicket 27000 sc_b2_34=true := by decide +kernel
private theorem sc_b2_34_slope : B6402EndpointBudget.slope sc_b2_34.plan=(13196036479409/128849018880000) := by
  change (B6402ProfileSecant.vquotLbQ 1779219845 1 600 90 (1683/320)-B6402ProfileSecant.vquotLbQ 1779219845 1 600 90 (841/160))/(_-_)=_
  rw [sc_b2_34_qR,sc_b2_34_qL]; decide +kernel
private def sc_b2_34w : Weights := [(0,(3975716821677/1000000)),(1,(1987858410839/1000000)),(2,(1/1000000)),(4,(1490893808129/500000)),(5,(993929205419/1000000)),(6,(337235827962967/4500000)),(8,(156074380666636452437/32212254720000))]
private def sc_b2_34r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-34416543153837174673/6442450944000))],(30391374438181423995451705817/648517727866060800000)⟩
private theorem sc_b2_34c0 : weightedCost sc_b2_34.plan sc_b2_34.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_34_l0.1,sc_b2_34_l1.1,sc_b2_34_l0.2,sc_b2_34_l1.2]; decide +kernel
private theorem sc_b2_34c1 : weightedCost sc_b2_34.plan sc_b2_34.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_34_l2.1,sc_b2_34_l3.1,sc_b2_34_l2.2,sc_b2_34_l3.2]; decide +kernel
private theorem sc_b2_34c2 : weightedCost sc_b2_34.plan sc_b2_34.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_34_l4.1,sc_b2_34_l5.1,sc_b2_34_l4.2,sc_b2_34_l5.2]; decide +kernel
private theorem sc_b2_34c3 : weightedCost sc_b2_34.plan sc_b2_34.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_34_l6.1,sc_b2_34_l7.1,sc_b2_34_l6.2,sc_b2_34_l7.2]; decide +kernel
private theorem sc_b2_34T : (sc_b2_34.plan.cap:ℚ)-sc_b2_34.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_34bound : B6402EndpointBudget.rhs sc_b2_34.plan 5=(30391374438181423995451705817/648517727866060800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_34T]
  change (B6402ProfileSecant.vquotLbQ 1779219845 1 600 90 (841/160)-B6402EndpointBudget.slope sc_b2_34.plan*(841/160))*(52161939+1)+
    (5*(varsKerDExact 1048575 1773704995 89:ℚ)-1*((gMoment 1048575 1779219845 90:ℚ)-gMoment 1048575 1773704995 89))/_=_
  rw [sc_b2_34_qL,sc_b2_34_slope,sc_b2_34_cof.1,sc_b2_34_src.2,sc_b2_34_cof.2]; decide +kernel
private theorem sc_b2_34_val : target sc_b2_34.plan sc_b2_34.d 5=sc_b2_34r := by
  unfold target; dsimp only
  rw [sc_b2_34T,sc_b2_34bound,sc_b2_34_slope,sc_b2_34c0,sc_b2_34c1,sc_b2_34c2,sc_b2_34c3]; decide +kernel
private theorem sc_b2_34_prf : certifies 23 (slab2 (841/160) (1683/320)) sc_b2_34w sc_b2_34r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_34 : Covers2 (841/160) (1683/320) := leaf2 sc_b2_34 sc_b2_34_valid sc_b2_34w (BinaryRowFive.checked_as _ _ sc_b2_34_val sc_b2_34_prf)
private theorem sc_b2_35_src : varsKerDExact 1048575 1779003629 90=64788373263795 ∧ gMoment 1048575 1779003629 90=38515347356007240 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_cof : varsKerDExact 1048575 1773485503 89=63703404316833 ∧ gMoment 1048575 1773485503 89=37738045293299460 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_35_qL : B6402ProfileSecant.vquotLbQ 1779003629 1 600 90 (1683/320) = (37270685188450715506781/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1779003629 90:ℚ)-varsKerDUpperQ 1048575 ((1779003629:ℚ)-(1683/320)*1048575) 89) / _ = _
  rw [sc_b2_35_src.1, show ((1779003629:ℚ)-(1683/320)*1048575)=(((113503281911:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113503281911 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113503281911 64=2188838746458456623245219 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_35_qR : B6402ProfileSecant.vquotLbQ 1779003629 1 600 90 (421/80) = (2329936647135052604141/1621294319665152000000) := by
  change ((varsKerDExact 1048575 1779003629 90:ℚ)-varsKerDUpperQ 1048575 ((1779003629:ℚ)-(421/80)*1048575) 89) / _ = _
  rw [sc_b2_35_src.1, show ((1779003629:ℚ)-(421/80)*1048575)=(((28375768049:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28375768049 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28375768049 16=136801902830796656067859 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_35 : Ticket := ⟨⟨1779003629,5518126,600,90,0,0,1,52162389,(1683/320),(421/80)⟩,66,2181263309,2080,591003360,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_35_valid : soundScalarTicket 27000 sc_b2_35=true := by decide +kernel
private theorem sc_b2_35_slope : B6402EndpointBudget.slope sc_b2_35.plan=(879624009317/8589934592000) := by
  change (B6402ProfileSecant.vquotLbQ 1779003629 1 600 90 (421/80)-B6402ProfileSecant.vquotLbQ 1779003629 1 600 90 (1683/320))/(_-_)=_
  rw [sc_b2_35_qR,sc_b2_35_qL]; decide +kernel
private def sc_b2_35w : Weights := [(0,(3975716821677/1000000)),(1,(1987858410839/1000000)),(2,(1/1000000)),(4,(1490893808129/500000)),(5,(993929205419/1000000)),(6,(337235827962967/4500000)),(8,(52017506794841186749/10737418240000))]
private def sc_b2_35r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-2294144739827639749/429496729600))],(15191852764725220037080441333/324258863933030400000)⟩
private theorem sc_b2_35c0 : weightedCost sc_b2_35.plan sc_b2_35.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_35_l0.1,sc_b2_35_l1.1,sc_b2_35_l0.2,sc_b2_35_l1.2]; decide +kernel
private theorem sc_b2_35c1 : weightedCost sc_b2_35.plan sc_b2_35.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_35_l2.1,sc_b2_35_l3.1,sc_b2_35_l2.2,sc_b2_35_l3.2]; decide +kernel
private theorem sc_b2_35c2 : weightedCost sc_b2_35.plan sc_b2_35.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_35_l4.1,sc_b2_35_l5.1,sc_b2_35_l4.2,sc_b2_35_l5.2]; decide +kernel
private theorem sc_b2_35c3 : weightedCost sc_b2_35.plan sc_b2_35.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_35_l6.1,sc_b2_35_l7.1,sc_b2_35_l6.2,sc_b2_35_l7.2]; decide +kernel
private theorem sc_b2_35T : (sc_b2_35.plan.cap:ℚ)-sc_b2_35.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_35bound : B6402EndpointBudget.rhs sc_b2_35.plan 5=(15191852764725220037080441333/324258863933030400000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_35T]
  change (B6402ProfileSecant.vquotLbQ 1779003629 1 600 90 (1683/320)-B6402EndpointBudget.slope sc_b2_35.plan*(1683/320))*(52161939+1)+
    (5*(varsKerDExact 1048575 1773485503 89:ℚ)-1*((gMoment 1048575 1779003629 90:ℚ)-gMoment 1048575 1773485503 89))/_=_
  rw [sc_b2_35_qL,sc_b2_35_slope,sc_b2_35_cof.1,sc_b2_35_src.2,sc_b2_35_cof.2]; decide +kernel
private theorem sc_b2_35_val : target sc_b2_35.plan sc_b2_35.d 5=sc_b2_35r := by
  unfold target; dsimp only
  rw [sc_b2_35T,sc_b2_35bound,sc_b2_35_slope,sc_b2_35c0,sc_b2_35c1,sc_b2_35c2,sc_b2_35c3]; decide +kernel
private theorem sc_b2_35_prf : certifies 23 (slab2 (1683/320) (421/80)) sc_b2_35w sc_b2_35r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_35 : Covers2 (1683/320) (421/80) := leaf2 sc_b2_35 sc_b2_35_valid sc_b2_35w (BinaryRowFive.checked_as _ _ sc_b2_35_val sc_b2_35_prf)
private theorem sc_b2_36_src : varsKerDExact 1048575 1778787347 90=64772203048206 ∧ gMoment 1048575 1778787347 90=38501276532261228 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_cof : varsKerDExact 1048575 1773265944 89=63687214695273 ∧ gMoment 1048575 1773265944 89=37724002039839480 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_36_qL : B6402ProfileSecant.vquotLbQ 1778787347 1 600 90 (421/80) = (465890732371984346761/324258863933030400000) := by
  change ((varsKerDExact 1048575 1778787347 90:ℚ)-varsKerDUpperQ 1048575 ((1778787347:ℚ)-(421/80)*1048575) 89) / _ = _
  rw [sc_b2_36_src.1, show ((1778787347:ℚ)-(421/80)*1048575)=(((28372307537:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28372307537 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28372307537 16=136767660575626376275795 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_36_qR : B6402ProfileSecant.vquotLbQ 1778787347 1 600 90 (337/64) = (7455911740098206587849/5188141822928486400000) := by
  change ((varsKerDExact 1048575 1778787347 90:ℚ)-varsKerDUpperQ 1048575 ((1778787347:ℚ)-(337/64)*1048575) 89) / _ = _
  rw [sc_b2_36_src.1, show ((1778787347:ℚ)-(337/64)*1048575)=(((113489020433:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113489020433 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113489020433 64=2188274269099289735214355 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_36 : Ticket := ⟨⟨1778787347,5521403,600,90,0,0,1,52162389,(421/80),(337/64)⟩,66,2181341957,2080,591298290,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_36_valid : soundScalarTicket 27000 sc_b2_36=true := by decide +kernel
private theorem sc_b2_36_slope : B6402EndpointBudget.slope sc_b2_36.plan=(4397561098679/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1778787347 1 600 90 (337/64)-B6402ProfileSecant.vquotLbQ 1778787347 1 600 90 (421/80))/(_-_)=_
  rw [sc_b2_36_qR,sc_b2_36_qL]; decide +kernel
private def sc_b2_36w : Weights := [(0,(3975716821677/1000000)),(1,(1987858410839/1000000)),(2,(1/1000000)),(4,(1490893808129/500000)),(5,(993929205419/1000000)),(6,(337235827962967/4500000)),(8,(52010217843057212339/10737418240000))]
private def sc_b2_36r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-11469265908781403863/2147483648000))],(607518897080136180293561371/12970354557321216000)⟩
private theorem sc_b2_36c0 : weightedCost sc_b2_36.plan sc_b2_36.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_36_l0.1,sc_b2_36_l1.1,sc_b2_36_l0.2,sc_b2_36_l1.2]; decide +kernel
private theorem sc_b2_36c1 : weightedCost sc_b2_36.plan sc_b2_36.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_36_l2.1,sc_b2_36_l3.1,sc_b2_36_l2.2,sc_b2_36_l3.2]; decide +kernel
private theorem sc_b2_36c2 : weightedCost sc_b2_36.plan sc_b2_36.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_36_l4.1,sc_b2_36_l5.1,sc_b2_36_l4.2,sc_b2_36_l5.2]; decide +kernel
private theorem sc_b2_36c3 : weightedCost sc_b2_36.plan sc_b2_36.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_36_l6.1,sc_b2_36_l7.1,sc_b2_36_l6.2,sc_b2_36_l7.2]; decide +kernel
private theorem sc_b2_36T : (sc_b2_36.plan.cap:ℚ)-sc_b2_36.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_36bound : B6402EndpointBudget.rhs sc_b2_36.plan 5=(607518897080136180293561371/12970354557321216000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_36T]
  change (B6402ProfileSecant.vquotLbQ 1778787347 1 600 90 (421/80)-B6402EndpointBudget.slope sc_b2_36.plan*(421/80))*(52161939+1)+
    (5*(varsKerDExact 1048575 1773265944 89:ℚ)-1*((gMoment 1048575 1778787347 90:ℚ)-gMoment 1048575 1773265944 89))/_=_
  rw [sc_b2_36_qL,sc_b2_36_slope,sc_b2_36_cof.1,sc_b2_36_src.2,sc_b2_36_cof.2]; decide +kernel
private theorem sc_b2_36_val : target sc_b2_36.plan sc_b2_36.d 5=sc_b2_36r := by
  unfold target; dsimp only
  rw [sc_b2_36T,sc_b2_36bound,sc_b2_36_slope,sc_b2_36c0,sc_b2_36c1,sc_b2_36c2,sc_b2_36c3]; decide +kernel
private theorem sc_b2_36_prf : certifies 23 (slab2 (421/80) (337/64)) sc_b2_36w sc_b2_36r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_36 : Covers2 (421/80) (337/64) := leaf2 sc_b2_36 sc_b2_36_valid sc_b2_36w (BinaryRowFive.checked_as _ _ sc_b2_36_val sc_b2_36_prf)
private theorem sc_b2_37_src : varsKerDExact 1048575 1778571065 90=64756032832617 ∧ gMoment 1048575 1778571065 90=38487205708515216 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_cof : varsKerDExact 1048575 1773046385 89=63671029298097 ∧ gMoment 1048575 1773046385 89=37709965930528560 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_37_qL : B6402ProfileSecant.vquotLbQ 1778571065 1 600 90 (337/64) = (37271761303235239850477/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1778571065 90:ℚ)-varsKerDUpperQ 1048575 ((1778571065:ℚ)-(337/64)*1048575) 89) / _ = _
  rw [sc_b2_37_src.1, show ((1778571065:ℚ)-(337/64)*1048575)=(((113475178385:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113475178385 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113475178385 64=2187726462649418957704723 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_37_qR : B6402ProfileSecant.vquotLbQ 1778571065 1 600 90 (843/160) = (9320015089747421021933/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1778571065 90:ℚ)-varsKerDUpperQ 1048575 ((1778571065:ℚ)-(843/160)*1048575) 89) / _ = _
  rw [sc_b2_37_src.1, show ((1778571065:ℚ)-(843/160)*1048575)=(((56737484335:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56737484335 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56737484335 32=546929540898416128366867 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_37 : Ticket := ⟨⟨1778571065,5524680,600,90,0,0,1,52162389,(337/64),(843/160)⟩,66,2181420605,2080,591593220,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_37_valid : soundScalarTicket 27000 sc_b2_37=true := by decide +kernel
private theorem sc_b2_37_slope : B6402EndpointBudget.slope sc_b2_37.plan=(4397002150773/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1778571065 1 600 90 (843/160)-B6402ProfileSecant.vquotLbQ 1778571065 1 600 90 (337/64))/(_-_)=_
  rw [sc_b2_37_qR,sc_b2_37_qL]; decide +kernel
private def sc_b2_37w : Weights := [(0,(3975716821677/1000000)),(1,(1987858410839/1000000)),(2,(1/1000000)),(4,(1490893808129/500000)),(5,(993929205419/1000000)),(6,(337235827962967/4500000)),(8,(52002928891273237929/10737418240000))]
private def sc_b2_37r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-11467808118424608981/2147483648000))],(30368094755841946915722302957/648517727866060800000)⟩
private theorem sc_b2_37c0 : weightedCost sc_b2_37.plan sc_b2_37.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_37_l0.1,sc_b2_37_l1.1,sc_b2_37_l0.2,sc_b2_37_l1.2]; decide +kernel
private theorem sc_b2_37c1 : weightedCost sc_b2_37.plan sc_b2_37.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_37_l2.1,sc_b2_37_l3.1,sc_b2_37_l2.2,sc_b2_37_l3.2]; decide +kernel
private theorem sc_b2_37c2 : weightedCost sc_b2_37.plan sc_b2_37.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_37_l4.1,sc_b2_37_l5.1,sc_b2_37_l4.2,sc_b2_37_l5.2]; decide +kernel
private theorem sc_b2_37c3 : weightedCost sc_b2_37.plan sc_b2_37.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_37_l6.1,sc_b2_37_l7.1,sc_b2_37_l6.2,sc_b2_37_l7.2]; decide +kernel
private theorem sc_b2_37T : (sc_b2_37.plan.cap:ℚ)-sc_b2_37.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_37bound : B6402EndpointBudget.rhs sc_b2_37.plan 5=(30368094755841946915722302957/648517727866060800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_37T]
  change (B6402ProfileSecant.vquotLbQ 1778571065 1 600 90 (337/64)-B6402EndpointBudget.slope sc_b2_37.plan*(337/64))*(52161939+1)+
    (5*(varsKerDExact 1048575 1773046385 89:ℚ)-1*((gMoment 1048575 1778571065 90:ℚ)-gMoment 1048575 1773046385 89))/_=_
  rw [sc_b2_37_qL,sc_b2_37_slope,sc_b2_37_cof.1,sc_b2_37_src.2,sc_b2_37_cof.2]; decide +kernel
private theorem sc_b2_37_val : target sc_b2_37.plan sc_b2_37.d 5=sc_b2_37r := by
  unfold target; dsimp only
  rw [sc_b2_37T,sc_b2_37bound,sc_b2_37_slope,sc_b2_37c0,sc_b2_37c1,sc_b2_37c2,sc_b2_37c3]; decide +kernel
private theorem sc_b2_37_prf : certifies 23 (slab2 (337/64) (843/160)) sc_b2_37w sc_b2_37r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_37 : Covers2 (337/64) (843/160) := leaf2 sc_b2_37 sc_b2_37_valid sc_b2_37w (BinaryRowFive.checked_as _ _ sc_b2_37_val sc_b2_37_prf)
private theorem sc_b2_38_src : varsKerDExact 1048575 1778354783 90=64739863907886 ∧ gMoment 1048575 1778354783 90=38473137074064372 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_cof : varsKerDExact 1048575 1772826826 89=63654849556692 ∧ gMoment 1048575 1772826826 89=37695939384410685 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_38_qL : B6402ProfileSecant.vquotLbQ 1778354783 1 600 90 (843/160) = (9318059420595260810093/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1778354783 90:ℚ)-varsKerDUpperQ 1048575 ((1778354783:ℚ)-(843/160)*1048575) 89) / _ = _
  rw [sc_b2_38_src.1, show ((1778354783:ℚ)-(843/160)*1048575)=(((56730563311:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56730563311 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56730563311 32=546792606694161858780307 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_38_qR : B6402ProfileSecant.vquotLbQ 1778354783 1 600 90 (1687/320) = (37280535683157646516517/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1778354783 90:ℚ)-varsKerDUpperQ 1048575 ((1778354783:ℚ)-(1687/320)*1048575) 89) / _ = _
  rw [sc_b2_38_src.1, show ((1778354783:ℚ)-(1687/320)*1048575)=(((113460916907:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113460916907 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113460916907 64=2187162128775870831845083 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_38 : Ticket := ⟨⟨1778354783,5527957,600,90,0,0,1,52162389,(843/160),(1687/320)⟩,66,2181499253,2080,591888150,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_38_valid : soundScalarTicket 27000 sc_b2_38=true := by decide +kernel
private theorem sc_b2_38_slope : B6402EndpointBudget.slope sc_b2_38.plan=(4396443202867/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1778354783 1 600 90 (1687/320)-B6402ProfileSecant.vquotLbQ 1778354783 1 600 90 (843/160))/(_-_)=_
  rw [sc_b2_38_qR,sc_b2_38_qL]; decide +kernel
private def sc_b2_38w : Weights := [(6,(26978866237037/360000)),(8,(11466350328067814099/2147483648000))]
private def sc_b2_38r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-11466350328067814099/2147483648000))],(30360213074275609097787583967/648517727866060800000)⟩
private theorem sc_b2_38c0 : weightedCost sc_b2_38.plan sc_b2_38.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_38_l0.1,sc_b2_38_l1.1,sc_b2_38_l0.2,sc_b2_38_l1.2]; decide +kernel
private theorem sc_b2_38c1 : weightedCost sc_b2_38.plan sc_b2_38.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_38_l2.1,sc_b2_38_l3.1,sc_b2_38_l2.2,sc_b2_38_l3.2]; decide +kernel
private theorem sc_b2_38c2 : weightedCost sc_b2_38.plan sc_b2_38.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_38_l4.1,sc_b2_38_l5.1,sc_b2_38_l4.2,sc_b2_38_l5.2]; decide +kernel
private theorem sc_b2_38c3 : weightedCost sc_b2_38.plan sc_b2_38.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_38_l6.1,sc_b2_38_l7.1,sc_b2_38_l6.2,sc_b2_38_l7.2]; decide +kernel
private theorem sc_b2_38T : (sc_b2_38.plan.cap:ℚ)-sc_b2_38.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_38bound : B6402EndpointBudget.rhs sc_b2_38.plan 5=(30360213074275609097787583967/648517727866060800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_38T]
  change (B6402ProfileSecant.vquotLbQ 1778354783 1 600 90 (843/160)-B6402EndpointBudget.slope sc_b2_38.plan*(843/160))*(52161939+1)+
    (5*(varsKerDExact 1048575 1772826826 89:ℚ)-1*((gMoment 1048575 1778354783 90:ℚ)-gMoment 1048575 1772826826 89))/_=_
  rw [sc_b2_38_qL,sc_b2_38_slope,sc_b2_38_cof.1,sc_b2_38_src.2,sc_b2_38_cof.2]; decide +kernel
private theorem sc_b2_38_val : target sc_b2_38.plan sc_b2_38.d 5=sc_b2_38r := by
  unfold target; dsimp only
  rw [sc_b2_38T,sc_b2_38bound,sc_b2_38_slope,sc_b2_38c0,sc_b2_38c1,sc_b2_38c2,sc_b2_38c3]; decide +kernel
private theorem sc_b2_38_prf : certifies 23 (slab2 (843/160) (1687/320)) sc_b2_38w sc_b2_38r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_38 : Covers2 (843/160) (1687/320) := leaf2 sc_b2_38 sc_b2_38_valid sc_b2_38w (BinaryRowFive.checked_as _ _ sc_b2_38_val sc_b2_38_prf)
private theorem sc_b2_39_src : varsKerDExact 1048575 1778138501 90=64723703533128 ∧ gMoment 1048575 1778138501 90=38459082940367736 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_cof : varsKerDExact 1048575 1772607267 89=63638669814441 ∧ gMoment 1048575 1772607267 89=37681912837577940 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_39_qL : B6402ProfileSecant.vquotLbQ 1778138501 1 600 90 (1687/320) = (7454587429650094890913/5188141822928486400000) := by
  change ((varsKerDExact 1048575 1778138501 90:ℚ)-varsKerDUpperQ 1048575 ((1778138501:ℚ)-(1687/320)*1048575) 89) / _ = _
  rw [sc_b2_39_src.1, show ((1778138501:ℚ)-(1687/320)*1048575)=(((113447074859:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113447074859 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113447074859 64=2186614461591707452662235 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_39_qR : B6402ProfileSecant.vquotLbQ 1778138501 1 600 90 (211/40) = (23300771308780772981/16212943196651520000) := by
  change ((varsKerDExact 1048575 1778138501 90:ℚ)-varsKerDUpperQ 1048575 ((1778138501:ℚ)-(211/40)*1048575) 89) / _ = _
  rw [sc_b2_39_src.1, show ((1778138501:ℚ)-(211/40)*1048575)=(((14180858143:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14180858143 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14180858143 8=34165721322592323286675 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_39 : Ticket := ⟨⟨1778138501,5531234,600,90,0,0,1,52162389,(1687/320),(211/40)⟩,66,2181577901,2080,592183080,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_39_valid : soundScalarTicket 27000 sc_b2_39=true := by decide +kernel
private theorem sc_b2_39_slope : B6402EndpointBudget.slope sc_b2_39.plan=(4395884254961/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1778138501 1 600 90 (211/40)-B6402ProfileSecant.vquotLbQ 1778138501 1 600 90 (1687/320))/(_-_)=_
  rw [sc_b2_39_qR,sc_b2_39_qL]; decide +kernel
private def sc_b2_39w : Weights := [(6,(26978866237037/360000)),(8,(11464892537711019217/2147483648000))]
private def sc_b2_39r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-11464892537711019217/2147483648000))],(1517631252382223564755329499/32425886393303040000)⟩
private theorem sc_b2_39c0 : weightedCost sc_b2_39.plan sc_b2_39.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_39_l0.1,sc_b2_39_l1.1,sc_b2_39_l0.2,sc_b2_39_l1.2]; decide +kernel
private theorem sc_b2_39c1 : weightedCost sc_b2_39.plan sc_b2_39.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_39_l2.1,sc_b2_39_l3.1,sc_b2_39_l2.2,sc_b2_39_l3.2]; decide +kernel
private theorem sc_b2_39c2 : weightedCost sc_b2_39.plan sc_b2_39.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_39_l4.1,sc_b2_39_l5.1,sc_b2_39_l4.2,sc_b2_39_l5.2]; decide +kernel
private theorem sc_b2_39c3 : weightedCost sc_b2_39.plan sc_b2_39.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_39_l6.1,sc_b2_39_l7.1,sc_b2_39_l6.2,sc_b2_39_l7.2]; decide +kernel
private theorem sc_b2_39T : (sc_b2_39.plan.cap:ℚ)-sc_b2_39.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_39bound : B6402EndpointBudget.rhs sc_b2_39.plan 5=(1517631252382223564755329499/32425886393303040000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_39T]
  change (B6402ProfileSecant.vquotLbQ 1778138501 1 600 90 (1687/320)-B6402EndpointBudget.slope sc_b2_39.plan*(1687/320))*(52161939+1)+
    (5*(varsKerDExact 1048575 1772607267 89:ℚ)-1*((gMoment 1048575 1778138501 90:ℚ)-gMoment 1048575 1772607267 89))/_=_
  rw [sc_b2_39_qL,sc_b2_39_slope,sc_b2_39_cof.1,sc_b2_39_src.2,sc_b2_39_cof.2]; decide +kernel
private theorem sc_b2_39_val : target sc_b2_39.plan sc_b2_39.d 5=sc_b2_39r := by
  unfold target; dsimp only
  rw [sc_b2_39T,sc_b2_39bound,sc_b2_39_slope,sc_b2_39c0,sc_b2_39c1,sc_b2_39c2,sc_b2_39c3]; decide +kernel
private theorem sc_b2_39_prf : certifies 23 (slab2 (1687/320) (211/40)) sc_b2_39w sc_b2_39r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_39 : Covers2 (1687/320) (211/40) := leaf2 sc_b2_39 sc_b2_39_valid sc_b2_39w (BinaryRowFive.checked_as _ _ sc_b2_39_val sc_b2_39_prf)
private theorem sc_b2_40_src : varsKerDExact 1048575 1777922285 90=64707548089824 ∧ gMoment 1048575 1777922285 90=38445033095390568 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_cof : varsKerDExact 1048575 1772387775 89=63622495009977 ∧ gMoment 1048575 1772387775 89=37667890571403660 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_40_qL : B6402ProfileSecant.vquotLbQ 1777922285 1 600 90 (211/40) = (582399504324177407213/405323579916288000000) := by
  change ((varsKerDExact 1048575 1777922285 90:ℚ)-varsKerDUpperQ 1048575 ((1777922285:ℚ)-(211/40)*1048575) 89) / _ = _
  rw [sc_b2_40_src.1, show ((1777922285:ℚ)-(211/40)*1048575)=(((14179128415:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14179128415 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14179128415 8=34157167721678869402387 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_40_qR : B6402ProfileSecant.vquotLbQ 1777922285 1 600 90 (1689/320) = (37281864167885404760837/25940709114642432000000) := by
  change ((varsKerDExact 1048575 1777922285 90:ℚ)-varsKerDUpperQ 1048575 ((1777922285:ℚ)-(1689/320)*1048575) 89) / _ = _
  rw [sc_b2_40_src.1, show ((1777922285:ℚ)-(1689/320)*1048575)=(((113432817605:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 113432817605 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 113432817605 64=2186050438296309591053563 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_40 : Ticket := ⟨⟨1777922285,5534510,600,90,0,0,1,52162389,(211/40),(1689/320)⟩,66,2181656525,2080,592477920,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_40_valid : soundScalarTicket 27000 sc_b2_40=true := by decide +kernel
private theorem sc_b2_40_slope : B6402EndpointBudget.slope sc_b2_40.plan=(13185976425229/128849018880000) := by
  change (B6402ProfileSecant.vquotLbQ 1777922285 1 600 90 (1689/320)-B6402ProfileSecant.vquotLbQ 1777922285 1 600 90 (211/40))/(_-_)=_
  rw [sc_b2_40_qR,sc_b2_40_qL]; decide +kernel
private def sc_b2_40w : Weights := [(6,(26978866237037/360000)),(8,(34390305556710479213/6442450944000))]
private def sc_b2_40r : Row := ⟨[(0,(12380123107033/180000)),(1,(1750882480609/24000)),(2,(26978866237037/360000)),(3,(2690712969817/36000)),(22,(-34390305556710479213/6442450944000))],(7586237489797033402333232873/162129431966515200000)⟩
private theorem sc_b2_40c0 : weightedCost sc_b2_40.plan sc_b2_40.d 0 52161939 5=24760246214066 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52161939+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_40_l0.1,sc_b2_40_l1.1,sc_b2_40_l0.2,sc_b2_40_l1.2]; decide +kernel
private theorem sc_b2_40c1 : weightedCost sc_b2_40.plan sc_b2_40.d 1 52161939 5=26263237209135 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52161939+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_40_l2.1,sc_b2_40_l3.1,sc_b2_40_l2.2,sc_b2_40_l3.2]; decide +kernel
private theorem sc_b2_40c2 : weightedCost sc_b2_40.plan sc_b2_40.d 2 52161939 5=26978866237037 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52161939+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_40_l4.1,sc_b2_40_l5.1,sc_b2_40_l4.2,sc_b2_40_l5.2]; decide +kernel
private theorem sc_b2_40c3 : weightedCost sc_b2_40.plan sc_b2_40.d 3 52161939 5=26907129698170 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52161939+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_40_l6.1,sc_b2_40_l7.1,sc_b2_40_l6.2,sc_b2_40_l7.2]; decide +kernel
private theorem sc_b2_40T : (sc_b2_40.plan.cap:ℚ)-sc_b2_40.plan.s*5=52161939 := by decide +kernel
private theorem sc_b2_40bound : B6402EndpointBudget.rhs sc_b2_40.plan 5=(7586237489797033402333232873/162129431966515200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_40T]
  change (B6402ProfileSecant.vquotLbQ 1777922285 1 600 90 (211/40)-B6402EndpointBudget.slope sc_b2_40.plan*(211/40))*(52161939+1)+
    (5*(varsKerDExact 1048575 1772387775 89:ℚ)-1*((gMoment 1048575 1777922285 90:ℚ)-gMoment 1048575 1772387775 89))/_=_
  rw [sc_b2_40_qL,sc_b2_40_slope,sc_b2_40_cof.1,sc_b2_40_src.2,sc_b2_40_cof.2]; decide +kernel
private theorem sc_b2_40_val : target sc_b2_40.plan sc_b2_40.d 5=sc_b2_40r := by
  unfold target; dsimp only
  rw [sc_b2_40T,sc_b2_40bound,sc_b2_40_slope,sc_b2_40c0,sc_b2_40c1,sc_b2_40c2,sc_b2_40c3]; decide +kernel
private theorem sc_b2_40_prf : certifies 23 (slab2 (211/40) (1689/320)) sc_b2_40w sc_b2_40r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_40 : Covers2 (211/40) (1689/320) := leaf2 sc_b2_40 sc_b2_40_valid sc_b2_40w (BinaryRowFive.checked_as _ _ sc_b2_40_val sc_b2_40_prf)
private theorem sc_b2_41_src : varsKerDExact 1048575 1185137335 60=19229561812593 ∧ gMoment 1048575 1185137335 60=7612504034935580 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_cof : varsKerDExact 1048575 1179599548 59=18747703245663 ∧ gMoment 1048575 1179599548 59=7382690980646531 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_41_qL : B6402ProfileSecant.vquotLbQ 1185137335 1 400 60 (1689/320) = (16552598897459103880417/11529204050952192000000) := by
  change ((varsKerDExact 1048575 1185137335 60:ℚ)-varsKerDUpperQ 1048575 ((1185137335:ℚ)-(1689/320)*1048575) 59) / _ = _
  rw [sc_b2_41_src.1, show ((1185137335:ℚ)-(1689/320)*1048575)=(((75494580805:ℤ):ℚ)/((64:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 75494580805 64 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 75494580805 64=644169483800238748740383 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_41_qR : B6402ProfileSecant.vquotLbQ 1185137335 1 400 60 (169/32) = (4139067674567654549593/2882301012738048000000) := by
  change ((varsKerDExact 1048575 1185137335 60:ℚ)-varsKerDUpperQ 1048575 ((1185137335:ℚ)-(169/32)*1048575) 59) / _ = _
  rw [sc_b2_41_src.1, show ((1185137335:ℚ)-(169/32)*1048575)=(((37747185545:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37747185545 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37747185545 32=161041452999856808605607 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_41 : Ticket := ⟨⟨1185137335,5537787,400,60,0,0,1,78234178,(1689/320),(169/32)⟩,44,1454490115,1387,395181900,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_41_valid : soundScalarTicket 27000 sc_b2_41=true := by decide +kernel
private theorem sc_b2_41_slope : B6402EndpointBudget.slope sc_b2_41.plan=(17508527341937/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 1185137335 1 400 60 (169/32)-B6402ProfileSecant.vquotLbQ 1185137335 1 400 60 (1689/320))/(_-_)=_
  rw [sc_b2_41_qR,sc_b2_41_qL]; decide +kernel
private def sc_b2_41w : Weights := [(6,(8985572926683/80000)),(8,(1369760009537290883623/171798691840000))]
private def sc_b2_41r : Row := ⟨[(0,(8258441154101/80000)),(1,(8753418726293/80000)),(2,(8985572926683/80000)),(3,(447745160933/4000)),(22,(-1369760009537290883623/171798691840000))],(404894260271245366063883726269/5764602025476096000000)⟩
private theorem sc_b2_41c0 : weightedCost sc_b2_41.plan sc_b2_41.d 0 78233878 5=16516882308202 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78233878+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_41_l0.1,sc_b2_41_l1.1,sc_b2_41_l0.2,sc_b2_41_l1.2]; decide +kernel
private theorem sc_b2_41c1 : weightedCost sc_b2_41.plan sc_b2_41.d 1 78233878 5=17506837452586 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78233878+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_41_l2.1,sc_b2_41_l3.1,sc_b2_41_l2.2,sc_b2_41_l3.2]; decide +kernel
private theorem sc_b2_41c2 : weightedCost sc_b2_41.plan sc_b2_41.d 2 78233878 5=17971145853366 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78233878+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_41_l4.1,sc_b2_41_l5.1,sc_b2_41_l4.2,sc_b2_41_l5.2]; decide +kernel
private theorem sc_b2_41c3 : weightedCost sc_b2_41.plan sc_b2_41.d 3 78233878 5=17909806437320 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78233878+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_41_l6.1,sc_b2_41_l7.1,sc_b2_41_l6.2,sc_b2_41_l7.2]; decide +kernel
private theorem sc_b2_41T : (sc_b2_41.plan.cap:ℚ)-sc_b2_41.plan.s*5=78233878 := by decide +kernel
private theorem sc_b2_41bound : B6402EndpointBudget.rhs sc_b2_41.plan 5=(404894260271245366063883726269/5764602025476096000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_41T]
  change (B6402ProfileSecant.vquotLbQ 1185137335 1 400 60 (1689/320)-B6402EndpointBudget.slope sc_b2_41.plan*(1689/320))*(78233878+1)+
    (5*(varsKerDExact 1048575 1179599548 59:ℚ)-1*((gMoment 1048575 1185137335 60:ℚ)-gMoment 1048575 1179599548 59))/_=_
  rw [sc_b2_41_qL,sc_b2_41_slope,sc_b2_41_cof.1,sc_b2_41_src.2,sc_b2_41_cof.2]; decide +kernel
private theorem sc_b2_41_val : target sc_b2_41.plan sc_b2_41.d 5=sc_b2_41r := by
  unfold target; dsimp only
  rw [sc_b2_41T,sc_b2_41bound,sc_b2_41_slope,sc_b2_41c0,sc_b2_41c1,sc_b2_41c2,sc_b2_41c3]; decide +kernel
private theorem sc_b2_41_prf : certifies 23 (slab2 (1689/320) (169/32)) sc_b2_41w sc_b2_41r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_41 : Covers2 (1689/320) (169/32) := leaf2 sc_b2_41 sc_b2_41_valid sc_b2_41w (BinaryRowFive.checked_as _ _ sc_b2_41_val sc_b2_41_prf)
private theorem sc_b2_42_src : varsKerDExact 1048575 2962122399 150=298576852737400 ∧ gMoment 1048575 2962122399 150=295656510168804850 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_cof : varsKerDExact 1048575 2956578058 149=295560698740585 ∧ gMoment 1048575 2956578058 149=292053535339736565 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l0 : rankKerD 1220 150=210933785 ∧ localMoment 1220 150=182224588335 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l1 : rankKerD 1220 149=209615990 ∧ localMoment 1220 149=181013289515 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l2 : rankKerD 1110 150=173589830 ∧ localMoment 1110 150=137252247955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l3 : rankKerD 1109 149=172191230 ∧ localMoment 1109 149=135971699710 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l4 : rankKerD 1000 150=139887975 ∧ localMoment 1000 150=100365369575 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l5 : rankKerD 998 149=138450449 ∧ localMoment 998 149=99101175327 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l6 : rankKerD 890 150=109828220 ∧ localMoment 890 150=70762691195 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_l7 : rankKerD 887 149=108393647 ∧ localMoment 887 149=69583873028 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_42_qL : B6402ProfileSecant.vquotLbQ 2962122399 1 1000 150 (169/32) = (25896895508256020409829/18014381329612800000000) := by
  change ((varsKerDExact 1048575 2962122399 150:ℚ)-varsKerDUpperQ 1048575 ((2962122399:ℚ)-(169/32)*1048575) 149) / _ = _
  rw [sc_b2_42_src.1, show ((2962122399:ℚ)-(169/32)*1048575)=(((94610707593:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 94610707593 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 94610707593 32=2538856294249648506950171 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_42_qR : B6402ProfileSecant.vquotLbQ 2962122399 1 1000 150 (423/80) = (6477112560981219350701/4503595332403200000000) := by
  change ((varsKerDExact 1048575 2962122399 150:ℚ)-varsKerDUpperQ 1048575 ((2962122399:ℚ)-(423/80)*1048575) 149) / _ = _
  rw [sc_b2_42_src.1, show ((2962122399:ℚ)-(423/80)*1048575)=(((47305248939:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 47305248939 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 47305248939 16=634711184878494912489299 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_42 : Ticket := ⟨⟨2962122399,5544341,1000,150,0,0,1,31282390,(169/32),(423/80)⟩,110,3636487449,3468,988937850,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_42_valid : soundScalarTicket 27000 sc_b2_42=true := by decide +kernel
private theorem sc_b2_42_slope : B6402EndpointBudget.slope sc_b2_42.plan=(11019465149233/107374182400000) := by
  change (B6402ProfileSecant.vquotLbQ 2962122399 1 1000 150 (423/80)-B6402ProfileSecant.vquotLbQ 2962122399 1 1000 150 (169/32))/(_-_)=_
  rw [sc_b2_42_qR,sc_b2_42_qL]; decide +kernel
private def sc_b2_42w : Weights := [(6,(44967600318163/1000000)),(8,(344706952810318131353/107374182400000))]
private def sc_b2_42r : Row := ⟨[(0,(1648905075309/40000)),(1,(8750016702101/200000)),(2,(44967600318163/1000000)),(3,(44875160724361/1000000)),(22,(-344706952810318131353/107374182400000))],(252326479808508575333200163257/9007190664806400000000)⟩
private theorem sc_b2_42c0 : weightedCost sc_b2_42.plan sc_b2_42.d 0 31281640 5=41222626882725 := by
  change ((rankKerD 1220 150:ℚ)-rankKerD 1220 149)*(31281640+1)+5*(rankKerD 1220 149:ℚ)-1*((localMoment 1220 150:ℚ)-localMoment 1220 149)=_
  rw [sc_b2_42_l0.1,sc_b2_42_l1.1,sc_b2_42_l0.2,sc_b2_42_l1.2]; decide +kernel
private theorem sc_b2_42c1 : weightedCost sc_b2_42.plan sc_b2_42.d 1 31281640 5=43750083510505 := by
  change ((rankKerD 1110 150:ℚ)-rankKerD 1109 149)*(31281640+1)+5*(rankKerD 1109 149:ℚ)-1*((localMoment 1110 150:ℚ)-localMoment 1109 149)=_
  rw [sc_b2_42_l2.1,sc_b2_42_l3.1,sc_b2_42_l2.2,sc_b2_42_l3.2]; decide +kernel
private theorem sc_b2_42c2 : weightedCost sc_b2_42.plan sc_b2_42.d 2 31281640 5=44967600318163 := by
  change ((rankKerD 1000 150:ℚ)-rankKerD 998 149)*(31281640+1)+5*(rankKerD 998 149:ℚ)-1*((localMoment 1000 150:ℚ)-localMoment 998 149)=_
  rw [sc_b2_42_l4.1,sc_b2_42_l5.1,sc_b2_42_l4.2,sc_b2_42_l5.2]; decide +kernel
private theorem sc_b2_42c3 : weightedCost sc_b2_42.plan sc_b2_42.d 3 31281640 5=44875160724361 := by
  change ((rankKerD 890 150:ℚ)-rankKerD 887 149)*(31281640+1)+5*(rankKerD 887 149:ℚ)-1*((localMoment 890 150:ℚ)-localMoment 887 149)=_
  rw [sc_b2_42_l6.1,sc_b2_42_l7.1,sc_b2_42_l6.2,sc_b2_42_l7.2]; decide +kernel
private theorem sc_b2_42T : (sc_b2_42.plan.cap:ℚ)-sc_b2_42.plan.s*5=31281640 := by decide +kernel
private theorem sc_b2_42bound : B6402EndpointBudget.rhs sc_b2_42.plan 5=(252326479808508575333200163257/9007190664806400000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_42T]
  change (B6402ProfileSecant.vquotLbQ 2962122399 1 1000 150 (169/32)-B6402EndpointBudget.slope sc_b2_42.plan*(169/32))*(31281640+1)+
    (5*(varsKerDExact 1048575 2956578058 149:ℚ)-1*((gMoment 1048575 2962122399 150:ℚ)-gMoment 1048575 2956578058 149))/_=_
  rw [sc_b2_42_qL,sc_b2_42_slope,sc_b2_42_cof.1,sc_b2_42_src.2,sc_b2_42_cof.2]; decide +kernel
private theorem sc_b2_42_val : target sc_b2_42.plan sc_b2_42.d 5=sc_b2_42r := by
  unfold target; dsimp only
  rw [sc_b2_42T,sc_b2_42bound,sc_b2_42_slope,sc_b2_42c0,sc_b2_42c1,sc_b2_42c2,sc_b2_42c3]; decide +kernel
private theorem sc_b2_42_prf : certifies 23 (slab2 (169/32) (423/80)) sc_b2_42w sc_b2_42r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_42 : Covers2 (169/32) (423/80) := leaf2 sc_b2_42 sc_b2_42_valid sc_b2_42w (BinaryRowFive.checked_as _ _ sc_b2_42_val sc_b2_42_prf)
private theorem sc_b2_43_src : varsKerDExact 1048575 2369121255 120=152942837116005 ∧ gMoment 1048575 2369121255 120=121113977532926130 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_cof : varsKerDExact 1048575 2363570361 119=151012906952012 ∧ gMoment 1048575 2363570361 119=119270455336540064 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_43_qL : B6402ProfileSecant.vquotLbQ 2369121255 1 800 120 (423/80) = (4142614634239689952457/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2369121255 120:ℚ)-varsKerDUpperQ 1048575 ((2369121255:ℚ)-(423/80)*1048575) 119) / _ = _
  rw [sc_b2_43_src.1, show ((2369121255:ℚ)-(423/80)*1048575)=(((37817230635:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37817230635 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37817230635 16=324299313924178113055543 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_43_qR : B6402ProfileSecant.vquotLbQ 2369121255 1 800 120 (847/160) = (16577842801053063957593/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2369121255 120:ℚ)-varsKerDUpperQ 1048575 ((2369121255:ℚ)-(847/160)*1048575) 119) / _ = _
  rw [sc_b2_43_src.1, show ((2369121255:ℚ)-(847/160)*1048575)=(((75634251555:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75634251555 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75634251555 32=1297189871432618148074407 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_43 : Ticket := ⟨⟨2369121255,5550894,800,120,0,0,1,39110037,(423/80),(847/160)⟩,88,2909399655,2774,791936640,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_43_valid : soundScalarTicket 27000 sc_b2_43=true := by decide +kernel
private theorem sc_b2_43_slope : B6402EndpointBudget.slope sc_b2_43.plan=(35210948641271/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2369121255 1 800 120 (847/160)-B6402ProfileSecant.vquotLbQ 2369121255 1 800 120 (423/80))/(_-_)=_
  rw [sc_b2_43_qR,sc_b2_43_qL]; decide +kernel
private def sc_b2_43w : Weights := [(6,(7194677874759/128000)),(8,(688540206403486207849/171798691840000))]
private def sc_b2_43r : Row := ⟨[(0,(2061971433381/40000)),(1,(8751699823133/160000)),(2,(7194677874759/128000)),(3,(35891304672207/640000)),(22,(-688540206403486207849/171798691840000))],(100932973182650402897434065761/2882301012738048000000)⟩
private theorem sc_b2_43c0 : weightedCost sc_b2_43.plan sc_b2_43.d 0 39109437 5=32991542934096 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39109437+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_43_l0.1,sc_b2_43_l1.1,sc_b2_43_l0.2,sc_b2_43_l1.2]; decide +kernel
private theorem sc_b2_43c1 : weightedCost sc_b2_43.plan sc_b2_43.d 1 39109437 5=35006799292532 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39109437+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_43_l2.1,sc_b2_43_l3.1,sc_b2_43_l2.2,sc_b2_43_l3.2]; decide +kernel
private theorem sc_b2_43c2 : weightedCost sc_b2_43.plan sc_b2_43.d 2 39109437 5=35973389373795 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39109437+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_43_l4.1,sc_b2_43_l5.1,sc_b2_43_l4.2,sc_b2_43_l5.2]; decide +kernel
private theorem sc_b2_43c3 : weightedCost sc_b2_43.plan sc_b2_43.d 3 39109437 5=35891304672207 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39109437+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_43_l6.1,sc_b2_43_l7.1,sc_b2_43_l6.2,sc_b2_43_l7.2]; decide +kernel
private theorem sc_b2_43T : (sc_b2_43.plan.cap:ℚ)-sc_b2_43.plan.s*5=39109437 := by decide +kernel
private theorem sc_b2_43bound : B6402EndpointBudget.rhs sc_b2_43.plan 5=(100932973182650402897434065761/2882301012738048000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_43T]
  change (B6402ProfileSecant.vquotLbQ 2369121255 1 800 120 (423/80)-B6402EndpointBudget.slope sc_b2_43.plan*(423/80))*(39109437+1)+
    (5*(varsKerDExact 1048575 2363570361 119:ℚ)-1*((gMoment 1048575 2369121255 120:ℚ)-gMoment 1048575 2363570361 119))/_=_
  rw [sc_b2_43_qL,sc_b2_43_slope,sc_b2_43_cof.1,sc_b2_43_src.2,sc_b2_43_cof.2]; decide +kernel
private theorem sc_b2_43_val : target sc_b2_43.plan sc_b2_43.d 5=sc_b2_43r := by
  unfold target; dsimp only
  rw [sc_b2_43T,sc_b2_43bound,sc_b2_43_slope,sc_b2_43c0,sc_b2_43c1,sc_b2_43c2,sc_b2_43c3]; decide +kernel
private theorem sc_b2_43_prf : certifies 23 (slab2 (423/80) (847/160)) sc_b2_43w sc_b2_43r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_43 : Covers2 (423/80) (847/160) := leaf2 sc_b2_43 sc_b2_43_valid sc_b2_43w (BinaryRowFive.checked_as _ _ sc_b2_43_val sc_b2_43_prf)
private theorem sc_b2_44_src : varsKerDExact 1048575 2368544503 120=152866391168785 ∧ gMoment 1048575 2368544503 120=121025381447543030 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_cof : varsKerDExact 1048575 2362987055 119=150936409343639 ∧ gMoment 1048575 2362987055 119=119182029852243694 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_44_qL : B6402ProfileSecant.vquotLbQ 2368544503 1 800 120 (847/160) = (16570950927740961675353/11529204050952192000000) := by
  change ((varsKerDExact 1048575 2368544503 120:ℚ)-varsKerDUpperQ 1048575 ((2368544503:ℚ)-(847/160)*1048575) 119) / _ = _
  rw [sc_b2_44_src.1, show ((2368544503:ℚ)-(847/160)*1048575)=(((75615795491:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 75615795491 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 75615795491 32=1296540098245732165748647 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_44_qR : B6402ProfileSecant.vquotLbQ 2368544503 1 800 120 (53/10) = (64759114534012534673/45035953324032000000) := by
  change ((varsKerDExact 1048575 2368544503 120:ℚ)-varsKerDUpperQ 1048575 ((2368544503:ℚ)-(53/10)*1048575) 119) / _ = _
  rw [sc_b2_44_src.1, show ((2368544503:ℚ)-(53/10)*1048575)=(((4725974111:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 4725974111 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 4725974111 2=5064580921299866869327 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_44 : Ticket := ⟨⟨2368544503,5557448,800,120,0,0,1,39110037,(847/160),(53/10)⟩,88,2909609383,2774,792723120,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_44_valid : soundScalarTicket 27000 sc_b2_44=true := by decide +kernel
private theorem sc_b2_44_slope : B6402EndpointBudget.slope sc_b2_44.plan=(35202026398909/343597383680000) := by
  change (B6402ProfileSecant.vquotLbQ 2368544503 1 800 120 (53/10)-B6402ProfileSecant.vquotLbQ 2368544503 1 800 120 (847/160))/(_-_)=_
  rw [sc_b2_44_qR,sc_b2_44_qL]; decide +kernel
private def sc_b2_44w : Weights := [(6,(7194677874759/128000)),(8,(688365734461247401571/171798691840000))]
private def sc_b2_44r : Row := ⟨[(0,(2061971433381/40000)),(1,(8751699823133/160000)),(2,(7194677874759/128000)),(3,(35891304672207/640000)),(22,(-688365734461247401571/171798691840000))],(12610135501060243202347286947/360287626592256000000)⟩
private theorem sc_b2_44c0 : weightedCost sc_b2_44.plan sc_b2_44.d 0 39109437 5=32991542934096 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39109437+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_44_l0.1,sc_b2_44_l1.1,sc_b2_44_l0.2,sc_b2_44_l1.2]; decide +kernel
private theorem sc_b2_44c1 : weightedCost sc_b2_44.plan sc_b2_44.d 1 39109437 5=35006799292532 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39109437+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_44_l2.1,sc_b2_44_l3.1,sc_b2_44_l2.2,sc_b2_44_l3.2]; decide +kernel
private theorem sc_b2_44c2 : weightedCost sc_b2_44.plan sc_b2_44.d 2 39109437 5=35973389373795 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39109437+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_44_l4.1,sc_b2_44_l5.1,sc_b2_44_l4.2,sc_b2_44_l5.2]; decide +kernel
private theorem sc_b2_44c3 : weightedCost sc_b2_44.plan sc_b2_44.d 3 39109437 5=35891304672207 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39109437+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_44_l6.1,sc_b2_44_l7.1,sc_b2_44_l6.2,sc_b2_44_l7.2]; decide +kernel
private theorem sc_b2_44T : (sc_b2_44.plan.cap:ℚ)-sc_b2_44.plan.s*5=39109437 := by decide +kernel
private theorem sc_b2_44bound : B6402EndpointBudget.rhs sc_b2_44.plan 5=(12610135501060243202347286947/360287626592256000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_44T]
  change (B6402ProfileSecant.vquotLbQ 2368544503 1 800 120 (847/160)-B6402EndpointBudget.slope sc_b2_44.plan*(847/160))*(39109437+1)+
    (5*(varsKerDExact 1048575 2362987055 119:ℚ)-1*((gMoment 1048575 2368544503 120:ℚ)-gMoment 1048575 2362987055 119))/_=_
  rw [sc_b2_44_qL,sc_b2_44_slope,sc_b2_44_cof.1,sc_b2_44_src.2,sc_b2_44_cof.2]; decide +kernel
private theorem sc_b2_44_val : target sc_b2_44.plan sc_b2_44.d 5=sc_b2_44r := by
  unfold target; dsimp only
  rw [sc_b2_44T,sc_b2_44bound,sc_b2_44_slope,sc_b2_44c0,sc_b2_44c1,sc_b2_44c2,sc_b2_44c3]; decide +kernel
private theorem sc_b2_44_prf : certifies 23 (slab2 (847/160) (53/10)) sc_b2_44w sc_b2_44r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_44 : Covers2 (847/160) (53/10) := leaf2 sc_b2_44 sc_b2_44_valid sc_b2_44w (BinaryRowFive.checked_as _ _ sc_b2_44_val sc_b2_44_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b2_30

section Sec_sc_b2_45
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers2 slab2 target
private theorem sc_b2_45_src : varsKerDExact 1048575 1775975813 90=64562184906594 ∧ gMoment 1048575 1775975813 90=38318677729270554 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_cof : varsKerDExact 1048575 1770411811 89=63476985435460 ∧ gMoment 1048575 1770411811 89=37541830253142580 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_45_qL : B6402ProfileSecant.vquotLbQ 1775975813 1 600 90 (53/10) = (36396824701825303013/25332723744768000000) := by
  change ((varsKerDExact 1048575 1775975813 90:ℚ)-varsKerDUpperQ 1048575 ((1775975813:ℚ)-(53/10)*1048575) 89) / _ = _
  rw [sc_b2_45_src.1, show ((1775975813:ℚ)-(53/10)*1048575)=(((3540836731:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 3540836731 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 3540836731 2=2129948552527992410587 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_45_qR : B6402ProfileSecant.vquotLbQ 1775975813 1 600 90 (849/160) = (9321730325930827388213/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1775975813 90:ℚ)-varsKerDUpperQ 1048575 ((1775975813:ℚ)-(849/160)*1048575) 89) / _ = _
  rw [sc_b2_45_src.1, show ((1775975813:ℚ)-(849/160)*1048575)=(((56653177981:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56653177981 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56653177981 32=545262686244902507293387 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_45 : Ticket := ⟨⟨1775975813,5564002,600,90,0,0,1,52137317,(53/10),(849/160)⟩,66,2182364333,2081,595132200,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_45_valid : soundScalarTicket 27000 sc_b2_45=true := by decide +kernel
private theorem sc_b2_45_slope : B6402EndpointBudget.slope sc_b2_45.plan=(2195149641471/21474836480000) := by
  change (B6402ProfileSecant.vquotLbQ 1775975813 1 600 90 (849/160)-B6402ProfileSecant.vquotLbQ 1775975813 1 600 90 (53/10))/(_-_)=_
  rw [sc_b2_45_qR,sc_b2_45_qL]; decide +kernel
private def sc_b2_45w : Weights := [(6,(5393179719497/72000)),(8,(28612056774405213207/5368709120000))]
private def sc_b2_45r : Row := ⟨[(0,(12374172506017/180000)),(1,(8750204519141/120000)),(2,(5393179719497/72000)),(3,(13447098266309/180000)),(22,(-28612056774405213207/5368709120000))],(1576074683799412332258902117/33776964993024000000)⟩
private theorem sc_b2_45c0 : weightedCost sc_b2_45.plan sc_b2_45.d 0 52136867 5=24748345012034 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52136867+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_45_l0.1,sc_b2_45_l1.1,sc_b2_45_l0.2,sc_b2_45_l1.2]; decide +kernel
private theorem sc_b2_45c1 : weightedCost sc_b2_45.plan sc_b2_45.d 1 52136867 5=26250613557423 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52136867+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_45_l2.1,sc_b2_45_l3.1,sc_b2_45_l2.2,sc_b2_45_l3.2]; decide +kernel
private theorem sc_b2_45c2 : weightedCost sc_b2_45.plan sc_b2_45.d 2 52136867 5=26965898597485 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52136867+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_45_l4.1,sc_b2_45_l5.1,sc_b2_45_l4.2,sc_b2_45_l5.2]; decide +kernel
private theorem sc_b2_45c3 : weightedCost sc_b2_45.plan sc_b2_45.d 3 52136867 5=26894196532618 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52136867+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_45_l6.1,sc_b2_45_l7.1,sc_b2_45_l6.2,sc_b2_45_l7.2]; decide +kernel
private theorem sc_b2_45T : (sc_b2_45.plan.cap:ℚ)-sc_b2_45.plan.s*5=52136867 := by decide +kernel
private theorem sc_b2_45bound : B6402EndpointBudget.rhs sc_b2_45.plan 5=(1576074683799412332258902117/33776964993024000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_45T]
  change (B6402ProfileSecant.vquotLbQ 1775975813 1 600 90 (53/10)-B6402EndpointBudget.slope sc_b2_45.plan*(53/10))*(52136867+1)+
    (5*(varsKerDExact 1048575 1770411811 89:ℚ)-1*((gMoment 1048575 1775975813 90:ℚ)-gMoment 1048575 1770411811 89))/_=_
  rw [sc_b2_45_qL,sc_b2_45_slope,sc_b2_45_cof.1,sc_b2_45_src.2,sc_b2_45_cof.2]; decide +kernel
private theorem sc_b2_45_val : target sc_b2_45.plan sc_b2_45.d 5=sc_b2_45r := by
  unfold target; dsimp only
  rw [sc_b2_45T,sc_b2_45bound,sc_b2_45_slope,sc_b2_45c0,sc_b2_45c1,sc_b2_45c2,sc_b2_45c3]; decide +kernel
private theorem sc_b2_45_prf : certifies 23 (slab2 (53/10) (849/160)) sc_b2_45w sc_b2_45r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_45 : Covers2 (53/10) (849/160) := leaf2 sc_b2_45 sc_b2_45_valid sc_b2_45w (BinaryRowFive.checked_as _ _ sc_b2_45_val sc_b2_45_prf)
private theorem sc_b2_46_src : varsKerDExact 1048575 1775543315 90=64529908229601 ∧ gMoment 1048575 1775543315 90=38290640075030046 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_cof : varsKerDExact 1048575 1769972760 89=63444671154510 ∧ gMoment 1048575 1769972760 89=37513849466866530 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_46_qL : B6402ProfileSecant.vquotLbQ 1775543315 1 600 90 (849/160) = (9317867815177369787573/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1775543315 90:ℚ)-varsKerDUpperQ 1048575 ((1775543315:ℚ)-(849/160)*1048575) 89) / _ = _
  rw [sc_b2_46_src.1, show ((1775543315:ℚ)-(849/160)*1048575)=(((56639338045:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56639338045 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56639338045 32=544989294475849521578827 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_46_qR : B6402ProfileSecant.vquotLbQ 1775543315 1 600 90 (85/16) = (2330502490655410828997/1621294319665152000000) := by
  change ((varsKerDExact 1048575 1775543315 90:ℚ)-varsKerDUpperQ 1048575 ((1775543315:ℚ)-(85/16)*1048575) 89) / _ = _
  rw [sc_b2_46_src.1, show ((1775543315:ℚ)-(85/16)*1048575)=(((28319564165:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28319564165 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28319564165 16=136246288082101312012603 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_46 : Ticket := ⟨⟨1775543315,5570555,600,90,0,0,1,52137317,(849/160),(85/16)⟩,66,2182521605,2081,595721970,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_46_valid : soundScalarTicket 27000 sc_b2_46=true := by decide +kernel
private theorem sc_b2_46_slope : B6402EndpointBudget.slope sc_b2_46.plan=(6583772332727/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1775543315 1 600 90 (85/16)-B6402ProfileSecant.vquotLbQ 1775543315 1 600 90 (849/160))/(_-_)=_
  rw [sc_b2_46_qR,sc_b2_46_qL]; decide +kernel
private def sc_b2_46w : Weights := [(6,(5393179719497/72000)),(8,(28604772421119973253/5368709120000))]
private def sc_b2_46r : Row := ⟨[(0,(12374172506017/180000)),(1,(8750204519141/120000)),(2,(5393179719497/72000)),(3,(13447098266309/180000)),(22,(-28604772421119973253/5368709120000))],(12602152079549304252072714841/270215719944192000000)⟩
private theorem sc_b2_46c0 : weightedCost sc_b2_46.plan sc_b2_46.d 0 52136867 5=24748345012034 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52136867+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_46_l0.1,sc_b2_46_l1.1,sc_b2_46_l0.2,sc_b2_46_l1.2]; decide +kernel
private theorem sc_b2_46c1 : weightedCost sc_b2_46.plan sc_b2_46.d 1 52136867 5=26250613557423 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52136867+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_46_l2.1,sc_b2_46_l3.1,sc_b2_46_l2.2,sc_b2_46_l3.2]; decide +kernel
private theorem sc_b2_46c2 : weightedCost sc_b2_46.plan sc_b2_46.d 2 52136867 5=26965898597485 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52136867+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_46_l4.1,sc_b2_46_l5.1,sc_b2_46_l4.2,sc_b2_46_l5.2]; decide +kernel
private theorem sc_b2_46c3 : weightedCost sc_b2_46.plan sc_b2_46.d 3 52136867 5=26894196532618 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52136867+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_46_l6.1,sc_b2_46_l7.1,sc_b2_46_l6.2,sc_b2_46_l7.2]; decide +kernel
private theorem sc_b2_46T : (sc_b2_46.plan.cap:ℚ)-sc_b2_46.plan.s*5=52136867 := by decide +kernel
private theorem sc_b2_46bound : B6402EndpointBudget.rhs sc_b2_46.plan 5=(12602152079549304252072714841/270215719944192000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_46T]
  change (B6402ProfileSecant.vquotLbQ 1775543315 1 600 90 (849/160)-B6402EndpointBudget.slope sc_b2_46.plan*(849/160))*(52136867+1)+
    (5*(varsKerDExact 1048575 1769972760 89:ℚ)-1*((gMoment 1048575 1775543315 90:ℚ)-gMoment 1048575 1769972760 89))/_=_
  rw [sc_b2_46_qL,sc_b2_46_slope,sc_b2_46_cof.1,sc_b2_46_src.2,sc_b2_46_cof.2]; decide +kernel
private theorem sc_b2_46_val : target sc_b2_46.plan sc_b2_46.d 5=sc_b2_46r := by
  unfold target; dsimp only
  rw [sc_b2_46T,sc_b2_46bound,sc_b2_46_slope,sc_b2_46c0,sc_b2_46c1,sc_b2_46c2,sc_b2_46c3]; decide +kernel
private theorem sc_b2_46_prf : certifies 23 (slab2 (849/160) (85/16)) sc_b2_46w sc_b2_46r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_46 : Covers2 (849/160) (85/16) := leaf2 sc_b2_46 sc_b2_46_valid sc_b2_46w (BinaryRowFive.checked_as _ _ sc_b2_46_val sc_b2_46_prf)
private theorem sc_b2_47_src : varsKerDExact 1048575 1775110751 90=64497632327637 ∧ gMoment 1048575 1775110751 90=38262607793154732 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_cof : varsKerDExact 1048575 1769533642 89=63412370512666 ∧ gMoment 1048575 1769533642 89=37485895757736378 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_47_qL : B6402ProfileSecant.vquotLbQ 1775110751 1 600 90 (85/16) = (465906310089122779969/324258863933030400000) := by
  change ((varsKerDExact 1048575 1775110751 90:ℚ)-varsKerDUpperQ 1048575 ((1775110751:ℚ)-(85/16)*1048575) 89) / _ = _
  rw [sc_b2_47_src.1, show ((1775110751:ℚ)-(85/16)*1048575)=(((28312643141:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28312643141 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28312643141 16=136177947116720015079355 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_47_qR : B6402ProfileSecant.vquotLbQ 1775110751 1 600 90 (851/160) = (1864453458849777633337/1297035455732121600000) := by
  change ((varsKerDExact 1048575 1775110751 90:ℚ)-varsKerDUpperQ 1048575 ((1775110751:ℚ)-(851/160)*1048575) 89) / _ = _
  rw [sc_b2_47_src.1, show ((1775110751:ℚ)-(851/160)*1048575)=(((56625076567:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56625076567 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56625076567 32=544707647374413627750115 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_47 : Ticket := ⟨⟨1775110751,5577109,600,90,0,0,1,52137317,(85/16),(851/160)⟩,66,2182678901,2081,596311830,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_47_valid : soundScalarTicket 27000 sc_b2_47=true := by decide +kernel
private theorem sc_b2_47_slope : B6402EndpointBudget.slope sc_b2_47.plan=(6582095489009/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1775110751 1 600 90 (851/160)-B6402ProfileSecant.vquotLbQ 1775110751 1 600 90 (85/16))/(_-_)=_
  rw [sc_b2_47_qR,sc_b2_47_qL]; decide +kernel
private def sc_b2_47w : Weights := [(6,(5393179719497/72000)),(8,(28597486972821473651/5368709120000))]
private def sc_b2_47r : Row := ⟨[(0,(12374172506017/180000)),(1,(8750204519141/120000)),(2,(5393179719497/72000)),(3,(13447098266309/180000)),(22,(-28597486972821473651/5368709120000))],(839710874513811020814139109/18014381329612800000)⟩
private theorem sc_b2_47c0 : weightedCost sc_b2_47.plan sc_b2_47.d 0 52136867 5=24748345012034 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52136867+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_47_l0.1,sc_b2_47_l1.1,sc_b2_47_l0.2,sc_b2_47_l1.2]; decide +kernel
private theorem sc_b2_47c1 : weightedCost sc_b2_47.plan sc_b2_47.d 1 52136867 5=26250613557423 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52136867+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_47_l2.1,sc_b2_47_l3.1,sc_b2_47_l2.2,sc_b2_47_l3.2]; decide +kernel
private theorem sc_b2_47c2 : weightedCost sc_b2_47.plan sc_b2_47.d 2 52136867 5=26965898597485 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52136867+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_47_l4.1,sc_b2_47_l5.1,sc_b2_47_l4.2,sc_b2_47_l5.2]; decide +kernel
private theorem sc_b2_47c3 : weightedCost sc_b2_47.plan sc_b2_47.d 3 52136867 5=26894196532618 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52136867+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_47_l6.1,sc_b2_47_l7.1,sc_b2_47_l6.2,sc_b2_47_l7.2]; decide +kernel
private theorem sc_b2_47T : (sc_b2_47.plan.cap:ℚ)-sc_b2_47.plan.s*5=52136867 := by decide +kernel
private theorem sc_b2_47bound : B6402EndpointBudget.rhs sc_b2_47.plan 5=(839710874513811020814139109/18014381329612800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_47T]
  change (B6402ProfileSecant.vquotLbQ 1775110751 1 600 90 (85/16)-B6402EndpointBudget.slope sc_b2_47.plan*(85/16))*(52136867+1)+
    (5*(varsKerDExact 1048575 1769533642 89:ℚ)-1*((gMoment 1048575 1775110751 90:ℚ)-gMoment 1048575 1769533642 89))/_=_
  rw [sc_b2_47_qL,sc_b2_47_slope,sc_b2_47_cof.1,sc_b2_47_src.2,sc_b2_47_cof.2]; decide +kernel
private theorem sc_b2_47_val : target sc_b2_47.plan sc_b2_47.d 5=sc_b2_47r := by
  unfold target; dsimp only
  rw [sc_b2_47T,sc_b2_47bound,sc_b2_47_slope,sc_b2_47c0,sc_b2_47c1,sc_b2_47c2,sc_b2_47c3]; decide +kernel
private theorem sc_b2_47_prf : certifies 23 (slab2 (85/16) (851/160)) sc_b2_47w sc_b2_47r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_47 : Covers2 (85/16) (851/160) := leaf2 sc_b2_47 sc_b2_47_valid sc_b2_47w (BinaryRowFive.checked_as _ _ sc_b2_47_val sc_b2_47_prf)
private theorem sc_b2_48_src : varsKerDExact 1048575 1774678253 90=64465375113054 ∧ gMoment 1048575 1774678253 90=38234603088774354 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_cof : varsKerDExact 1048575 1769094591 89=63380074798786 ∧ gMoment 1048575 1769094591 89=37457946313387668 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_48_qL : B6402ProfileSecant.vquotLbQ 1774678253 1 600 90 (851/160) = (9318432730170782707613/6485177278660608000000) := by
  change ((varsKerDExact 1048575 1774678253 90:ℚ)-varsKerDUpperQ 1048575 ((1774678253:ℚ)-(851/160)*1048575) 89) / _ = _
  rw [sc_b2_48_src.1, show ((1774678253:ℚ)-(851/160)*1048575)=(((56611236631:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 56611236631 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 56611236631 32=544434394839354756517987 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_48_qR : B6402ProfileSecant.vquotLbQ 1774678253 1 600 90 (213/40) = (582660797988621186653/405323579916288000000) := by
  change ((varsKerDExact 1048575 1774678253 90:ℚ)-varsKerDUpperQ 1048575 ((1774678253:ℚ)-(213/40)*1048575) 89) / _ = _
  rw [sc_b2_48_src.1, show ((1774678253:ℚ)-(213/40)*1048575)=(((14152756729:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14152756729 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14152756729 8=34026890925106725014947 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_48 : Ticket := ⟨⟨1774678253,5583662,600,90,0,0,1,52137317,(851/160),(213/40)⟩,66,2182836173,2081,596901600,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_48_valid : soundScalarTicket 27000 sc_b2_48=true := by decide +kernel
private theorem sc_b2_48_slope : B6402EndpointBudget.slope sc_b2_48.plan=(6580418897323/64424509440000) := by
  change (B6402ProfileSecant.vquotLbQ 1774678253 1 600 90 (213/40)-B6402ProfileSecant.vquotLbQ 1774678253 1 600 90 (851/160))/(_-_)=_
  rw [sc_b2_48_qR,sc_b2_48_qL]; decide +kernel
private def sc_b2_48w : Weights := [(6,(5393179719497/72000)),(8,(28590202619536233697/5368709120000))]
private def sc_b2_48r : Row := ⟨[(0,(12374172506017/180000)),(1,(8750204519141/120000)),(2,(5393179719497/72000)),(3,(13447098266309/180000)),(22,(-28590202619536233697/5368709120000))],(2098213836623084327250877541/45035953324032000000)⟩
private theorem sc_b2_48c0 : weightedCost sc_b2_48.plan sc_b2_48.d 0 52136867 5=24748345012034 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52136867+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_48_l0.1,sc_b2_48_l1.1,sc_b2_48_l0.2,sc_b2_48_l1.2]; decide +kernel
private theorem sc_b2_48c1 : weightedCost sc_b2_48.plan sc_b2_48.d 1 52136867 5=26250613557423 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52136867+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_48_l2.1,sc_b2_48_l3.1,sc_b2_48_l2.2,sc_b2_48_l3.2]; decide +kernel
private theorem sc_b2_48c2 : weightedCost sc_b2_48.plan sc_b2_48.d 2 52136867 5=26965898597485 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52136867+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_48_l4.1,sc_b2_48_l5.1,sc_b2_48_l4.2,sc_b2_48_l5.2]; decide +kernel
private theorem sc_b2_48c3 : weightedCost sc_b2_48.plan sc_b2_48.d 3 52136867 5=26894196532618 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52136867+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_48_l6.1,sc_b2_48_l7.1,sc_b2_48_l6.2,sc_b2_48_l7.2]; decide +kernel
private theorem sc_b2_48T : (sc_b2_48.plan.cap:ℚ)-sc_b2_48.plan.s*5=52136867 := by decide +kernel
private theorem sc_b2_48bound : B6402EndpointBudget.rhs sc_b2_48.plan 5=(2098213836623084327250877541/45035953324032000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_48T]
  change (B6402ProfileSecant.vquotLbQ 1774678253 1 600 90 (851/160)-B6402EndpointBudget.slope sc_b2_48.plan*(851/160))*(52136867+1)+
    (5*(varsKerDExact 1048575 1769094591 89:ℚ)-1*((gMoment 1048575 1774678253 90:ℚ)-gMoment 1048575 1769094591 89))/_=_
  rw [sc_b2_48_qL,sc_b2_48_slope,sc_b2_48_cof.1,sc_b2_48_src.2,sc_b2_48_cof.2]; decide +kernel
private theorem sc_b2_48_val : target sc_b2_48.plan sc_b2_48.d 5=sc_b2_48r := by
  unfold target; dsimp only
  rw [sc_b2_48T,sc_b2_48bound,sc_b2_48_slope,sc_b2_48c0,sc_b2_48c1,sc_b2_48c2,sc_b2_48c3]; decide +kernel
private theorem sc_b2_48_prf : certifies 23 (slab2 (851/160) (213/40)) sc_b2_48w sc_b2_48r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_48 : Covers2 (851/160) (213/40) := leaf2 sc_b2_48 sc_b2_48_valid sc_b2_48w (BinaryRowFive.checked_as _ _ sc_b2_48_val sc_b2_48_prf)
private theorem sc_b2_49_src : varsKerDExact 1048575 1182830459 60=19152805980370 ∧ gMoment 1048575 1182830459 60=7568057004402680 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_cof : varsKerDExact 1048575 1177240243 59=18670842786651 ∧ gMoment 1048575 1177240243 59=7338408908287776 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_49_qL : B6402ProfileSecant.vquotLbQ 1182830459 1 400 60 (213/40) = (86211595549756681203/60047937765376000000) := by
  change ((varsKerDExact 1048575 1182830459 60:ℚ)-varsKerDUpperQ 1048575 ((1182830459:ℚ)-(213/40)*1048575) 59) / _ = _
  rw [sc_b2_49_src.1, show ((1182830459:ℚ)-(213/40)*1048575)=(((9417974377:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9417974377 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9417974377 8=10023939821154364004391 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_49_qR : B6402ProfileSecant.vquotLbQ 1182830459 1 400 60 (853/160) = (1379996240384759365923/960767004246016000000) := by
  change ((varsKerDExact 1048575 1182830459 60:ℚ)-varsKerDUpperQ 1048575 ((1182830459:ℚ)-(853/160)*1048575) 59) / _ = _
  rw [sc_b2_49_src.1, show ((1182830459:ℚ)-(853/160)*1048575)=(((37671687793:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37671687793 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37671687793 32=160381205003703866670231 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_49 : Ticket := ⟨⟨1182830459,5590216,400,60,0,0,1,78234178,(213/40),(853/160)⟩,44,1455328979,1387,398327640,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_49_valid : soundScalarTicket 27000 sc_b2_49=true := by decide +kernel
private theorem sc_b2_49_slope : B6402EndpointBudget.slope sc_b2_49.plan=(1747261536807/17179869184000) := by
  change (B6402ProfileSecant.vquotLbQ 1182830459 1 400 60 (853/160)-B6402ProfileSecant.vquotLbQ 1182830459 1 400 60 (213/40))/(_-_)=_
  rw [sc_b2_49_qR,sc_b2_49_qL]; decide +kernel
private def sc_b2_49w : Weights := [(6,(8985572926683/80000)),(8,(136695047651912884353/17179869184000))]
private def sc_b2_49r : Row := ⟨[(0,(8258441154101/80000)),(1,(8753418726293/80000)),(2,(8985572926683/80000)),(3,(447745160933/4000)),(22,(-136695047651912884353/17179869184000))],(16801786894674428244571517723/240191751061504000000)⟩
private theorem sc_b2_49c0 : weightedCost sc_b2_49.plan sc_b2_49.d 0 78233878 5=16516882308202 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78233878+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_49_l0.1,sc_b2_49_l1.1,sc_b2_49_l0.2,sc_b2_49_l1.2]; decide +kernel
private theorem sc_b2_49c1 : weightedCost sc_b2_49.plan sc_b2_49.d 1 78233878 5=17506837452586 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78233878+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_49_l2.1,sc_b2_49_l3.1,sc_b2_49_l2.2,sc_b2_49_l3.2]; decide +kernel
private theorem sc_b2_49c2 : weightedCost sc_b2_49.plan sc_b2_49.d 2 78233878 5=17971145853366 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78233878+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_49_l4.1,sc_b2_49_l5.1,sc_b2_49_l4.2,sc_b2_49_l5.2]; decide +kernel
private theorem sc_b2_49c3 : weightedCost sc_b2_49.plan sc_b2_49.d 3 78233878 5=17909806437320 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78233878+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_49_l6.1,sc_b2_49_l7.1,sc_b2_49_l6.2,sc_b2_49_l7.2]; decide +kernel
private theorem sc_b2_49T : (sc_b2_49.plan.cap:ℚ)-sc_b2_49.plan.s*5=78233878 := by decide +kernel
private theorem sc_b2_49bound : B6402EndpointBudget.rhs sc_b2_49.plan 5=(16801786894674428244571517723/240191751061504000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_49T]
  change (B6402ProfileSecant.vquotLbQ 1182830459 1 400 60 (213/40)-B6402EndpointBudget.slope sc_b2_49.plan*(213/40))*(78233878+1)+
    (5*(varsKerDExact 1048575 1177240243 59:ℚ)-1*((gMoment 1048575 1182830459 60:ℚ)-gMoment 1048575 1177240243 59))/_=_
  rw [sc_b2_49_qL,sc_b2_49_slope,sc_b2_49_cof.1,sc_b2_49_src.2,sc_b2_49_cof.2]; decide +kernel
private theorem sc_b2_49_val : target sc_b2_49.plan sc_b2_49.d 5=sc_b2_49r := by
  unfold target; dsimp only
  rw [sc_b2_49T,sc_b2_49bound,sc_b2_49_slope,sc_b2_49c0,sc_b2_49c1,sc_b2_49c2,sc_b2_49c3]; decide +kernel
private theorem sc_b2_49_prf : certifies 23 (slab2 (213/40) (853/160)) sc_b2_49w sc_b2_49r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_49 : Covers2 (213/40) (853/160) := leaf2 sc_b2_49 sc_b2_49_valid sc_b2_49w (BinaryRowFive.checked_as _ _ sc_b2_49_val sc_b2_49_prf)
private theorem sc_b2_50_src : varsKerDExact 1048575 1182542083 60=19143224397238 ∧ gMoment 1048575 1182542083 60=7562515980267264 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_cof : varsKerDExact 1048575 1176945313 59=18661246059381 ∧ gMoment 1048575 1176945313 59=7332886115761956 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_50_qL : B6402ProfileSecant.vquotLbQ 1182542083 1 400 60 (853/160) = (4138292190197109937513/2882301012738048000000) := by
  change ((varsKerDExact 1048575 1182542083 60:ℚ)-varsKerDUpperQ 1048575 ((1182542083:ℚ)-(853/160)*1048575) 59) / _ = _
  rw [sc_b2_50_src.1, show ((1182542083:ℚ)-(853/160)*1048575)=(((37662459761:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37662459761 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37662459761 32=160300596440761673345687 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_50_qR : B6402ProfileSecant.vquotLbQ 1182542083 1 400 60 (427/80) = (1035030963476158664137/720575253184512000000) := by
  change ((varsKerDExact 1048575 1182542083 60:ℚ)-varsKerDUpperQ 1048575 ((1182542083:ℚ)-(427/80)*1048575) 59) / _ = _
  rw [sc_b2_50_src.1, show ((1182542083:ℚ)-(427/80)*1048575)=(((18831125023:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18831125023 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18831125023 16=40074691194263537156663 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_50 : Ticket := ⟨⟨1182542083,5596770,400,60,0,0,1,78177793,(853/160),(427/80)⟩,44,1455433843,1388,398720880,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_50_valid : soundScalarTicket 27000 sc_b2_50=true := by decide +kernel
private theorem sc_b2_50_slope : B6402EndpointBudget.slope sc_b2_50.plan=(8734061500249/85899345920000) := by
  change (B6402ProfileSecant.vquotLbQ 1182542083 1 400 60 (427/80)-B6402ProfileSecant.vquotLbQ 1182542083 1 400 60 (853/160))/(_-_)=_
  rw [sc_b2_50_qR,sc_b2_50_qL]; decide +kernel
private def sc_b2_50w : Weights := [(6,(17958193598631/160000)),(8,(341403520265673598003/42949672960000))]
private def sc_b2_50r : Row := ⟨[(0,(2063122274279/20000)),(1,(8747109921413/80000)),(2,(17958193598631/160000)),(3,(715875935537/6400)),(22,(-341403520265673598003/42949672960000))],(50343727623651285048190412963/720575253184512000000)⟩
private theorem sc_b2_50c0 : weightedCost sc_b2_50.plan sc_b2_50.d 0 78177493 5=16504978194232 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78177493+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_50_l0.1,sc_b2_50_l1.1,sc_b2_50_l0.2,sc_b2_50_l1.2]; decide +kernel
private theorem sc_b2_50c1 : weightedCost sc_b2_50.plan sc_b2_50.d 1 78177493 5=17494219842826 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78177493+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_50_l2.1,sc_b2_50_l3.1,sc_b2_50_l2.2,sc_b2_50_l3.2]; decide +kernel
private theorem sc_b2_50c2 : weightedCost sc_b2_50.plan sc_b2_50.d 2 78177493 5=17958193598631 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78177493+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_50_l4.1,sc_b2_50_l5.1,sc_b2_50_l4.2,sc_b2_50_l5.2]; decide +kernel
private theorem sc_b2_50c3 : weightedCost sc_b2_50.plan sc_b2_50.d 3 78177493 5=17896898388425 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78177493+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_50_l6.1,sc_b2_50_l7.1,sc_b2_50_l6.2,sc_b2_50_l7.2]; decide +kernel
private theorem sc_b2_50T : (sc_b2_50.plan.cap:ℚ)-sc_b2_50.plan.s*5=78177493 := by decide +kernel
private theorem sc_b2_50bound : B6402EndpointBudget.rhs sc_b2_50.plan 5=(50343727623651285048190412963/720575253184512000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_50T]
  change (B6402ProfileSecant.vquotLbQ 1182542083 1 400 60 (853/160)-B6402EndpointBudget.slope sc_b2_50.plan*(853/160))*(78177493+1)+
    (5*(varsKerDExact 1048575 1176945313 59:ℚ)-1*((gMoment 1048575 1182542083 60:ℚ)-gMoment 1048575 1176945313 59))/_=_
  rw [sc_b2_50_qL,sc_b2_50_slope,sc_b2_50_cof.1,sc_b2_50_src.2,sc_b2_50_cof.2]; decide +kernel
private theorem sc_b2_50_val : target sc_b2_50.plan sc_b2_50.d 5=sc_b2_50r := by
  unfold target; dsimp only
  rw [sc_b2_50T,sc_b2_50bound,sc_b2_50_slope,sc_b2_50c0,sc_b2_50c1,sc_b2_50c2,sc_b2_50c3]; decide +kernel
private theorem sc_b2_50_prf : certifies 23 (slab2 (853/160) (427/80)) sc_b2_50w sc_b2_50r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_50 : Covers2 (853/160) (427/80) := leaf2 sc_b2_50 sc_b2_50_valid sc_b2_50w (BinaryRowFive.checked_as _ _ sc_b2_50_val sc_b2_50_prf)
private theorem sc_b2_51_src : varsKerDExact 1048575 1182253751 60=19133645431534 ∧ gMoment 1048575 1182253751 60=7556977104959012 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_cof : varsKerDExact 1048575 1176650428 59=18651650796647 ∧ gMoment 1048575 1176650428 59=7327364166053607 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_51_qL : B6402ProfileSecant.vquotLbQ 1182253751 1 400 60 (427/80) = (68973613069569150759/48038350212300800000) := by
  change ((varsKerDExact 1048575 1182253751 60:ℚ)-varsKerDUpperQ 1048575 ((1182253751:ℚ)-(427/80)*1048575) 59) / _ = _
  rw [sc_b2_51_src.1, show ((1182253751:ℚ)-(427/80)*1048575)=(((18826511711:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18826511711 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18826511711 16=40054547309099787513015 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_51_qR : B6402ProfileSecant.vquotLbQ 1182253751 1 400 60 (171/32) = (276016531792901161263/192153400849203200000) := by
  change ((varsKerDExact 1048575 1182253751 60:ℚ)-varsKerDUpperQ 1048575 ((1182253751:ℚ)-(171/32)*1048575) 59) / _ = _
  rw [sc_b2_51_src.1, show ((1182253751:ℚ)-(171/32)*1048575)=(((37652813707:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37652813707 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37652813707 32=160216358043679781678655 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_51 : Ticket := ⟨⟨1182253751,5603323,400,60,0,0,1,78177793,(427/80),(171/32)⟩,44,1455538691,1388,399114060,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_51_valid : soundScalarTicket 27000 sc_b2_51=true := by decide +kernel
private theorem sc_b2_51_slope : B6402EndpointBudget.slope sc_b2_51.plan=(8731815651567/85899345920000) := by
  change (B6402ProfileSecant.vquotLbQ 1182253751 1 400 60 (171/32)-B6402ProfileSecant.vquotLbQ 1182253751 1 400 60 (427/80))/(_-_)=_
  rw [sc_b2_51_qR,sc_b2_51_qL]; decide +kernel
private def sc_b2_51w : Weights := [(6,(17958193598631/160000)),(8,(341315732854742616549/42949672960000))]
private def sc_b2_51r : Row := ⟨[(0,(2063122274279/20000)),(1,(8747109921413/80000)),(2,(17958193598631/160000)),(3,(715875935537/6400)),(22,(-341315732854742616549/42949672960000))],(3354548344161100087331153183/48038350212300800000)⟩
private theorem sc_b2_51c0 : weightedCost sc_b2_51.plan sc_b2_51.d 0 78177493 5=16504978194232 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78177493+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_51_l0.1,sc_b2_51_l1.1,sc_b2_51_l0.2,sc_b2_51_l1.2]; decide +kernel
private theorem sc_b2_51c1 : weightedCost sc_b2_51.plan sc_b2_51.d 1 78177493 5=17494219842826 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78177493+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_51_l2.1,sc_b2_51_l3.1,sc_b2_51_l2.2,sc_b2_51_l3.2]; decide +kernel
private theorem sc_b2_51c2 : weightedCost sc_b2_51.plan sc_b2_51.d 2 78177493 5=17958193598631 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78177493+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_51_l4.1,sc_b2_51_l5.1,sc_b2_51_l4.2,sc_b2_51_l5.2]; decide +kernel
private theorem sc_b2_51c3 : weightedCost sc_b2_51.plan sc_b2_51.d 3 78177493 5=17896898388425 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78177493+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_51_l6.1,sc_b2_51_l7.1,sc_b2_51_l6.2,sc_b2_51_l7.2]; decide +kernel
private theorem sc_b2_51T : (sc_b2_51.plan.cap:ℚ)-sc_b2_51.plan.s*5=78177493 := by decide +kernel
private theorem sc_b2_51bound : B6402EndpointBudget.rhs sc_b2_51.plan 5=(3354548344161100087331153183/48038350212300800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_51T]
  change (B6402ProfileSecant.vquotLbQ 1182253751 1 400 60 (427/80)-B6402EndpointBudget.slope sc_b2_51.plan*(427/80))*(78177493+1)+
    (5*(varsKerDExact 1048575 1176650428 59:ℚ)-1*((gMoment 1048575 1182253751 60:ℚ)-gMoment 1048575 1176650428 59))/_=_
  rw [sc_b2_51_qL,sc_b2_51_slope,sc_b2_51_cof.1,sc_b2_51_src.2,sc_b2_51_cof.2]; decide +kernel
private theorem sc_b2_51_val : target sc_b2_51.plan sc_b2_51.d 5=sc_b2_51r := by
  unfold target; dsimp only
  rw [sc_b2_51T,sc_b2_51bound,sc_b2_51_slope,sc_b2_51c0,sc_b2_51c1,sc_b2_51c2,sc_b2_51c3]; decide +kernel
private theorem sc_b2_51_prf : certifies 23 (slab2 (427/80) (171/32)) sc_b2_51w sc_b2_51r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_51 : Covers2 (427/80) (171/32) := leaf2 sc_b2_51 sc_b2_51_valid sc_b2_51w (BinaryRowFive.checked_as _ _ sc_b2_51_val sc_b2_51_prf)
private theorem sc_b2_52_src : varsKerDExact 1048575 1181965375 60=19124065004062 ∧ gMoment 1048575 1181965375 60=7551437384408076 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_cof : varsKerDExact 1048575 1176355498 59=18642058365211 ∧ gMoment 1048575 1176355498 59=7321846193453535 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_52_qL : B6402ProfileSecant.vquotLbQ 1181965375 1 400 60 (171/32) = (4138519920351332939713/2882301012738048000000) := by
  change ((varsKerDExact 1048575 1181965375 60:ℚ)-varsKerDUpperQ 1048575 ((1181965375:ℚ)-(171/32)*1048575) 59) / _ = _
  rw [sc_b2_52_src.1, show ((1181965375:ℚ)-(171/32)*1048575)=(((37643585675:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37643585675 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37643585675 32=160135790933356948097087 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_52_qR : B6402ProfileSecant.vquotLbQ 1181965375 1 400 60 (107/20) = (64692978781441697377/45035953324032000000) := by
  change ((varsKerDExact 1048575 1181965375 60:ℚ)-varsKerDUpperQ 1048575 ((1181965375:ℚ)-(107/20)*1048575) 59) / _ = _
  rw [sc_b2_52_src.1, show ((1181965375:ℚ)-(107/20)*1048575)=(((4705421995:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 4705421995 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 4705421995 4=2502093128307750193823 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_52 : Ticket := ⟨⟨1181965375,5609877,400,60,0,0,1,78177793,(171/32),(107/20)⟩,44,1455643555,1388,399507300,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_52_valid : soundScalarTicket 27000 sc_b2_52=true := by decide +kernel
private theorem sc_b2_52_slope : B6402EndpointBudget.slope sc_b2_52.plan=(8729569467781/85899345920000) := by
  change (B6402ProfileSecant.vquotLbQ 1181965375 1 400 60 (107/20)-B6402ProfileSecant.vquotLbQ 1181965375 1 400 60 (171/32))/(_-_)=_
  rw [sc_b2_52_qR,sc_b2_52_qL]; decide +kernel
private def sc_b2_52w : Weights := [(6,(17958193598631/160000)),(8,(341227932345016160407/42949672960000))]
private def sc_b2_52r : Row := ⟨[(0,(2063122274279/20000)),(1,(8747109921413/80000)),(2,(17958193598631/160000)),(3,(715875935537/6400)),(22,(-341227932345016160407/42949672960000))],(12573080729249623105697040017/180143813296128000000)⟩
private theorem sc_b2_52c0 : weightedCost sc_b2_52.plan sc_b2_52.d 0 78177493 5=16504978194232 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78177493+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_52_l0.1,sc_b2_52_l1.1,sc_b2_52_l0.2,sc_b2_52_l1.2]; decide +kernel
private theorem sc_b2_52c1 : weightedCost sc_b2_52.plan sc_b2_52.d 1 78177493 5=17494219842826 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78177493+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_52_l2.1,sc_b2_52_l3.1,sc_b2_52_l2.2,sc_b2_52_l3.2]; decide +kernel
private theorem sc_b2_52c2 : weightedCost sc_b2_52.plan sc_b2_52.d 2 78177493 5=17958193598631 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78177493+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_52_l4.1,sc_b2_52_l5.1,sc_b2_52_l4.2,sc_b2_52_l5.2]; decide +kernel
private theorem sc_b2_52c3 : weightedCost sc_b2_52.plan sc_b2_52.d 3 78177493 5=17896898388425 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78177493+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_52_l6.1,sc_b2_52_l7.1,sc_b2_52_l6.2,sc_b2_52_l7.2]; decide +kernel
private theorem sc_b2_52T : (sc_b2_52.plan.cap:ℚ)-sc_b2_52.plan.s*5=78177493 := by decide +kernel
private theorem sc_b2_52bound : B6402EndpointBudget.rhs sc_b2_52.plan 5=(12573080729249623105697040017/180143813296128000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_52T]
  change (B6402ProfileSecant.vquotLbQ 1181965375 1 400 60 (171/32)-B6402EndpointBudget.slope sc_b2_52.plan*(171/32))*(78177493+1)+
    (5*(varsKerDExact 1048575 1176355498 59:ℚ)-1*((gMoment 1048575 1181965375 60:ℚ)-gMoment 1048575 1176355498 59))/_=_
  rw [sc_b2_52_qL,sc_b2_52_slope,sc_b2_52_cof.1,sc_b2_52_src.2,sc_b2_52_cof.2]; decide +kernel
private theorem sc_b2_52_val : target sc_b2_52.plan sc_b2_52.d 5=sc_b2_52r := by
  unfold target; dsimp only
  rw [sc_b2_52T,sc_b2_52bound,sc_b2_52_slope,sc_b2_52c0,sc_b2_52c1,sc_b2_52c2,sc_b2_52c3]; decide +kernel
private theorem sc_b2_52_prf : certifies 23 (slab2 (171/32) (107/20)) sc_b2_52w sc_b2_52r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_52 : Covers2 (171/32) (107/20) := leaf2 sc_b2_52 sc_b2_52_valid sc_b2_52w (BinaryRowFive.checked_as _ _ sc_b2_52_val sc_b2_52_prf)
private theorem sc_b2_53_src : varsKerDExact 1048575 1181677043 60=19114488046888 ∧ gMoment 1048575 1181677043 60=7545900772713134 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_cof : varsKerDExact 1048575 1176060613 59=18632471801023 ∧ gMoment 1048575 1176060613 59=7316334003829080 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_53_qL : B6402ProfileSecant.vquotLbQ 1181677043 1 400 60 (107/20) = (21555309266208735339/15011984441344000000) := by
  change ((varsKerDExact 1048575 1181677043 60:ℚ)-varsKerDUpperQ 1048575 ((1181677043:ℚ)-(107/20)*1048575) 59) / _ = _
  rw [sc_b2_53_src.1, show ((1181677043:ℚ)-(107/20)*1048575)=(((4704268667:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 4704268667 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 4704268667 4=2500834783083368622783 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_53_qR : B6402ProfileSecant.vquotLbQ 1181677043 1 400 60 (857/160) = (1380149876594952177291/960767004246016000000) := by
  change ((varsKerDExact 1048575 1181677043 60:ℚ)-varsKerDUpperQ 1048575 ((1181677043:ℚ)-(857/160)*1048575) 59) / _ = _
  rw [sc_b2_53_src.1, show ((1181677043:ℚ)-(857/160)*1048575)=(((37633939621:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37633939621 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37633939621 32=160051595866662812511327 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_53 : Ticket := ⟨⟨1181677043,5616430,400,60,0,0,1,78177793,(107/20),(857/160)⟩,44,1455748403,1388,399900480,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_53_valid : soundScalarTicket 27000 sc_b2_53=true := by decide +kernel
private theorem sc_b2_53_slope : B6402EndpointBudget.slope sc_b2_53.plan=(8727323619099/85899345920000) := by
  change (B6402ProfileSecant.vquotLbQ 1181677043 1 400 60 (857/160)-B6402ProfileSecant.vquotLbQ 1181677043 1 400 60 (107/20))/(_-_)=_
  rw [sc_b2_53_qR,sc_b2_53_qL]; decide +kernel
private def sc_b2_53w : Weights := [(6,(17958193598631/160000)),(8,(341140144934085178953/42949672960000))]
private def sc_b2_53r : Row := ⟨[(0,(2063122274279/20000)),(1,(8747109921413/80000)),(2,(17958193598631/160000)),(3,(715875935537/6400)),(22,(-341140144934085178953/42949672960000))],(4188863836828970401024293909/60047937765376000000)⟩
private theorem sc_b2_53c0 : weightedCost sc_b2_53.plan sc_b2_53.d 0 78177493 5=16504978194232 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78177493+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_53_l0.1,sc_b2_53_l1.1,sc_b2_53_l0.2,sc_b2_53_l1.2]; decide +kernel
private theorem sc_b2_53c1 : weightedCost sc_b2_53.plan sc_b2_53.d 1 78177493 5=17494219842826 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78177493+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_53_l2.1,sc_b2_53_l3.1,sc_b2_53_l2.2,sc_b2_53_l3.2]; decide +kernel
private theorem sc_b2_53c2 : weightedCost sc_b2_53.plan sc_b2_53.d 2 78177493 5=17958193598631 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78177493+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_53_l4.1,sc_b2_53_l5.1,sc_b2_53_l4.2,sc_b2_53_l5.2]; decide +kernel
private theorem sc_b2_53c3 : weightedCost sc_b2_53.plan sc_b2_53.d 3 78177493 5=17896898388425 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78177493+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_53_l6.1,sc_b2_53_l7.1,sc_b2_53_l6.2,sc_b2_53_l7.2]; decide +kernel
private theorem sc_b2_53T : (sc_b2_53.plan.cap:ℚ)-sc_b2_53.plan.s*5=78177493 := by decide +kernel
private theorem sc_b2_53bound : B6402EndpointBudget.rhs sc_b2_53.plan 5=(4188863836828970401024293909/60047937765376000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_53T]
  change (B6402ProfileSecant.vquotLbQ 1181677043 1 400 60 (107/20)-B6402EndpointBudget.slope sc_b2_53.plan*(107/20))*(78177493+1)+
    (5*(varsKerDExact 1048575 1176060613 59:ℚ)-1*((gMoment 1048575 1181677043 60:ℚ)-gMoment 1048575 1176060613 59))/_=_
  rw [sc_b2_53_qL,sc_b2_53_slope,sc_b2_53_cof.1,sc_b2_53_src.2,sc_b2_53_cof.2]; decide +kernel
private theorem sc_b2_53_val : target sc_b2_53.plan sc_b2_53.d 5=sc_b2_53r := by
  unfold target; dsimp only
  rw [sc_b2_53T,sc_b2_53bound,sc_b2_53_slope,sc_b2_53c0,sc_b2_53c1,sc_b2_53c2,sc_b2_53c3]; decide +kernel
private theorem sc_b2_53_prf : certifies 23 (slab2 (107/20) (857/160)) sc_b2_53w sc_b2_53r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_53 : Covers2 (107/20) (857/160) := leaf2 sc_b2_53 sc_b2_53_valid sc_b2_53w (BinaryRowFive.checked_as _ _ sc_b2_53_val sc_b2_53_prf)
private theorem sc_b2_54_src : varsKerDExact 1048575 1181388667 60=19104916270696 ∧ gMoment 1048575 1181388667 60=7540370802154758 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_cof : varsKerDExact 1048575 1175765683 59=18622883774188 ∧ gMoment 1048575 1175765683 59=7310820973191330 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_54_qL : B6402ProfileSecant.vquotLbQ 1181388667 1 400 60 (857/160) = (827750886896355620333/576460202547609600000) := by
  change ((varsKerDExact 1048575 1181388667 60:ℚ)-varsKerDUpperQ 1048575 ((1181388667:ℚ)-(857/160)*1048575) 59) / _ = _
  rw [sc_b2_54_src.1, show ((1181388667:ℚ)-(857/160)*1048575)=(((37624711589:ℤ):ℚ)/((32:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 37624711589 32 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 37624711589 32=159971070208959338672735 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_54_qR : B6402ProfileSecant.vquotLbQ 1181388667 1 400 60 (429/80) = (207029210704806238373/144115050636902400000) := by
  change ((varsKerDExact 1048575 1181388667 60:ℚ)-varsKerDUpperQ 1048575 ((1181388667:ℚ)-(429/80)*1048575) 59) / _ = _
  rw [sc_b2_54_src.1, show ((1181388667:ℚ)-(429/80)*1048575)=(((18812250937:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18812250937 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18812250937 16=39992310107336248001735 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_54 : Ticket := ⟨⟨1181388667,5622984,400,60,0,0,1,78177793,(857/160),(429/80)⟩,44,1455853267,1388,400293720,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_54_valid : soundScalarTicket 27000 sc_b2_54=true := by decide +kernel
private theorem sc_b2_54_slope : B6402EndpointBudget.slope sc_b2_54.plan=(8725077435313/85899345920000) := by
  change (B6402ProfileSecant.vquotLbQ 1181388667 1 400 60 (429/80)-B6402ProfileSecant.vquotLbQ 1181388667 1 400 60 (857/160))/(_-_)=_
  rw [sc_b2_54_qR,sc_b2_54_qL]; decide +kernel
private def sc_b2_54w : Weights := [(6,(17958193598631/160000)),(8,(341052344424358722811/42949672960000))]
private def sc_b2_54r : Row := ⟨[(0,(2063122274279/20000)),(1,(8747109921413/80000)),(2,(17958193598631/160000)),(3,(715875935537/6400)),(22,(-341052344424358722811/42949672960000))],(2009644978066657286670486497/28823010127380480000)⟩
private theorem sc_b2_54c0 : weightedCost sc_b2_54.plan sc_b2_54.d 0 78177493 5=16504978194232 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78177493+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_54_l0.1,sc_b2_54_l1.1,sc_b2_54_l0.2,sc_b2_54_l1.2]; decide +kernel
private theorem sc_b2_54c1 : weightedCost sc_b2_54.plan sc_b2_54.d 1 78177493 5=17494219842826 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78177493+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_54_l2.1,sc_b2_54_l3.1,sc_b2_54_l2.2,sc_b2_54_l3.2]; decide +kernel
private theorem sc_b2_54c2 : weightedCost sc_b2_54.plan sc_b2_54.d 2 78177493 5=17958193598631 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78177493+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_54_l4.1,sc_b2_54_l5.1,sc_b2_54_l4.2,sc_b2_54_l5.2]; decide +kernel
private theorem sc_b2_54c3 : weightedCost sc_b2_54.plan sc_b2_54.d 3 78177493 5=17896898388425 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78177493+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_54_l6.1,sc_b2_54_l7.1,sc_b2_54_l6.2,sc_b2_54_l7.2]; decide +kernel
private theorem sc_b2_54T : (sc_b2_54.plan.cap:ℚ)-sc_b2_54.plan.s*5=78177493 := by decide +kernel
private theorem sc_b2_54bound : B6402EndpointBudget.rhs sc_b2_54.plan 5=(2009644978066657286670486497/28823010127380480000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_54T]
  change (B6402ProfileSecant.vquotLbQ 1181388667 1 400 60 (857/160)-B6402EndpointBudget.slope sc_b2_54.plan*(857/160))*(78177493+1)+
    (5*(varsKerDExact 1048575 1175765683 59:ℚ)-1*((gMoment 1048575 1181388667 60:ℚ)-gMoment 1048575 1175765683 59))/_=_
  rw [sc_b2_54_qL,sc_b2_54_slope,sc_b2_54_cof.1,sc_b2_54_src.2,sc_b2_54_cof.2]; decide +kernel
private theorem sc_b2_54_val : target sc_b2_54.plan sc_b2_54.d 5=sc_b2_54r := by
  unfold target; dsimp only
  rw [sc_b2_54T,sc_b2_54bound,sc_b2_54_slope,sc_b2_54c0,sc_b2_54c1,sc_b2_54c2,sc_b2_54c3]; decide +kernel
private theorem sc_b2_54_prf : certifies 23 (slab2 (857/160) (429/80)) sc_b2_54w sc_b2_54r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_54 : Covers2 (857/160) (429/80) := leaf2 sc_b2_54 sc_b2_54_valid sc_b2_54w (BinaryRowFive.checked_as _ _ sc_b2_54_val sc_b2_54_prf)
private theorem sc_b2_55_src : varsKerDExact 1048575 2952029899 150=296491498919150 ∧ gMoment 1048575 2952029899 150=292639368998521350 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_cof : varsKerDExact 1048575 2946393808 149=293474036949230 ∧ gMoment 1048575 2946393808 149=289040563330319970 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l0 : rankKerD 1220 150=210933785 ∧ localMoment 1220 150=182224588335 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l1 : rankKerD 1220 149=209615990 ∧ localMoment 1220 149=181013289515 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l2 : rankKerD 1110 150=173589830 ∧ localMoment 1110 150=137252247955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l3 : rankKerD 1109 149=172191230 ∧ localMoment 1109 149=135971699710 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l4 : rankKerD 1000 150=139887975 ∧ localMoment 1000 150=100365369575 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l5 : rankKerD 998 149=138450449 ∧ localMoment 998 149=99101175327 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l6 : rankKerD 890 150=109828220 ∧ localMoment 890 150=70762691195 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_l7 : rankKerD 887 149=108393647 ∧ localMoment 887 149=69583873028 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_55_qL : B6402ProfileSecant.vquotLbQ 2952029899 1 1000 150 (429/80) = (6474152150758185264901/4503595332403200000000) := by
  change ((varsKerDExact 1048575 2952029899 150:ℚ)-varsKerDUpperQ 1048575 ((2952029899:ℚ)-(429/80)*1048575) 149) / _ = _
  rw [sc_b2_55_src.1, show ((2952029899:ℚ)-(429/80)*1048575)=(((47142510649:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 47142510649 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 47142510649 16=630235886334536327375099 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_55_qR : B6402ProfileSecant.vquotLbQ 2952029899 1 1000 150 (43/8) = (1619977272482110336669/1125898833100800000000) := by
  change ((varsKerDExact 1048575 2952029899 150:ℚ)-varsKerDUpperQ 1048575 ((2952029899:ℚ)-(43/8)*1048575) 149) / _ = _
  rw [sc_b2_55_src.1, show ((2952029899:ℚ)-(43/8)*1048575)=(((23571150467:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 149 (by decide) 23571150467 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 149 23571150467 8=157557532348841517823331 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_55 : Ticket := ⟨⟨2952029899,5636091,1000,150,0,0,1,31255348,(429/80),(43/8)⟩,110,3640157449,3471,1002700350,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_55_valid : soundScalarTicket 27000 sc_b2_55=true := by decide +kernel
private theorem sc_b2_55_slope : B6402EndpointBudget.slope sc_b2_55.plan=(5490250263697/53687091200000) := by
  change (B6402ProfileSecant.vquotLbQ 2952029899 1 1000 150 (43/8)-B6402ProfileSecant.vquotLbQ 2952029899 1 1000 150 (429/80))/(_-_)=_
  rw [sc_b2_55_qR,sc_b2_55_qL]; decide +kernel
private def sc_b2_55w : Weights := [(6,(44928726740071/1000000)),(8,(171595570401493992503/53687091200000))]
private def sc_b2_55r : Row := ⟨[(0,(8237398214067/200000)),(1,(8742452513861/200000)),(2,(44928726740071/1000000)),(3,(8967273400259/200000)),(22,(-171595570401493992503/53687091200000))],(62576064046587521801665654087/2251797666201600000000)⟩
private theorem sc_b2_55c0 : weightedCost sc_b2_55.plan sc_b2_55.d 0 31254598 5=41186991070335 := by
  change ((rankKerD 1220 150:ℚ)-rankKerD 1220 149)*(31254598+1)+5*(rankKerD 1220 149:ℚ)-1*((localMoment 1220 150:ℚ)-localMoment 1220 149)=_
  rw [sc_b2_55_l0.1,sc_b2_55_l1.1,sc_b2_55_l0.2,sc_b2_55_l1.2]; decide +kernel
private theorem sc_b2_55c1 : weightedCost sc_b2_55.plan sc_b2_55.d 1 31254598 5=43712262569305 := by
  change ((rankKerD 1110 150:ℚ)-rankKerD 1109 149)*(31254598+1)+5*(rankKerD 1109 149:ℚ)-1*((localMoment 1110 150:ℚ)-localMoment 1109 149)=_
  rw [sc_b2_55_l2.1,sc_b2_55_l3.1,sc_b2_55_l2.2,sc_b2_55_l3.2]; decide +kernel
private theorem sc_b2_55c2 : weightedCost sc_b2_55.plan sc_b2_55.d 2 31254598 5=44928726740071 := by
  change ((rankKerD 1000 150:ℚ)-rankKerD 998 149)*(31254598+1)+5*(rankKerD 998 149:ℚ)-1*((localMoment 1000 150:ℚ)-localMoment 998 149)=_
  rw [sc_b2_55_l4.1,sc_b2_55_l5.1,sc_b2_55_l4.2,sc_b2_55_l5.2]; decide +kernel
private theorem sc_b2_55c3 : weightedCost sc_b2_55.plan sc_b2_55.d 3 31254598 5=44836367001295 := by
  change ((rankKerD 890 150:ℚ)-rankKerD 887 149)*(31254598+1)+5*(rankKerD 887 149:ℚ)-1*((localMoment 890 150:ℚ)-localMoment 887 149)=_
  rw [sc_b2_55_l6.1,sc_b2_55_l7.1,sc_b2_55_l6.2,sc_b2_55_l7.2]; decide +kernel
private theorem sc_b2_55T : (sc_b2_55.plan.cap:ℚ)-sc_b2_55.plan.s*5=31254598 := by decide +kernel
private theorem sc_b2_55bound : B6402EndpointBudget.rhs sc_b2_55.plan 5=(62576064046587521801665654087/2251797666201600000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_55T]
  change (B6402ProfileSecant.vquotLbQ 2952029899 1 1000 150 (429/80)-B6402EndpointBudget.slope sc_b2_55.plan*(429/80))*(31254598+1)+
    (5*(varsKerDExact 1048575 2946393808 149:ℚ)-1*((gMoment 1048575 2952029899 150:ℚ)-gMoment 1048575 2946393808 149))/_=_
  rw [sc_b2_55_qL,sc_b2_55_slope,sc_b2_55_cof.1,sc_b2_55_src.2,sc_b2_55_cof.2]; decide +kernel
private theorem sc_b2_55_val : target sc_b2_55.plan sc_b2_55.d 5=sc_b2_55r := by
  unfold target; dsimp only
  rw [sc_b2_55T,sc_b2_55bound,sc_b2_55_slope,sc_b2_55c0,sc_b2_55c1,sc_b2_55c2,sc_b2_55c3]; decide +kernel
private theorem sc_b2_55_prf : certifies 23 (slab2 (429/80) (43/8)) sc_b2_55w sc_b2_55r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_55 : Covers2 (429/80) (43/8) := leaf2 sc_b2_55 sc_b2_55_valid sc_b2_55w (BinaryRowFive.checked_as _ _ sc_b2_55_val sc_b2_55_prf)
private theorem sc_b2_56_src : varsKerDExact 1048575 2360470503 120=151798261676407 ∧ gMoment 1048575 2360470503 120=119789729177402390 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_cof : varsKerDExact 1048575 2354821305 119=149867469707586 ∧ gMoment 1048575 2354821305 119=117948558900804032 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_56_qL : B6402ProfileSecant.vquotLbQ 2360470503 1 800 120 (43/8) = (1035660366818540826713/720575253184512000000) := by
  change ((varsKerDExact 1048575 2360470503 120:ℚ)-varsKerDUpperQ 1048575 ((2360470503:ℚ)-(43/8)*1048575) 119) / _ = _
  rw [sc_b2_56_src.1, show ((2360470503:ℚ)-(43/8)*1048575)=(((18838675299:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 18838675299 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 18838675299 8=80460333098698755826087 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_56_qR : B6402ProfileSecant.vquotLbQ 2360470503 1 800 120 (431/80) = (4146319571963403204857/2882301012738048000000) := by
  change ((varsKerDExact 1048575 2360470503 120:ℚ)-varsKerDUpperQ 1048575 ((2360470503:ℚ)-(431/80)*1048575) 119) / _ = _
  rw [sc_b2_56_src.1, show ((2360470503:ℚ)-(431/80)*1048575)=(((37677140883:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 37677140883 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 37677140883 16=321837654290105783406343 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_56 : Ticket := ⟨⟨2360470503,5649198,800,120,0,0,1,39067779,(43/8),(431/80)⟩,88,2912545383,2777,803733120,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_56_valid : soundScalarTicket 27000 sc_b2_56=true := by decide +kernel
private theorem sc_b2_56_slope : B6402EndpointBudget.slope sc_b2_56.plan=(17538586602007/171798691840000) := by
  change (B6402ProfileSecant.vquotLbQ 2360470503 1 800 120 (431/80)-B6402ProfileSecant.vquotLbQ 2360470503 1 800 120 (43/8))/(_-_)=_
  rw [sc_b2_56_qR,sc_b2_56_qL]; decide +kernel
private def sc_b2_56w : Weights := [(6,(35934519577977/640000)),(8,(34259155986309791513/8589934592000))]
private def sc_b2_56r : Row := ⟨[(0,(823897381713/16000)),(1,(349689739877/6400)),(2,(35934519577977/640000)),(3,(35852523533673/640000)),(22,(-34259155986309791513/8589934592000))],(2501272716659688129797113889/72057525318451200000)⟩
private theorem sc_b2_56c0 : weightedCost sc_b2_56.plan sc_b2_56.d 0 39067179 5=32955895268520 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(39067179+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_56_l0.1,sc_b2_56_l1.1,sc_b2_56_l0.2,sc_b2_56_l1.2]; decide +kernel
private theorem sc_b2_56c1 : weightedCost sc_b2_56.plan sc_b2_56.d 1 39067179 5=34968973987700 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(39067179+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_56_l2.1,sc_b2_56_l3.1,sc_b2_56_l2.2,sc_b2_56_l3.2]; decide +kernel
private theorem sc_b2_56c2 : weightedCost sc_b2_56.plan sc_b2_56.d 2 39067179 5=35934519577977 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(39067179+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_56_l4.1,sc_b2_56_l5.1,sc_b2_56_l4.2,sc_b2_56_l5.2]; decide +kernel
private theorem sc_b2_56c3 : weightedCost sc_b2_56.plan sc_b2_56.d 3 39067179 5=35852523533673 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(39067179+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_56_l6.1,sc_b2_56_l7.1,sc_b2_56_l6.2,sc_b2_56_l7.2]; decide +kernel
private theorem sc_b2_56T : (sc_b2_56.plan.cap:ℚ)-sc_b2_56.plan.s*5=39067179 := by decide +kernel
private theorem sc_b2_56bound : B6402EndpointBudget.rhs sc_b2_56.plan 5=(2501272716659688129797113889/72057525318451200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_56T]
  change (B6402ProfileSecant.vquotLbQ 2360470503 1 800 120 (43/8)-B6402EndpointBudget.slope sc_b2_56.plan*(43/8))*(39067179+1)+
    (5*(varsKerDExact 1048575 2354821305 119:ℚ)-1*((gMoment 1048575 2360470503 120:ℚ)-gMoment 1048575 2354821305 119))/_=_
  rw [sc_b2_56_qL,sc_b2_56_slope,sc_b2_56_cof.1,sc_b2_56_src.2,sc_b2_56_cof.2]; decide +kernel
private theorem sc_b2_56_val : target sc_b2_56.plan sc_b2_56.d 5=sc_b2_56r := by
  unfold target; dsimp only
  rw [sc_b2_56T,sc_b2_56bound,sc_b2_56_slope,sc_b2_56c0,sc_b2_56c1,sc_b2_56c2,sc_b2_56c3]; decide +kernel
private theorem sc_b2_56_prf : certifies 23 (slab2 (43/8) (431/80)) sc_b2_56w sc_b2_56r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_56 : Covers2 (43/8) (431/80) := leaf2 sc_b2_56 sc_b2_56_valid sc_b2_56w (BinaryRowFive.checked_as _ _ sc_b2_56_val sc_b2_56_prf)
private theorem sc_b2_57_src : varsKerDExact 1048575 1769487815 90=64078843861272 ∧ gMoment 1048575 1769487815 90=37899513926809476 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_cof : varsKerDExact 1048575 1763825510 89=62993168962510 ∧ gMoment 1048575 1763825510 89=37123664722275205 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_57_qL : B6402ProfileSecant.vquotLbQ 1769487815 1 600 90 (431/80) = (75141393800671312907/52299816763392000000) := by
  change ((varsKerDExact 1048575 1769487815 90:ℚ)-varsKerDUpperQ 1048575 ((1769487815:ℚ)-(431/80)*1048575) 89) / _ = _
  rw [sc_b2_57_src.1, show ((1769487815:ℚ)-(431/80)*1048575)=(((28221417875:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28221417875 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28221417875 16=135278754933533761895083 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_57_qR : B6402ProfileSecant.vquotLbQ 1769487815 1 600 90 (27/5) = (146890555765498921/102148079616000000) := by
  change ((varsKerDExact 1048575 1769487815 90:ℚ)-varsKerDUpperQ 1048575 ((1769487815:ℚ)-(27/5)*1048575) 89) / _ = _
  rw [sc_b2_57_src.1, show ((1769487815:ℚ)-(27/5)*1048575)=(((1763825510:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 1763825510 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 1763825510 1=528424575157205366098 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_57 : Ticket := ⟨⟨1769487815,5662305,600,90,0,0,1,52087245,(431/80),(27/5)⟩,66,2184723605,2083,603979470,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_57_valid : soundScalarTicket 27000 sc_b2_57=true := by decide +kernel
private theorem sc_b2_57_slope : B6402EndpointBudget.slope sc_b2_57.plan=(1093385090977/10737418240000) := by
  change (B6402ProfileSecant.vquotLbQ 1769487815 1 600 90 (27/5)-B6402ProfileSecant.vquotLbQ 1769487815 1 600 90 (431/80))/(_-_)=_
  rw [sc_b2_57_qR,sc_b2_57_qL]; decide +kernel
private def sc_b2_57w : Weights := [(6,(26940000557933/360000)),(8,(14237731545790109923/2684354560000))]
private def sc_b2_57r : Row := ⟨[(0,(12362288392501/180000)),(1,(8741800835237/120000)),(2,(26940000557933/360000)),(3,(13434183671033/180000)),(22,(-14237731545790109923/2684354560000))],(37802632740258133548096443/817184636928000000)⟩
private theorem sc_b2_57c0 : weightedCost sc_b2_57.plan sc_b2_57.d 0 52086795 5=24724576785002 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52086795+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_57_l0.1,sc_b2_57_l1.1,sc_b2_57_l0.2,sc_b2_57_l1.2]; decide +kernel
private theorem sc_b2_57c1 : weightedCost sc_b2_57.plan sc_b2_57.d 1 52086795 5=26225402505711 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52086795+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_57_l2.1,sc_b2_57_l3.1,sc_b2_57_l2.2,sc_b2_57_l3.2]; decide +kernel
private theorem sc_b2_57c2 : weightedCost sc_b2_57.plan sc_b2_57.d 2 52086795 5=26940000557933 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52086795+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_57_l4.1,sc_b2_57_l5.1,sc_b2_57_l4.2,sc_b2_57_l5.2]; decide +kernel
private theorem sc_b2_57c3 : weightedCost sc_b2_57.plan sc_b2_57.d 3 52086795 5=26868367342066 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52086795+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_57_l6.1,sc_b2_57_l7.1,sc_b2_57_l6.2,sc_b2_57_l7.2]; decide +kernel
private theorem sc_b2_57T : (sc_b2_57.plan.cap:ℚ)-sc_b2_57.plan.s*5=52086795 := by decide +kernel
private theorem sc_b2_57bound : B6402EndpointBudget.rhs sc_b2_57.plan 5=(37802632740258133548096443/817184636928000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_57T]
  change (B6402ProfileSecant.vquotLbQ 1769487815 1 600 90 (431/80)-B6402EndpointBudget.slope sc_b2_57.plan*(431/80))*(52086795+1)+
    (5*(varsKerDExact 1048575 1763825510 89:ℚ)-1*((gMoment 1048575 1769487815 90:ℚ)-gMoment 1048575 1763825510 89))/_=_
  rw [sc_b2_57_qL,sc_b2_57_slope,sc_b2_57_cof.1,sc_b2_57_src.2,sc_b2_57_cof.2]; decide +kernel
private theorem sc_b2_57_val : target sc_b2_57.plan sc_b2_57.d 5=sc_b2_57r := by
  unfold target; dsimp only
  rw [sc_b2_57T,sc_b2_57bound,sc_b2_57_slope,sc_b2_57c0,sc_b2_57c1,sc_b2_57c2,sc_b2_57c3]; decide +kernel
private theorem sc_b2_57_prf : certifies 23 (slab2 (431/80) (27/5)) sc_b2_57w sc_b2_57r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_57 : Covers2 (431/80) (27/5) := leaf2 sc_b2_57 sc_b2_57_valid sc_b2_57w (BinaryRowFive.checked_as _ _ sc_b2_57_val sc_b2_57_prf)
private theorem sc_b2_58_src : varsKerDExact 1048575 1768622687 90=64014530086716 ∧ gMoment 1048575 1768622687 90=37843851671642328 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_cof : varsKerDExact 1048575 1762947274 89=62928798038143 ∧ gMoment 1048575 1762947274 89=37068145358567415 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_58_qL : B6402ProfileSecant.vquotLbQ 1768622687 1 600 90 (27/5) = (909965483360813723/633318093619200000) := by
  change ((varsKerDExact 1048575 1768622687 90:ℚ)-varsKerDUpperQ 1048575 ((1768622687:ℚ)-(27/5)*1048575) 89) / _ = _
  rw [sc_b2_58_src.1, show ((1768622687:ℚ)-(27/5)*1048575)=(((1762960382:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 1762960382 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 1762960382 1=527892632251817700370 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_58_qR : B6402ProfileSecant.vquotLbQ 1768622687 1 600 90 (433/80) = (466314855143006068753/324258863933030400000) := by
  change ((varsKerDExact 1048575 1768622687 90:ℚ)-varsKerDUpperQ 1048575 ((1768622687:ℚ)-(433/80)*1048575) 89) / _ = _
  rw [sc_b2_58_src.1, show ((1768622687:ℚ)-(433/80)*1048575)=(((28207156397:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28207156397 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28207156397 16=135138451218153984081835 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_58 : Ticket := ⟨⟨1768622687,5675413,600,90,0,0,1,52087245,(27/5),(433/80)⟩,66,2185038197,2083,605159190,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_58_valid : soundScalarTicket 27000 sc_b2_58=true := by decide +kernel
private theorem sc_b2_58_slope : B6402EndpointBudget.slope sc_b2_58.plan=(1092826143071/10737418240000) := by
  change (B6402ProfileSecant.vquotLbQ 1768622687 1 600 90 (433/80)-B6402ProfileSecant.vquotLbQ 1768622687 1 600 90 (27/5))/(_-_)=_
  rw [sc_b2_58_qR,sc_b2_58_qL]; decide +kernel
private def sc_b2_58w : Weights := [(6,(26940000557933/360000)),(8,(14230453094401497629/2684354560000))]
private def sc_b2_58r : Row := ⟨[(0,(12362288392501/180000)),(1,(8741800835237/120000)),(2,(26940000557933/360000)),(3,(13434183671033/180000)),(22,(-14230453094401497629/2684354560000))],(234135499581276263506623103/5066544748953600000)⟩
private theorem sc_b2_58c0 : weightedCost sc_b2_58.plan sc_b2_58.d 0 52086795 5=24724576785002 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52086795+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_58_l0.1,sc_b2_58_l1.1,sc_b2_58_l0.2,sc_b2_58_l1.2]; decide +kernel
private theorem sc_b2_58c1 : weightedCost sc_b2_58.plan sc_b2_58.d 1 52086795 5=26225402505711 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52086795+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_58_l2.1,sc_b2_58_l3.1,sc_b2_58_l2.2,sc_b2_58_l3.2]; decide +kernel
private theorem sc_b2_58c2 : weightedCost sc_b2_58.plan sc_b2_58.d 2 52086795 5=26940000557933 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52086795+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_58_l4.1,sc_b2_58_l5.1,sc_b2_58_l4.2,sc_b2_58_l5.2]; decide +kernel
private theorem sc_b2_58c3 : weightedCost sc_b2_58.plan sc_b2_58.d 3 52086795 5=26868367342066 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52086795+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_58_l6.1,sc_b2_58_l7.1,sc_b2_58_l6.2,sc_b2_58_l7.2]; decide +kernel
private theorem sc_b2_58T : (sc_b2_58.plan.cap:ℚ)-sc_b2_58.plan.s*5=52086795 := by decide +kernel
private theorem sc_b2_58bound : B6402EndpointBudget.rhs sc_b2_58.plan 5=(234135499581276263506623103/5066544748953600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_58T]
  change (B6402ProfileSecant.vquotLbQ 1768622687 1 600 90 (27/5)-B6402EndpointBudget.slope sc_b2_58.plan*(27/5))*(52086795+1)+
    (5*(varsKerDExact 1048575 1762947274 89:ℚ)-1*((gMoment 1048575 1768622687 90:ℚ)-gMoment 1048575 1762947274 89))/_=_
  rw [sc_b2_58_qL,sc_b2_58_slope,sc_b2_58_cof.1,sc_b2_58_src.2,sc_b2_58_cof.2]; decide +kernel
private theorem sc_b2_58_val : target sc_b2_58.plan sc_b2_58.d 5=sc_b2_58r := by
  unfold target; dsimp only
  rw [sc_b2_58T,sc_b2_58bound,sc_b2_58_slope,sc_b2_58c0,sc_b2_58c1,sc_b2_58c2,sc_b2_58c3]; decide +kernel
private theorem sc_b2_58_prf : certifies 23 (slab2 (27/5) (433/80)) sc_b2_58w sc_b2_58r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_58 : Covers2 (27/5) (433/80) := leaf2 sc_b2_58 sc_b2_58_valid sc_b2_58w (BinaryRowFive.checked_as _ _ sc_b2_58_val sc_b2_58_prf)
private theorem sc_b2_59_src : varsKerDExact 1048575 1767757625 90=63950251959294 ∧ gMoment 1048575 1767757625 90=37788245516079438 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_cof : varsKerDExact 1048575 1762069105 89=62864463814877 ∧ gMoment 1048575 1762069105 89=37012683675668400 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l0 : rankKerD 732 90=45682263 ∧ localMoment 732 90=23669757182 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l1 : rankKerD 732 89=45207582 ∧ localMoment 732 89=23408092198 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l2 : rankKerD 666 90=37596306 ∧ localMoment 666 90=17828326950 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l3 : rankKerD 665 89=37092810 ∧ localMoment 665 89=17551929795 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l4 : rankKerD 600 90=30298785 ∧ localMoment 600 90=13037093470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l5 : rankKerD 598 89=29781569 ∧ localMoment 598 89=12764463622 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l6 : rankKerD 534 90=23789700 ∧ localMoment 534 90=9191983190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_l7 : rankKerD 531 89=23273859 ∧ localMoment 531 89=8938020525 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_59_qL : B6402ProfileSecant.vquotLbQ 1767757625 1 600 90 (433/80) = (2329635549772109545877/1621294319665152000000) := by
  change ((varsKerDExact 1048575 1767757625 90:ℚ)-varsKerDUpperQ 1048575 ((1767757625:ℚ)-(433/80)*1048575) 89) / _ = _
  rw [sc_b2_59_src.1, show ((1767757625:ℚ)-(433/80)*1048575)=(((28193315405:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 28193315405 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 28193315405 16=135002353848175704444523 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_59_qR : B6402ProfileSecant.vquotLbQ 1767757625 1 600 90 (217/40) = (582924283296224533493/405323579916288000000) := by
  change ((varsKerDExact 1048575 1767757625 90:ℚ)-varsKerDUpperQ 1048575 ((1767757625:ℚ)-(217/40)*1048575) 89) / _ = _
  rw [sc_b2_59_src.1, show ((1767757625:ℚ)-(217/40)*1048575)=(((14096552845:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 89 (by decide) 14096552845 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 89 14096552845 8=33750073066190728964107 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_59 : Ticket := ⟨⟨1767757625,5688520,600,90,0,0,1,52062245,(433/80),(217/40)⟩,66,2185352765,2084,606338820,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_59_valid : soundScalarTicket 27000 sc_b2_59=true := by decide +kernel
private theorem sc_b2_59_slope : B6402EndpointBudget.slope sc_b2_59.plan=(3276801711511/32212254720000) := by
  change (B6402ProfileSecant.vquotLbQ 1767757625 1 600 90 (217/40)-B6402ProfileSecant.vquotLbQ 1767757625 1 600 90 (433/80))/(_-_)=_
  rw [sc_b2_59_qR,sc_b2_59_qL]; decide +kernel
private def sc_b2_59w : Weights := [(6,(26927070157933/360000)),(8,(14216348519761377813/2684354560000))]
private def sc_b2_59r : Row := ⟨[(0,(12356354880001/180000)),(1,(8737605035237/120000)),(2,(26927070157933/360000)),(3,(13427735658533/180000)),(22,(-14216348519761377813/2684354560000))],(3117093539847358202330131993/67553929986048000000)⟩
private theorem sc_b2_59c0 : weightedCost sc_b2_59.plan sc_b2_59.d 0 52061795 5=24712709760002 := by
  change ((rankKerD 732 90:ℚ)-rankKerD 732 89)*(52061795+1)+5*(rankKerD 732 89:ℚ)-1*((localMoment 732 90:ℚ)-localMoment 732 89)=_
  rw [sc_b2_59_l0.1,sc_b2_59_l1.1,sc_b2_59_l0.2,sc_b2_59_l1.2]; decide +kernel
private theorem sc_b2_59c1 : weightedCost sc_b2_59.plan sc_b2_59.d 1 52061795 5=26212815105711 := by
  change ((rankKerD 666 90:ℚ)-rankKerD 665 89)*(52061795+1)+5*(rankKerD 665 89:ℚ)-1*((localMoment 666 90:ℚ)-localMoment 665 89)=_
  rw [sc_b2_59_l2.1,sc_b2_59_l3.1,sc_b2_59_l2.2,sc_b2_59_l3.2]; decide +kernel
private theorem sc_b2_59c2 : weightedCost sc_b2_59.plan sc_b2_59.d 2 52061795 5=26927070157933 := by
  change ((rankKerD 600 90:ℚ)-rankKerD 598 89)*(52061795+1)+5*(rankKerD 598 89:ℚ)-1*((localMoment 600 90:ℚ)-localMoment 598 89)=_
  rw [sc_b2_59_l4.1,sc_b2_59_l5.1,sc_b2_59_l4.2,sc_b2_59_l5.2]; decide +kernel
private theorem sc_b2_59c3 : weightedCost sc_b2_59.plan sc_b2_59.d 3 52061795 5=26855471317066 := by
  change ((rankKerD 534 90:ℚ)-rankKerD 531 89)*(52061795+1)+5*(rankKerD 531 89:ℚ)-1*((localMoment 534 90:ℚ)-localMoment 531 89)=_
  rw [sc_b2_59_l6.1,sc_b2_59_l7.1,sc_b2_59_l6.2,sc_b2_59_l7.2]; decide +kernel
private theorem sc_b2_59T : (sc_b2_59.plan.cap:ℚ)-sc_b2_59.plan.s*5=52061795 := by decide +kernel
private theorem sc_b2_59bound : B6402EndpointBudget.rhs sc_b2_59.plan 5=(3117093539847358202330131993/67553929986048000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_59T]
  change (B6402ProfileSecant.vquotLbQ 1767757625 1 600 90 (433/80)-B6402EndpointBudget.slope sc_b2_59.plan*(433/80))*(52061795+1)+
    (5*(varsKerDExact 1048575 1762069105 89:ℚ)-1*((gMoment 1048575 1767757625 90:ℚ)-gMoment 1048575 1762069105 89))/_=_
  rw [sc_b2_59_qL,sc_b2_59_slope,sc_b2_59_cof.1,sc_b2_59_src.2,sc_b2_59_cof.2]; decide +kernel
private theorem sc_b2_59_val : target sc_b2_59.plan sc_b2_59.d 5=sc_b2_59r := by
  unfold target; dsimp only
  rw [sc_b2_59T,sc_b2_59bound,sc_b2_59_slope,sc_b2_59c0,sc_b2_59c1,sc_b2_59c2,sc_b2_59c3]; decide +kernel
private theorem sc_b2_59_prf : certifies 23 (slab2 (433/80) (217/40)) sc_b2_59w sc_b2_59r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_59 : Covers2 (433/80) (217/40) := leaf2 sc_b2_59 sc_b2_59_valid sc_b2_59w (BinaryRowFive.checked_as _ _ sc_b2_59_val sc_b2_59_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b2_45

section Sec_sc_b2_60
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments BinaryLargeGap
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
attribute [local irreducible] certifies Covers2 slab2 target
private theorem sc_b2_60_src : varsKerDExact 1048575 1177928375 60=18990218639281 ∧ gMoment 1048575 1177928375 60=7474191366422666 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_cof : varsKerDExact 1048575 1172226748 59=18508031990489 ∧ gMoment 1048575 1172226748 59=7244889759948927 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_60_qL : B6402ProfileSecant.vquotLbQ 1177928375 1 400 60 (217/40) = (86213379893170801371/60047937765376000000) := by
  change ((varsKerDExact 1048575 1177928375 60:ℚ)-varsKerDUpperQ 1048575 ((1177928375:ℚ)-(217/40)*1048575) 59) / _ = _
  rw [sc_b2_60_src.1, show ((1177928375:ℚ)-(217/40)*1048575)=(((9377918845:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9377918845 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9377918845 8=9936646137278733778287 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_60_qR : B6402ProfileSecant.vquotLbQ 1177928375 1 400 60 (87/16) = (345157541655716794899/240191751061504000000) := by
  change ((varsKerDExact 1048575 1177928375 60:ℚ)-varsKerDUpperQ 1048575 ((1177928375:ℚ)-(87/16)*1048575) 59) / _ = _
  rw [sc_b2_60_src.1, show ((1177928375:ℚ)-(87/16)*1048575)=(((18755627975:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18755627975 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18755627975 16=39745672482865834344903 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_60 : Ticket := ⟨⟨1177928375,5701627,400,60,0,0,1,78121489,(217/40),(87/16)⟩,44,1457111555,1389,405012300,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_60_valid : soundScalarTicket 27000 sc_b2_60=true := by decide +kernel
private theorem sc_b2_60_slope : B6402EndpointBudget.slope sc_b2_60.plan=(4349074930743/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1177928375 1 400 60 (87/16)-B6402ProfileSecant.vquotLbQ 1177928375 1 400 60 (217/40))/(_-_)=_
  rw [sc_b2_60_qR,sc_b2_60_qL]; decide +kernel
private def sc_b2_60w : Weights := [(6,(17945259950487/160000)),(8,(33975490898881074417/4294967296000))]
private def sc_b2_60r : Row := ⟨[(0,(2061636397643/20000)),(1,(8740810179461/80000)),(2,(17945259950487/160000)),(3,(17884008882617/160000)),(22,(-33975490898881074417/4294967296000))],(831626169348025523844886913/12009587553075200000)⟩
private theorem sc_b2_60c0 : weightedCost sc_b2_60.plan sc_b2_60.d 0 78121189 5=16493091181144 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78121189+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_60_l0.1,sc_b2_60_l1.1,sc_b2_60_l0.2,sc_b2_60_l1.2]; decide +kernel
private theorem sc_b2_60c1 : weightedCost sc_b2_60.plan sc_b2_60.d 1 78121189 5=17481620358922 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78121189+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_60_l2.1,sc_b2_60_l3.1,sc_b2_60_l2.2,sc_b2_60_l3.2]; decide +kernel
private theorem sc_b2_60c2 : weightedCost sc_b2_60.plan sc_b2_60.d 2 78121189 5=17945259950487 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78121189+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_60_l4.1,sc_b2_60_l5.1,sc_b2_60_l4.2,sc_b2_60_l5.2]; decide +kernel
private theorem sc_b2_60c3 : weightedCost sc_b2_60.plan sc_b2_60.d 3 78121189 5=17884008882617 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78121189+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_60_l6.1,sc_b2_60_l7.1,sc_b2_60_l6.2,sc_b2_60_l7.2]; decide +kernel
private theorem sc_b2_60T : (sc_b2_60.plan.cap:ℚ)-sc_b2_60.plan.s*5=78121189 := by decide +kernel
private theorem sc_b2_60bound : B6402EndpointBudget.rhs sc_b2_60.plan 5=(831626169348025523844886913/12009587553075200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_60T]
  change (B6402ProfileSecant.vquotLbQ 1177928375 1 400 60 (217/40)-B6402EndpointBudget.slope sc_b2_60.plan*(217/40))*(78121189+1)+
    (5*(varsKerDExact 1048575 1172226748 59:ℚ)-1*((gMoment 1048575 1177928375 60:ℚ)-gMoment 1048575 1172226748 59))/_=_
  rw [sc_b2_60_qL,sc_b2_60_slope,sc_b2_60_cof.1,sc_b2_60_src.2,sc_b2_60_cof.2]; decide +kernel
private theorem sc_b2_60_val : target sc_b2_60.plan sc_b2_60.d 5=sc_b2_60r := by
  unfold target; dsimp only
  rw [sc_b2_60T,sc_b2_60bound,sc_b2_60_slope,sc_b2_60c0,sc_b2_60c1,sc_b2_60c2,sc_b2_60c3]; decide +kernel
private theorem sc_b2_60_prf : certifies 23 (slab2 (217/40) (87/16)) sc_b2_60w sc_b2_60r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_60 : Covers2 (217/40) (87/16) := leaf2 sc_b2_60 sc_b2_60_valid sc_b2_60w (BinaryRowFive.checked_as _ _ sc_b2_60_val sc_b2_60_prf)
private theorem sc_b2_61_src : varsKerDExact 1048575 1177351667 60=18971134968583 ∧ gMoment 1048575 1177351667 60=7463197981072088 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_cof : varsKerDExact 1048575 1171636933 59=18488927587452 ∧ gMoment 1048575 1171636933 59=7233943115431956 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_61_qL : B6402ProfileSecant.vquotLbQ 1177351667 1 400 60 (87/16) = (13794810290680492683/9607670042460160000) := by
  change ((varsKerDExact 1048575 1177351667 60:ℚ)-varsKerDUpperQ 1048575 ((1177351667:ℚ)-(87/16)*1048575) 59) / _ = _
  rw [sc_b2_61_src.1, show ((1177351667:ℚ)-(87/16)*1048575)=(((18746400647:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18746400647 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18746400647 16=39705552504347533621575 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_61_qR : B6402ProfileSecant.vquotLbQ 1177351667 1 400 60 (109/20) = (4314676529278513359/3002396888268800000) := by
  change ((varsKerDExact 1048575 1177351667 60:ℚ)-varsKerDUpperQ 1048575 ((1177351667:ℚ)-(109/20)*1048575) 59) / _ = _
  rw [sc_b2_61_src.1, show ((1177351667:ℚ)-(109/20)*1048575)=(((4686547733:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 4686547733 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 4686547733 4=2481540056820107960415 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_61 : Ticket := ⟨⟨1177351667,5714734,400,60,0,0,1,78121489,(87/16),(109/20)⟩,44,1457321267,1389,405798720,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_61_valid : soundScalarTicket 27000 sc_b2_61=true := by decide +kernel
private theorem sc_b2_61_slope : B6402EndpointBudget.slope sc_b2_61.plan=(4346828914509/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1177351667 1 400 60 (109/20)-B6402ProfileSecant.vquotLbQ 1177351667 1 400 60 (87/16))/(_-_)=_
  rw [sc_b2_61_qR,sc_b2_61_qL]; decide +kernel
private def sc_b2_61w : Weights := [(6,(17945259950487/160000)),(8,(33957944752785134571/4294967296000))]
private def sc_b2_61r : Row := ⟨[(0,(2061636397643/20000)),(1,(8740810179461/80000)),(2,(17945259950487/160000)),(3,(17884008882617/160000)),(22,(-33957944752785134571/4294967296000))],(83077079521344685126262833/1200958755307520000)⟩
private theorem sc_b2_61c0 : weightedCost sc_b2_61.plan sc_b2_61.d 0 78121189 5=16493091181144 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78121189+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_61_l0.1,sc_b2_61_l1.1,sc_b2_61_l0.2,sc_b2_61_l1.2]; decide +kernel
private theorem sc_b2_61c1 : weightedCost sc_b2_61.plan sc_b2_61.d 1 78121189 5=17481620358922 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78121189+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_61_l2.1,sc_b2_61_l3.1,sc_b2_61_l2.2,sc_b2_61_l3.2]; decide +kernel
private theorem sc_b2_61c2 : weightedCost sc_b2_61.plan sc_b2_61.d 2 78121189 5=17945259950487 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78121189+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_61_l4.1,sc_b2_61_l5.1,sc_b2_61_l4.2,sc_b2_61_l5.2]; decide +kernel
private theorem sc_b2_61c3 : weightedCost sc_b2_61.plan sc_b2_61.d 3 78121189 5=17884008882617 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78121189+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_61_l6.1,sc_b2_61_l7.1,sc_b2_61_l6.2,sc_b2_61_l7.2]; decide +kernel
private theorem sc_b2_61T : (sc_b2_61.plan.cap:ℚ)-sc_b2_61.plan.s*5=78121189 := by decide +kernel
private theorem sc_b2_61bound : B6402EndpointBudget.rhs sc_b2_61.plan 5=(83077079521344685126262833/1200958755307520000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_61T]
  change (B6402ProfileSecant.vquotLbQ 1177351667 1 400 60 (87/16)-B6402EndpointBudget.slope sc_b2_61.plan*(87/16))*(78121189+1)+
    (5*(varsKerDExact 1048575 1171636933 59:ℚ)-1*((gMoment 1048575 1177351667 60:ℚ)-gMoment 1048575 1171636933 59))/_=_
  rw [sc_b2_61_qL,sc_b2_61_slope,sc_b2_61_cof.1,sc_b2_61_src.2,sc_b2_61_cof.2]; decide +kernel
private theorem sc_b2_61_val : target sc_b2_61.plan sc_b2_61.d 5=sc_b2_61r := by
  unfold target; dsimp only
  rw [sc_b2_61T,sc_b2_61bound,sc_b2_61_slope,sc_b2_61c0,sc_b2_61c1,sc_b2_61c2,sc_b2_61c3]; decide +kernel
private theorem sc_b2_61_prf : certifies 23 (slab2 (87/16) (109/20)) sc_b2_61w sc_b2_61r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_61 : Covers2 (87/16) (109/20) := leaf2 sc_b2_61 sc_b2_61_valid sc_b2_61w (BinaryRowFive.checked_as _ _ sc_b2_61_val sc_b2_61_prf)
private theorem sc_b2_62_src : varsKerDExact 1048575 1176774959 60=18952062658315 ∧ gMoment 1048575 1176774959 60=7452217353484400 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_cof : varsKerDExact 1048575 1171047118 59=18469829518754 ∧ gMoment 1048575 1171047118 59=7223003546059167 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_62_qL : B6402ProfileSecant.vquotLbQ 1176774959 1 400 60 (109/20) = (21555503863471633707/15011984441344000000) := by
  change ((varsKerDExact 1048575 1176774959 60:ℚ)-varsKerDUpperQ 1048575 ((1176774959:ℚ)-(109/20)*1048575) 59) / _ = _
  rw [sc_b2_62_src.1, show ((1176774959:ℚ)-(109/20)*1048575)=(((4684240901:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 4684240901 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 4684240901 4=2479033853458244442879 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_62_qR : B6402ProfileSecant.vquotLbQ 1176774959 1 400 60 (437/80) = (345191769883050053187/240191751061504000000) := by
  change ((varsKerDExact 1048575 1176774959 60:ℚ)-varsKerDUpperQ 1048575 ((1176774959:ℚ)-(437/80)*1048575) 59) / _ = _
  rw [sc_b2_62_src.1, show ((1176774959:ℚ)-(437/80)*1048575)=(((18736753889:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18736753889 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18736753889 16=39663630531129399344439 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_62 : Ticket := ⟨⟨1176774959,5727841,400,60,0,0,1,78065267,(109/20),(437/80)⟩,44,1457530979,1390,406585140,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_62_valid : soundScalarTicket 27000 sc_b2_62=true := by decide +kernel
private theorem sc_b2_62_slope : B6402EndpointBudget.slope sc_b2_62.plan=(173783315931/1717986918400) := by
  change (B6402ProfileSecant.vquotLbQ 1176774959 1 400 60 (437/80)-B6402ProfileSecant.vquotLbQ 1176774959 1 400 60 (109/20))/(_-_)=_
  rw [sc_b2_62_qR,sc_b2_62_qL]; decide +kernel
private def sc_b2_62w : Weights := [(6,(3586469027729/32000)),(8,(1695798624635925651/214748364800))]
private def sc_b2_62r : Row := ⟨[(0,(824061074003/8000)),(1,(349380784493/3200)),(2,(3586469027729/32000)),(3,(17871138148823/160000)),(22,(-1695798624635925651/214748364800))],(518327210274849968552266013/7505992220672000000)⟩
private theorem sc_b2_62c0 : weightedCost sc_b2_62.plan sc_b2_62.d 0 78064967 5=16481221480060 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78064967+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_62_l0.1,sc_b2_62_l1.1,sc_b2_62_l0.2,sc_b2_62_l1.2]; decide +kernel
private theorem sc_b2_62c1 : weightedCost sc_b2_62.plan sc_b2_62.d 1 78064967 5=17469039224650 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78064967+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_62_l2.1,sc_b2_62_l3.1,sc_b2_62_l2.2,sc_b2_62_l3.2]; decide +kernel
private theorem sc_b2_62c2 : weightedCost sc_b2_62.plan sc_b2_62.d 2 78064967 5=17932345138645 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78064967+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_62_l4.1,sc_b2_62_l5.1,sc_b2_62_l4.2,sc_b2_62_l5.2]; decide +kernel
private theorem sc_b2_62c3 : weightedCost sc_b2_62.plan sc_b2_62.d 3 78064967 5=17871138148823 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78064967+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_62_l6.1,sc_b2_62_l7.1,sc_b2_62_l6.2,sc_b2_62_l7.2]; decide +kernel
private theorem sc_b2_62T : (sc_b2_62.plan.cap:ℚ)-sc_b2_62.plan.s*5=78064967 := by decide +kernel
private theorem sc_b2_62bound : B6402EndpointBudget.rhs sc_b2_62.plan 5=(518327210274849968552266013/7505992220672000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_62T]
  change (B6402ProfileSecant.vquotLbQ 1176774959 1 400 60 (109/20)-B6402EndpointBudget.slope sc_b2_62.plan*(109/20))*(78064967+1)+
    (5*(varsKerDExact 1048575 1171047118 59:ℚ)-1*((gMoment 1048575 1176774959 60:ℚ)-gMoment 1048575 1171047118 59))/_=_
  rw [sc_b2_62_qL,sc_b2_62_slope,sc_b2_62_cof.1,sc_b2_62_src.2,sc_b2_62_cof.2]; decide +kernel
private theorem sc_b2_62_val : target sc_b2_62.plan sc_b2_62.d 5=sc_b2_62r := by
  unfold target; dsimp only
  rw [sc_b2_62T,sc_b2_62bound,sc_b2_62_slope,sc_b2_62c0,sc_b2_62c1,sc_b2_62c2,sc_b2_62c3]; decide +kernel
private theorem sc_b2_62_prf : certifies 23 (slab2 (109/20) (437/80)) sc_b2_62w sc_b2_62r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_62 : Covers2 (109/20) (437/80) := leaf2 sc_b2_62 sc_b2_62_valid sc_b2_62w (BinaryRowFive.checked_as _ _ sc_b2_62_val sc_b2_62_prf)
private theorem sc_b2_63_src : varsKerDExact 1048575 1176198207 60=18932998131724 ∧ gMoment 1048575 1176198207 60=7441246254063250 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_cof : varsKerDExact 1048575 1170457258 59=18450741354224 ∧ gMoment 1048575 1170457258 59=7212075832731327 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_63_qL : B6402ProfileSecant.vquotLbQ 1176198207 1 400 60 (437/80) = (206943235133254766837/144115050636902400000) := by
  change ((varsKerDExact 1048575 1176198207 60:ℚ)-varsKerDUpperQ 1048575 ((1176198207:ℚ)-(437/80)*1048575) 59) / _ = _
  rw [sc_b2_63_src.1, show ((1176198207:ℚ)-(437/80)*1048575)=(((18727525857:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18727525857 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18727525857 16=39623548945045392444215 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_63_qR : B6402ProfileSecant.vquotLbQ 1176198207 1 400 60 (219/40) = (51781341440517644741/36028762659225600000) := by
  change ((varsKerDExact 1048575 1176198207 60:ℚ)-varsKerDUpperQ 1048575 ((1176198207:ℚ)-(219/40)*1048575) 59) / _ = _
  rw [sc_b2_63_src.1, show ((1176198207:ℚ)-(219/40)*1048575)=(((9363658071:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9363658071 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9363658071 8=9905659572975328345895 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_63 : Ticket := ⟨⟨1176198207,5740949,400,60,0,0,1,78065267,(437/80),(219/40)⟩,44,1457740707,1390,407371620,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_63_valid : soundScalarTicket 27000 sc_b2_63=true := by decide +kernel
private theorem sc_b2_63_slope : B6402EndpointBudget.slope sc_b2_63.plan=(4342336714489/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1176198207 1 400 60 (219/40)-B6402ProfileSecant.vquotLbQ 1176198207 1 400 60 (437/80))/(_-_)=_
  rw [sc_b2_63_qR,sc_b2_63_qL]; decide +kernel
private def sc_b2_63w : Weights := [(6,(3586469027729/32000)),(8,(42373047082726115169/5368709120000))]
private def sc_b2_63r : Row := ⟨[(0,(824061074003/8000)),(1,(349380784493/3200)),(2,(3586469027729/32000)),(3,(17871138148823/160000)),(22,(-42373047082726115169/5368709120000))],(207118390330341391866676463/3002396888268800000)⟩
private theorem sc_b2_63c0 : weightedCost sc_b2_63.plan sc_b2_63.d 0 78064967 5=16481221480060 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78064967+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_63_l0.1,sc_b2_63_l1.1,sc_b2_63_l0.2,sc_b2_63_l1.2]; decide +kernel
private theorem sc_b2_63c1 : weightedCost sc_b2_63.plan sc_b2_63.d 1 78064967 5=17469039224650 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78064967+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_63_l2.1,sc_b2_63_l3.1,sc_b2_63_l2.2,sc_b2_63_l3.2]; decide +kernel
private theorem sc_b2_63c2 : weightedCost sc_b2_63.plan sc_b2_63.d 2 78064967 5=17932345138645 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78064967+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_63_l4.1,sc_b2_63_l5.1,sc_b2_63_l4.2,sc_b2_63_l5.2]; decide +kernel
private theorem sc_b2_63c3 : weightedCost sc_b2_63.plan sc_b2_63.d 3 78064967 5=17871138148823 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78064967+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_63_l6.1,sc_b2_63_l7.1,sc_b2_63_l6.2,sc_b2_63_l7.2]; decide +kernel
private theorem sc_b2_63T : (sc_b2_63.plan.cap:ℚ)-sc_b2_63.plan.s*5=78064967 := by decide +kernel
private theorem sc_b2_63bound : B6402EndpointBudget.rhs sc_b2_63.plan 5=(207118390330341391866676463/3002396888268800000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_63T]
  change (B6402ProfileSecant.vquotLbQ 1176198207 1 400 60 (437/80)-B6402EndpointBudget.slope sc_b2_63.plan*(437/80))*(78064967+1)+
    (5*(varsKerDExact 1048575 1170457258 59:ℚ)-1*((gMoment 1048575 1176198207 60:ℚ)-gMoment 1048575 1170457258 59))/_=_
  rw [sc_b2_63_qL,sc_b2_63_slope,sc_b2_63_cof.1,sc_b2_63_src.2,sc_b2_63_cof.2]; decide +kernel
private theorem sc_b2_63_val : target sc_b2_63.plan sc_b2_63.d 5=sc_b2_63r := by
  unfold target; dsimp only
  rw [sc_b2_63T,sc_b2_63bound,sc_b2_63_slope,sc_b2_63c0,sc_b2_63c1,sc_b2_63c2,sc_b2_63c3]; decide +kernel
private theorem sc_b2_63_prf : certifies 23 (slab2 (437/80) (219/40)) sc_b2_63w sc_b2_63r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_63 : Covers2 (437/80) (219/40) := leaf2 sc_b2_63 sc_b2_63_valid sc_b2_63w (BinaryRowFive.checked_as _ _ sc_b2_63_val sc_b2_63_prf)
private theorem sc_b2_64_src : varsKerDExact 1048575 1175621499 60=18913943411050 ∧ gMoment 1048575 1175621499 60=7430285362000030 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_cof : varsKerDExact 1048575 1169867443 59=18431664741319 ∧ gMoment 1048575 1169867443 59=7201160219696118 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_64_qL : B6402ProfileSecant.vquotLbQ 1175621499 1 400 60 (219/40) = (258691242389147107609/180143813296128000000) := by
  change ((varsKerDExact 1048575 1175621499 60:ℚ)-varsKerDUpperQ 1048575 ((1175621499:ℚ)-(219/40)*1048575) 59) / _ = _
  rw [sc_b2_64_src.1, show ((1175621499:ℚ)-(219/40)*1048575)=(((9359044407:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9359044407 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9359044407 8=9895645122278630812391 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_64_qR : B6402ProfileSecant.vquotLbQ 1175621499 1 400 60 (439/80) = (1035675151677372977761/720575253184512000000) := by
  change ((varsKerDExact 1048575 1175621499 60:ℚ)-varsKerDUpperQ 1048575 ((1175621499:ℚ)-(439/80)*1048575) 59) / _ = _
  rw [sc_b2_64_src.1, show ((1175621499:ℚ)-(439/80)*1048575)=(((18717879099:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18717879099 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18717879099 16=39581670306993738702239 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_64 : Ticket := ⟨⟨1175621499,5754056,400,60,0,0,1,78065267,(219/40),(439/80)⟩,44,1457950419,1390,408158040,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_64_valid : soundScalarTicket 27000 sc_b2_64=true := by decide +kernel
private theorem sc_b2_64_slope : B6402EndpointBudget.slope sc_b2_64.plan=(868018139651/8589934592000) := by
  change (B6402ProfileSecant.vquotLbQ 1175621499 1 400 60 (439/80)-B6402ProfileSecant.vquotLbQ 1175621499 1 400 60 (219/40))/(_-_)=_
  rw [sc_b2_64_qR,sc_b2_64_qL]; decide +kernel
private def sc_b2_64w : Weights := [(6,(3586469027729/32000)),(8,(8470226036909355771/1073741824000))]
private def sc_b2_64r : Row := ⟨[(0,(824061074003/8000)),(1,(349380784493/3200)),(2,(3586469027729/32000)),(3,(17871138148823/160000)),(22,(-8470226036909355771/1073741824000))],(1034525791664247828701297001/15011984441344000000)⟩
private theorem sc_b2_64c0 : weightedCost sc_b2_64.plan sc_b2_64.d 0 78064967 5=16481221480060 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78064967+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_64_l0.1,sc_b2_64_l1.1,sc_b2_64_l0.2,sc_b2_64_l1.2]; decide +kernel
private theorem sc_b2_64c1 : weightedCost sc_b2_64.plan sc_b2_64.d 1 78064967 5=17469039224650 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78064967+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_64_l2.1,sc_b2_64_l3.1,sc_b2_64_l2.2,sc_b2_64_l3.2]; decide +kernel
private theorem sc_b2_64c2 : weightedCost sc_b2_64.plan sc_b2_64.d 2 78064967 5=17932345138645 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78064967+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_64_l4.1,sc_b2_64_l5.1,sc_b2_64_l4.2,sc_b2_64_l5.2]; decide +kernel
private theorem sc_b2_64c3 : weightedCost sc_b2_64.plan sc_b2_64.d 3 78064967 5=17871138148823 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78064967+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_64_l6.1,sc_b2_64_l7.1,sc_b2_64_l6.2,sc_b2_64_l7.2]; decide +kernel
private theorem sc_b2_64T : (sc_b2_64.plan.cap:ℚ)-sc_b2_64.plan.s*5=78064967 := by decide +kernel
private theorem sc_b2_64bound : B6402EndpointBudget.rhs sc_b2_64.plan 5=(1034525791664247828701297001/15011984441344000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_64T]
  change (B6402ProfileSecant.vquotLbQ 1175621499 1 400 60 (219/40)-B6402EndpointBudget.slope sc_b2_64.plan*(219/40))*(78064967+1)+
    (5*(varsKerDExact 1048575 1169867443 59:ℚ)-1*((gMoment 1048575 1175621499 60:ℚ)-gMoment 1048575 1169867443 59))/_=_
  rw [sc_b2_64_qL,sc_b2_64_slope,sc_b2_64_cof.1,sc_b2_64_src.2,sc_b2_64_cof.2]; decide +kernel
private theorem sc_b2_64_val : target sc_b2_64.plan sc_b2_64.d 5=sc_b2_64r := by
  unfold target; dsimp only
  rw [sc_b2_64T,sc_b2_64bound,sc_b2_64_slope,sc_b2_64c0,sc_b2_64c1,sc_b2_64c2,sc_b2_64c3]; decide +kernel
private theorem sc_b2_64_prf : certifies 23 (slab2 (219/40) (439/80)) sc_b2_64w sc_b2_64r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_64 : Covers2 (219/40) (439/80) := leaf2 sc_b2_64 sc_b2_64_valid sc_b2_64w (BinaryRowFive.checked_as _ _ sc_b2_64_val sc_b2_64_prf)
private theorem sc_b2_65_src : varsKerDExact 1048575 1175044791 60=18894900922966 ∧ gMoment 1048575 1175044791 60=7419338182670200 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_cof : varsKerDExact 1048575 1169277628 59=18412595432833 ∧ gMoment 1048575 1169277628 59=7190252758080591 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_65_qL : B6402ProfileSecant.vquotLbQ 1175044791 1 400 60 (439/80) = (8278550695656555317/5764602025476096000) := by
  change ((varsKerDExact 1048575 1175044791 60:ℚ)-varsKerDUpperQ 1048575 ((1175044791:ℚ)-(439/80)*1048575) 59) / _ = _
  rw [sc_b2_65_src.1, show ((1175044791:ℚ)-(439/80)*1048575)=(((18708651771:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18708651771 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18708651771 16=39541633228935433010975 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_65_qR : B6402ProfileSecant.vquotLbQ 1175044791 1 400 60 (11/2) = (3236651712670498277/2251797666201600000) := by
  change ((varsKerDExact 1048575 1175044791 60:ℚ)-varsKerDUpperQ 1048575 ((1175044791:ℚ)-(11/2)*1048575) 59) / _ = _
  rw [sc_b2_65_src.1, show ((1175044791:ℚ)-(11/2)*1048575)=(((2338555257:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 2338555257 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 2338555257 2=617823804966217859015 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_65 : Ticket := ⟨⟨1175044791,5767163,400,60,0,0,1,78065267,(439/80),(11/2)⟩,44,1458160131,1390,408944460,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_65_valid : soundScalarTicket 27000 sc_b2_65=true := by decide +kernel
private theorem sc_b2_65_slope : B6402EndpointBudget.slope sc_b2_65.plan=(4337844682021/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1175044791 1 400 60 (11/2)-B6402ProfileSecant.vquotLbQ 1175044791 1 400 60 (439/80))/(_-_)=_
  rw [sc_b2_65_qR,sc_b2_65_qL]; decide +kernel
private def sc_b2_65w : Weights := [(6,(3586469027729/32000)),(8,(42329213286367442541/5368709120000))]
private def sc_b2_65r : Row := ⟨[(0,(824061074003/8000)),(1,(349380784493/3200)),(2,(3586469027729/32000)),(3,(17871138148823/160000)),(22,(-42329213286367442541/5368709120000))],(51673470742569877912361817/750599222067200000)⟩
private theorem sc_b2_65c0 : weightedCost sc_b2_65.plan sc_b2_65.d 0 78064967 5=16481221480060 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78064967+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_65_l0.1,sc_b2_65_l1.1,sc_b2_65_l0.2,sc_b2_65_l1.2]; decide +kernel
private theorem sc_b2_65c1 : weightedCost sc_b2_65.plan sc_b2_65.d 1 78064967 5=17469039224650 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78064967+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_65_l2.1,sc_b2_65_l3.1,sc_b2_65_l2.2,sc_b2_65_l3.2]; decide +kernel
private theorem sc_b2_65c2 : weightedCost sc_b2_65.plan sc_b2_65.d 2 78064967 5=17932345138645 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78064967+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_65_l4.1,sc_b2_65_l5.1,sc_b2_65_l4.2,sc_b2_65_l5.2]; decide +kernel
private theorem sc_b2_65c3 : weightedCost sc_b2_65.plan sc_b2_65.d 3 78064967 5=17871138148823 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78064967+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_65_l6.1,sc_b2_65_l7.1,sc_b2_65_l6.2,sc_b2_65_l7.2]; decide +kernel
private theorem sc_b2_65T : (sc_b2_65.plan.cap:ℚ)-sc_b2_65.plan.s*5=78064967 := by decide +kernel
private theorem sc_b2_65bound : B6402EndpointBudget.rhs sc_b2_65.plan 5=(51673470742569877912361817/750599222067200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_65T]
  change (B6402ProfileSecant.vquotLbQ 1175044791 1 400 60 (439/80)-B6402EndpointBudget.slope sc_b2_65.plan*(439/80))*(78064967+1)+
    (5*(varsKerDExact 1048575 1169277628 59:ℚ)-1*((gMoment 1048575 1175044791 60:ℚ)-gMoment 1048575 1169277628 59))/_=_
  rw [sc_b2_65_qL,sc_b2_65_slope,sc_b2_65_cof.1,sc_b2_65_src.2,sc_b2_65_cof.2]; decide +kernel
private theorem sc_b2_65_val : target sc_b2_65.plan sc_b2_65.d 5=sc_b2_65r := by
  unfold target; dsimp only
  rw [sc_b2_65T,sc_b2_65bound,sc_b2_65_slope,sc_b2_65c0,sc_b2_65c1,sc_b2_65c2,sc_b2_65c3]; decide +kernel
private theorem sc_b2_65_prf : certifies 23 (slab2 (439/80) (11/2)) sc_b2_65w sc_b2_65r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_65 : Covers2 (439/80) (11/2) := leaf2 sc_b2_65 sc_b2_65_valid sc_b2_65w (BinaryRowFive.checked_as _ _ sc_b2_65_val sc_b2_65_prf)
private theorem sc_b2_66_src : varsKerDExact 1048575 1174468083 60=18875863503532 ∧ gMoment 1048575 1174468083 60=7408396685297020 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_cof : varsKerDExact 1048575 1168687813 59=18393540322219 ∧ gMoment 1048575 1168687813 59=7179361127403708 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_66_qL : B6402ProfileSecant.vquotLbQ 1174468083 1 400 60 (11/2) = (16169724897474738793/11258988331008000000) := by
  change ((varsKerDExact 1048575 1174468083 60:ℚ)-varsKerDUpperQ 1048575 ((1174468083:ℚ)-(11/2)*1048575) 59) / _ = _
  rw [sc_b2_66_src.1, show ((1174468083:ℚ)-(11/2)*1048575)=(((2337401841:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 2337401841 2 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 2337401841 2=617198549445439402007 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_66_qR : B6402ProfileSecant.vquotLbQ 1174468083 1 400 60 (441/80) = (1035771633512578803457/720575253184512000000) := by
  change ((varsKerDExact 1048575 1174468083 60:ℚ)-varsKerDUpperQ 1048575 ((1174468083:ℚ)-(441/80)*1048575) 59) / _ = _
  rw [sc_b2_66_src.1, show ((1174468083:ℚ)-(441/80)*1048575)=(((18699005013:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18699005013 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18699005013 16=39499797924433926207743 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_66 : Ticket := ⟨⟨1174468083,5780270,400,60,0,0,1,78065267,(11/2),(441/80)⟩,44,1458369843,1390,409730880,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_66_valid : soundScalarTicket 27000 sc_b2_66=true := by decide +kernel
private theorem sc_b2_66_slope : B6402EndpointBudget.slope sc_b2_66.plan=(4335598665787/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1174468083 1 400 60 (441/80)-B6402ProfileSecant.vquotLbQ 1174468083 1 400 60 (11/2))/(_-_)=_
  rw [sc_b2_66_qR,sc_b2_66_qL]; decide +kernel
private def sc_b2_66w : Weights := [(6,(3586469027729/32000)),(8,(42307296388188106227/5368709120000))]
private def sc_b2_66r : Row := ⟨[(0,(824061074003/8000)),(1,(349380784493/3200)),(2,(3586469027729/32000)),(3,(17871138148823/160000)),(22,(-42307296388188106227/5368709120000))],(258099450349268050101685683/3752996110336000000)⟩
private theorem sc_b2_66c0 : weightedCost sc_b2_66.plan sc_b2_66.d 0 78064967 5=16481221480060 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78064967+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_66_l0.1,sc_b2_66_l1.1,sc_b2_66_l0.2,sc_b2_66_l1.2]; decide +kernel
private theorem sc_b2_66c1 : weightedCost sc_b2_66.plan sc_b2_66.d 1 78064967 5=17469039224650 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78064967+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_66_l2.1,sc_b2_66_l3.1,sc_b2_66_l2.2,sc_b2_66_l3.2]; decide +kernel
private theorem sc_b2_66c2 : weightedCost sc_b2_66.plan sc_b2_66.d 2 78064967 5=17932345138645 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78064967+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_66_l4.1,sc_b2_66_l5.1,sc_b2_66_l4.2,sc_b2_66_l5.2]; decide +kernel
private theorem sc_b2_66c3 : weightedCost sc_b2_66.plan sc_b2_66.d 3 78064967 5=17871138148823 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78064967+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_66_l6.1,sc_b2_66_l7.1,sc_b2_66_l6.2,sc_b2_66_l7.2]; decide +kernel
private theorem sc_b2_66T : (sc_b2_66.plan.cap:ℚ)-sc_b2_66.plan.s*5=78064967 := by decide +kernel
private theorem sc_b2_66bound : B6402EndpointBudget.rhs sc_b2_66.plan 5=(258099450349268050101685683/3752996110336000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_66T]
  change (B6402ProfileSecant.vquotLbQ 1174468083 1 400 60 (11/2)-B6402EndpointBudget.slope sc_b2_66.plan*(11/2))*(78064967+1)+
    (5*(varsKerDExact 1048575 1168687813 59:ℚ)-1*((gMoment 1048575 1174468083 60:ℚ)-gMoment 1048575 1168687813 59))/_=_
  rw [sc_b2_66_qL,sc_b2_66_slope,sc_b2_66_cof.1,sc_b2_66_src.2,sc_b2_66_cof.2]; decide +kernel
private theorem sc_b2_66_val : target sc_b2_66.plan sc_b2_66.d 5=sc_b2_66r := by
  unfold target; dsimp only
  rw [sc_b2_66T,sc_b2_66bound,sc_b2_66_slope,sc_b2_66c0,sc_b2_66c1,sc_b2_66c2,sc_b2_66c3]; decide +kernel
private theorem sc_b2_66_prf : certifies 23 (slab2 (11/2) (441/80)) sc_b2_66w sc_b2_66r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_66 : Covers2 (11/2) (441/80) := leaf2 sc_b2_66 sc_b2_66_valid sc_b2_66w (BinaryRowFive.checked_as _ _ sc_b2_66_val sc_b2_66_prf)
private theorem sc_b2_67_src : varsKerDExact 1048575 1173891375 60=18856841718200 ∧ gMoment 1048575 1173891375 60=7397472698118080 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_cof : varsKerDExact 1048575 1168097998 59=18374489136567 ∧ gMoment 1048575 1168097998 59=7168473872319707 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_67_qL : B6402ProfileSecant.vquotLbQ 1173891375 1 400 60 (441/80) = (1034918328114295718017/720575253184512000000) := by
  change ((varsKerDExact 1048575 1173891375 60:ℚ)-varsKerDUpperQ 1048575 ((1173891375:ℚ)-(441/80)*1048575) 59) / _ = _
  rw [sc_b2_67_src.1, show ((1173891375:ℚ)-(441/80)*1048575)=(((18689777685:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18689777685 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18689777685 16=39459802295832589401983 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_67_qR : B6402ProfileSecant.vquotLbQ 1173891375 1 400 60 (221/40) = (258956774291299181353/180143813296128000000) := by
  change ((varsKerDExact 1048575 1173891375 60:ℚ)-varsKerDUpperQ 1048575 ((1173891375:ℚ)-(221/40)*1048575) 59) / _ = _
  rw [sc_b2_67_src.1, show ((1173891375:ℚ)-(221/40)*1048575)=(((9344783985:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9344783985 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9344783985 8=9864723381695422098647 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_67 : Ticket := ⟨⟨1173891375,5793377,400,60,0,0,1,78009125,(441/80),(221/40)⟩,44,1458579555,1391,410517300,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_67_valid : soundScalarTicket 27000 sc_b2_67=true := by decide +kernel
private theorem sc_b2_67_slope : B6402EndpointBudget.slope sc_b2_67.plan=(4333352649553/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1173891375 1 400 60 (221/40)-B6402ProfileSecant.vquotLbQ 1173891375 1 400 60 (441/80))/(_-_)=_
  rw [sc_b2_67_qR,sc_b2_67_qL]; decide +kernel
private def sc_b2_67w : Weights := [(6,(17919448703683/160000)),(8,(169019876417809477389/21474836480000))]
private def sc_b2_67r : Row := ⟨[(0,(257333885449/2500)),(1,(8728237996229/80000)),(2,(17919448703683/160000)),(3,(17858285729189/160000)),(22,(-169019876417809477389/21474836480000))],(4122424526827441951828734181/60047937765376000000)⟩
private theorem sc_b2_67c0 : weightedCost sc_b2_67.plan sc_b2_67.d 0 78008825 5=16469368668736 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78008825+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_67_l0.1,sc_b2_67_l1.1,sc_b2_67_l0.2,sc_b2_67_l1.2]; decide +kernel
private theorem sc_b2_67c1 : weightedCost sc_b2_67.plan sc_b2_67.d 1 78008825 5=17456475992458 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78008825+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_67_l2.1,sc_b2_67_l3.1,sc_b2_67_l2.2,sc_b2_67_l3.2]; decide +kernel
private theorem sc_b2_67c2 : weightedCost sc_b2_67.plan sc_b2_67.d 2 78008825 5=17919448703683 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78008825+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_67_l4.1,sc_b2_67_l5.1,sc_b2_67_l4.2,sc_b2_67_l5.2]; decide +kernel
private theorem sc_b2_67c3 : weightedCost sc_b2_67.plan sc_b2_67.d 3 78008825 5=17858285729189 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78008825+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_67_l6.1,sc_b2_67_l7.1,sc_b2_67_l6.2,sc_b2_67_l7.2]; decide +kernel
private theorem sc_b2_67T : (sc_b2_67.plan.cap:ℚ)-sc_b2_67.plan.s*5=78008825 := by decide +kernel
private theorem sc_b2_67bound : B6402EndpointBudget.rhs sc_b2_67.plan 5=(4122424526827441951828734181/60047937765376000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_67T]
  change (B6402ProfileSecant.vquotLbQ 1173891375 1 400 60 (441/80)-B6402EndpointBudget.slope sc_b2_67.plan*(441/80))*(78008825+1)+
    (5*(varsKerDExact 1048575 1168097998 59:ℚ)-1*((gMoment 1048575 1173891375 60:ℚ)-gMoment 1048575 1168097998 59))/_=_
  rw [sc_b2_67_qL,sc_b2_67_slope,sc_b2_67_cof.1,sc_b2_67_src.2,sc_b2_67_cof.2]; decide +kernel
private theorem sc_b2_67_val : target sc_b2_67.plan sc_b2_67.d 5=sc_b2_67r := by
  unfold target; dsimp only
  rw [sc_b2_67T,sc_b2_67bound,sc_b2_67_slope,sc_b2_67c0,sc_b2_67c1,sc_b2_67c2,sc_b2_67c3]; decide +kernel
private theorem sc_b2_67_prf : certifies 23 (slab2 (441/80) (221/40)) sc_b2_67w sc_b2_67r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_67 : Covers2 (441/80) (221/40) := leaf2 sc_b2_67 sc_b2_67_valid sc_b2_67w (BinaryRowFive.checked_as _ _ sc_b2_67_val sc_b2_67_prf)
private theorem sc_b2_68_src : varsKerDExact 1048575 1173314623 60=18837821660370 ∧ gMoment 1048575 1173314623 60=7386551436492950 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_cof : varsKerDExact 1048575 1167508138 59=18355453469577 ∧ gMoment 1048575 1167508138 59=7157604693748967 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_68_qL : B6402ProfileSecant.vquotLbQ 1173314623 1 400 60 (221/40) = (258739956483442030633/180143813296128000000) := by
  change ((varsKerDExact 1048575 1173314623 60:ℚ)-varsKerDUpperQ 1048575 ((1173314623:ℚ)-(221/40)*1048575) 59) / _ = _
  rw [sc_b2_68_src.1, show ((1173314623:ℚ)-(221/40)*1048575)=(((9340169969:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9340169969 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9340169969 8=9854728893448064017367 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_68_qR : B6402ProfileSecant.vquotLbQ 1173314623 1 400 60 (443/80) = (1035868123926236448937/720575253184512000000) := by
  change ((varsKerDExact 1048575 1173314623 60:ℚ)-varsKerDUpperQ 1048575 ((1173314623:ℚ)-(443/80)*1048575) 59) / _ = _
  rw [sc_b2_68_src.1, show ((1173314623:ℚ)-(443/80)*1048575)=(((18680130223:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18680130223 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18680130223 16=39418007275799787743063 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_68 : Ticket := ⟨⟨1173314623,5806485,400,60,0,0,1,78009125,(221/40),(443/80)⟩,44,1458789283,1391,411303780,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_68_valid : soundScalarTicket 27000 sc_b2_68=true := by decide +kernel
private theorem sc_b2_68_slope : B6402EndpointBudget.slope sc_b2_68.plan=(4331106465767/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1173314623 1 400 60 (443/80)-B6402ProfileSecant.vquotLbQ 1173314623 1 400 60 (221/40))/(_-_)=_
  rw [sc_b2_68_qR,sc_b2_68_qL]; decide +kernel
private def sc_b2_68w : Weights := [(6,(17919448703683/160000)),(8,(168932265337746429771/21474836480000))]
private def sc_b2_68r : Row := ⟨[(0,(257333885449/2500)),(1,(8728237996229/80000)),(2,(17919448703683/160000)),(3,(17858285729189/160000)),(22,(-168932265337746429771/21474836480000))],(4118140122246921236217228031/60047937765376000000)⟩
private theorem sc_b2_68c0 : weightedCost sc_b2_68.plan sc_b2_68.d 0 78008825 5=16469368668736 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78008825+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_68_l0.1,sc_b2_68_l1.1,sc_b2_68_l0.2,sc_b2_68_l1.2]; decide +kernel
private theorem sc_b2_68c1 : weightedCost sc_b2_68.plan sc_b2_68.d 1 78008825 5=17456475992458 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78008825+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_68_l2.1,sc_b2_68_l3.1,sc_b2_68_l2.2,sc_b2_68_l3.2]; decide +kernel
private theorem sc_b2_68c2 : weightedCost sc_b2_68.plan sc_b2_68.d 2 78008825 5=17919448703683 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78008825+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_68_l4.1,sc_b2_68_l5.1,sc_b2_68_l4.2,sc_b2_68_l5.2]; decide +kernel
private theorem sc_b2_68c3 : weightedCost sc_b2_68.plan sc_b2_68.d 3 78008825 5=17858285729189 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78008825+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_68_l6.1,sc_b2_68_l7.1,sc_b2_68_l6.2,sc_b2_68_l7.2]; decide +kernel
private theorem sc_b2_68T : (sc_b2_68.plan.cap:ℚ)-sc_b2_68.plan.s*5=78008825 := by decide +kernel
private theorem sc_b2_68bound : B6402EndpointBudget.rhs sc_b2_68.plan 5=(4118140122246921236217228031/60047937765376000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_68T]
  change (B6402ProfileSecant.vquotLbQ 1173314623 1 400 60 (221/40)-B6402EndpointBudget.slope sc_b2_68.plan*(221/40))*(78008825+1)+
    (5*(varsKerDExact 1048575 1167508138 59:ℚ)-1*((gMoment 1048575 1173314623 60:ℚ)-gMoment 1048575 1167508138 59))/_=_
  rw [sc_b2_68_qL,sc_b2_68_slope,sc_b2_68_cof.1,sc_b2_68_src.2,sc_b2_68_cof.2]; decide +kernel
private theorem sc_b2_68_val : target sc_b2_68.plan sc_b2_68.d 5=sc_b2_68r := by
  unfold target; dsimp only
  rw [sc_b2_68T,sc_b2_68bound,sc_b2_68_slope,sc_b2_68c0,sc_b2_68c1,sc_b2_68c2,sc_b2_68c3]; decide +kernel
private theorem sc_b2_68_prf : certifies 23 (slab2 (221/40) (443/80)) sc_b2_68w sc_b2_68r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_68 : Covers2 (221/40) (443/80) := leaf2 sc_b2_68 sc_b2_68_valid sc_b2_68w (BinaryRowFive.checked_as _ _ sc_b2_68_val sc_b2_68_prf)
private theorem sc_b2_69_src : varsKerDExact 1048575 1172737915 60=18818819131770 ∧ gMoment 1048575 1172737915 60=7375648999552610 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_cof : varsKerDExact 1048575 1166918323 59=18336423623156 ∧ gMoment 1048575 1166918323 59=7146741206510476 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_69_qL : B6402ProfileSecant.vquotLbQ 1172737915 1 400 60 (443/80) = (1035014721002573348137/720575253184512000000) := by
  change ((varsKerDExact 1048575 1172737915 60:ℚ)-varsKerDUpperQ 1048575 ((1172737915:ℚ)-(443/80)*1048575) 59) / _ = _
  rw [sc_b2_69_src.1, show ((1172737915:ℚ)-(443/80)*1048575)=(((18670902895:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18670902895 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18670902895 16=39378053098201477083863 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_69_qR : B6402ProfileSecant.vquotLbQ 1172737915 1 400 60 (111/20) = (64745159248234197577/45035953324032000000) := by
  change ((varsKerDExact 1048575 1172737915 60:ℚ)-varsKerDUpperQ 1048575 ((1172737915:ℚ)-(111/20)*1048575) 59) / _ = _
  rw [sc_b2_69_src.1, show ((1172737915:ℚ)-(111/20)*1048575)=(((4667673295:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 4667673295 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 4667673295 4=2461071579452018954423 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_69 : Ticket := ⟨⟨1172737915,5819592,400,60,0,0,1,78009125,(443/80),(111/20)⟩,44,1458998995,1391,412090200,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_69_valid : soundScalarTicket 27000 sc_b2_69=true := by decide +kernel
private theorem sc_b2_69_slope : B6402EndpointBudget.slope sc_b2_69.plan=(4328860449533/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1172737915 1 400 60 (111/20)-B6402ProfileSecant.vquotLbQ 1172737915 1 400 60 (443/80))/(_-_)=_
  rw [sc_b2_69_qR,sc_b2_69_qL]; decide +kernel
private def sc_b2_69w : Weights := [(6,(17919448703683/160000)),(8,(168844660792950789129/21474836480000))]
private def sc_b2_69r : Row := ⟨[(0,(257333885449/2500)),(1,(8728237996229/80000)),(2,(17919448703683/160000)),(3,(17858285729189/160000)),(22,(-168844660792950789129/21474836480000))],(2056974415278197588287824773/30023968882688000000)⟩
private theorem sc_b2_69c0 : weightedCost sc_b2_69.plan sc_b2_69.d 0 78008825 5=16469368668736 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78008825+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_69_l0.1,sc_b2_69_l1.1,sc_b2_69_l0.2,sc_b2_69_l1.2]; decide +kernel
private theorem sc_b2_69c1 : weightedCost sc_b2_69.plan sc_b2_69.d 1 78008825 5=17456475992458 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78008825+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_69_l2.1,sc_b2_69_l3.1,sc_b2_69_l2.2,sc_b2_69_l3.2]; decide +kernel
private theorem sc_b2_69c2 : weightedCost sc_b2_69.plan sc_b2_69.d 2 78008825 5=17919448703683 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78008825+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_69_l4.1,sc_b2_69_l5.1,sc_b2_69_l4.2,sc_b2_69_l5.2]; decide +kernel
private theorem sc_b2_69c3 : weightedCost sc_b2_69.plan sc_b2_69.d 3 78008825 5=17858285729189 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78008825+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_69_l6.1,sc_b2_69_l7.1,sc_b2_69_l6.2,sc_b2_69_l7.2]; decide +kernel
private theorem sc_b2_69T : (sc_b2_69.plan.cap:ℚ)-sc_b2_69.plan.s*5=78008825 := by decide +kernel
private theorem sc_b2_69bound : B6402EndpointBudget.rhs sc_b2_69.plan 5=(2056974415278197588287824773/30023968882688000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_69T]
  change (B6402ProfileSecant.vquotLbQ 1172737915 1 400 60 (443/80)-B6402EndpointBudget.slope sc_b2_69.plan*(443/80))*(78008825+1)+
    (5*(varsKerDExact 1048575 1166918323 59:ℚ)-1*((gMoment 1048575 1172737915 60:ℚ)-gMoment 1048575 1166918323 59))/_=_
  rw [sc_b2_69_qL,sc_b2_69_slope,sc_b2_69_cof.1,sc_b2_69_src.2,sc_b2_69_cof.2]; decide +kernel
private theorem sc_b2_69_val : target sc_b2_69.plan sc_b2_69.d 5=sc_b2_69r := by
  unfold target; dsimp only
  rw [sc_b2_69T,sc_b2_69bound,sc_b2_69_slope,sc_b2_69c0,sc_b2_69c1,sc_b2_69c2,sc_b2_69c3]; decide +kernel
private theorem sc_b2_69_prf : certifies 23 (slab2 (443/80) (111/20)) sc_b2_69w sc_b2_69r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_69 : Covers2 (443/80) (111/20) := leaf2 sc_b2_69 sc_b2_69_valid sc_b2_69w (BinaryRowFive.checked_as _ _ sc_b2_69_val sc_b2_69_prf)
private theorem sc_b2_70_src : varsKerDExact 1048575 1172161207 60=18799821044321 ∧ gMoment 1048575 1172161207 60=7364751527819088 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_cof : varsKerDExact 1048575 1166328508 59=18317407103112 ∧ gMoment 1048575 1166328508 59=7135892551219337 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_70_qL : B6402ProfileSecant.vquotLbQ 1172161207 1 400 60 (111/20) = (12938224470120686741/9007190664806400000) := by
  change ((varsKerDExact 1048575 1172161207 60:ℚ)-varsKerDUpperQ 1048575 ((1172161207:ℚ)-(111/20)*1048575) 59) / _ = _
  rw [sc_b2_70_src.1, show ((1172161207:ℚ)-(111/20)*1048575)=(((4665366463:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 4665366463 4 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 4665366463 4=2458575738647654815895 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_70_qR : B6402ProfileSecant.vquotLbQ 1172161207 1 400 60 (89/16) = (207193062711106847813/144115050636902400000) := by
  change ((varsKerDExact 1048575 1172161207 60:ℚ)-varsKerDUpperQ 1048575 ((1172161207:ℚ)-(89/16)*1048575) 59) / _ = _
  rw [sc_b2_70_src.1, show ((1172161207:ℚ)-(89/16)*1048575)=(((18661256137:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18661256137 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18661256137 16=39336304462416597754535 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_70 : Ticket := ⟨⟨1172161207,5832699,400,60,0,0,1,78009125,(111/20),(89/16)⟩,44,1459208707,1391,412876620,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_70_valid : soundScalarTicket 27000 sc_b2_70=true := by decide +kernel
private theorem sc_b2_70_slope : B6402EndpointBudget.slope sc_b2_70.plan=(4326614433299/42949672960000) := by
  change (B6402ProfileSecant.vquotLbQ 1172161207 1 400 60 (89/16)-B6402ProfileSecant.vquotLbQ 1172161207 1 400 60 (111/20))/(_-_)=_
  rw [sc_b2_70_qR,sc_b2_70_qL]; decide +kernel
private def sc_b2_70w : Weights := [(6,(17919448703683/160000)),(8,(168757056248155148487/21474836480000))]
private def sc_b2_70r : Row := ⟨[(0,(257333885449/2500)),(1,(8728237996229/80000)),(2,(17919448703683/160000)),(3,(17858285729189/160000)),(22,(-168757056248155148487/21474836480000))],(410968787606321537576950247/6004793776537600000)⟩
private theorem sc_b2_70c0 : weightedCost sc_b2_70.plan sc_b2_70.d 0 78008825 5=16469368668736 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78008825+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_70_l0.1,sc_b2_70_l1.1,sc_b2_70_l0.2,sc_b2_70_l1.2]; decide +kernel
private theorem sc_b2_70c1 : weightedCost sc_b2_70.plan sc_b2_70.d 1 78008825 5=17456475992458 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78008825+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_70_l2.1,sc_b2_70_l3.1,sc_b2_70_l2.2,sc_b2_70_l3.2]; decide +kernel
private theorem sc_b2_70c2 : weightedCost sc_b2_70.plan sc_b2_70.d 2 78008825 5=17919448703683 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78008825+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_70_l4.1,sc_b2_70_l5.1,sc_b2_70_l4.2,sc_b2_70_l5.2]; decide +kernel
private theorem sc_b2_70c3 : weightedCost sc_b2_70.plan sc_b2_70.d 3 78008825 5=17858285729189 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78008825+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_70_l6.1,sc_b2_70_l7.1,sc_b2_70_l6.2,sc_b2_70_l7.2]; decide +kernel
private theorem sc_b2_70T : (sc_b2_70.plan.cap:ℚ)-sc_b2_70.plan.s*5=78008825 := by decide +kernel
private theorem sc_b2_70bound : B6402EndpointBudget.rhs sc_b2_70.plan 5=(410968787606321537576950247/6004793776537600000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_70T]
  change (B6402ProfileSecant.vquotLbQ 1172161207 1 400 60 (111/20)-B6402EndpointBudget.slope sc_b2_70.plan*(111/20))*(78008825+1)+
    (5*(varsKerDExact 1048575 1166328508 59:ℚ)-1*((gMoment 1048575 1172161207 60:ℚ)-gMoment 1048575 1166328508 59))/_=_
  rw [sc_b2_70_qL,sc_b2_70_slope,sc_b2_70_cof.1,sc_b2_70_src.2,sc_b2_70_cof.2]; decide +kernel
private theorem sc_b2_70_val : target sc_b2_70.plan sc_b2_70.d 5=sc_b2_70r := by
  unfold target; dsimp only
  rw [sc_b2_70T,sc_b2_70bound,sc_b2_70_slope,sc_b2_70c0,sc_b2_70c1,sc_b2_70c2,sc_b2_70c3]; decide +kernel
private theorem sc_b2_70_prf : certifies 23 (slab2 (111/20) (89/16)) sc_b2_70w sc_b2_70r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_70 : Covers2 (111/20) (89/16) := leaf2 sc_b2_70 sc_b2_70_valid sc_b2_70w (BinaryRowFive.checked_as _ _ sc_b2_70_val sc_b2_70_prf)
private theorem sc_b2_71_src : varsKerDExact 1048575 1171584499 60=18780836105315 ∧ gMoment 1048575 1171584499 60=7353868756044840 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_cof : varsKerDExact 1048575 1165738693 59=18298398744468 ∧ gMoment 1048575 1165738693 59=7125052971714690 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l0 : rankKerD 488 60=13580186 ∧ localMoment 488 60=4688704183 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l1 : rankKerD 488 59=13369064 ∧ localMoment 488 59=4611164827 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l2 : rankKerD 444 60=11177060 ∧ localMoment 444 60=3531627955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l3 : rankKerD 443 59=10953284 ∧ localMoment 443 59=3449807017 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l4 : rankKerD 400 60=9008190 ∧ localMoment 400 60=2582571055 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l5 : rankKerD 398 59=8778479 ∧ localMoment 398 59=2501953057 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l6 : rankKerD 356 60=7073576 ∧ localMoment 356 60=1820918955 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_l7 : rankKerD 353 59=6844649 ∧ localMoment 353 59=1745915197 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_71_qL : B6402ProfileSecant.vquotLbQ 1171584499 1 400 60 (89/16) = (1035108234504368723161/720575253184512000000) := by
  change ((varsKerDExact 1048575 1171584499 60:ℚ)-varsKerDUpperQ 1048575 ((1171584499:ℚ)-(89/16)*1048575) 59) / _ = _
  rw [sc_b2_71_src.1, show ((1171584499:ℚ)-(89/16)*1048575)=(((18652028809:ℤ):ℚ)/((16:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 18652028809 16 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 18652028809 16=39296391734275255980839 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_71_qR : B6402ProfileSecant.vquotLbQ 1171584499 1 400 60 (223/40) = (259003779856738377409/180143813296128000000) := by
  change ((varsKerDExact 1048575 1171584499 60:ℚ)-varsKerDUpperQ 1048575 ((1171584499:ℚ)-(223/40)*1048575) 59) / _ = _
  rw [sc_b2_71_src.1, show ((1171584499:ℚ)-(223/40)*1048575)=(((9325909547:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 59 (by decide) 9325909547 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 59 9325909547 8=9823871212338167798591 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_71 : Ticket := ⟨⟨1171584499,5845806,400,60,0,0,1,78009125,(89/16),(223/40)⟩,44,1459418419,1391,413663040,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_71_valid : soundScalarTicket 27000 sc_b2_71=true := by decide +kernel
private theorem sc_b2_71_slope : B6402EndpointBudget.slope sc_b2_71.plan=(864873683413/8589934592000) := by
  change (B6402ProfileSecant.vquotLbQ 1171584499 1 400 60 (223/40)-B6402ProfileSecant.vquotLbQ 1171584499 1 400 60 (89/16))/(_-_)=_
  rw [sc_b2_71_qR,sc_b2_71_qL]; decide +kernel
private def sc_b2_71w : Weights := [(6,(17919448703683/160000)),(8,(33733890340671901569/4294967296000))]
private def sc_b2_71r : Row := ⟨[(0,(257333885449/2500)),(1,(8728237996229/80000)),(2,(17919448703683/160000)),(3,(17858285729189/160000)),(22,(-33733890340671901569/4294967296000))],(4105478811614299046920975603/60047937765376000000)⟩
private theorem sc_b2_71c0 : weightedCost sc_b2_71.plan sc_b2_71.d 0 78008825 5=16469368668736 := by
  change ((rankKerD 488 60:ℚ)-rankKerD 488 59)*(78008825+1)+5*(rankKerD 488 59:ℚ)-1*((localMoment 488 60:ℚ)-localMoment 488 59)=_
  rw [sc_b2_71_l0.1,sc_b2_71_l1.1,sc_b2_71_l0.2,sc_b2_71_l1.2]; decide +kernel
private theorem sc_b2_71c1 : weightedCost sc_b2_71.plan sc_b2_71.d 1 78008825 5=17456475992458 := by
  change ((rankKerD 444 60:ℚ)-rankKerD 443 59)*(78008825+1)+5*(rankKerD 443 59:ℚ)-1*((localMoment 444 60:ℚ)-localMoment 443 59)=_
  rw [sc_b2_71_l2.1,sc_b2_71_l3.1,sc_b2_71_l2.2,sc_b2_71_l3.2]; decide +kernel
private theorem sc_b2_71c2 : weightedCost sc_b2_71.plan sc_b2_71.d 2 78008825 5=17919448703683 := by
  change ((rankKerD 400 60:ℚ)-rankKerD 398 59)*(78008825+1)+5*(rankKerD 398 59:ℚ)-1*((localMoment 400 60:ℚ)-localMoment 398 59)=_
  rw [sc_b2_71_l4.1,sc_b2_71_l5.1,sc_b2_71_l4.2,sc_b2_71_l5.2]; decide +kernel
private theorem sc_b2_71c3 : weightedCost sc_b2_71.plan sc_b2_71.d 3 78008825 5=17858285729189 := by
  change ((rankKerD 356 60:ℚ)-rankKerD 353 59)*(78008825+1)+5*(rankKerD 353 59:ℚ)-1*((localMoment 356 60:ℚ)-localMoment 353 59)=_
  rw [sc_b2_71_l6.1,sc_b2_71_l7.1,sc_b2_71_l6.2,sc_b2_71_l7.2]; decide +kernel
private theorem sc_b2_71T : (sc_b2_71.plan.cap:ℚ)-sc_b2_71.plan.s*5=78008825 := by decide +kernel
private theorem sc_b2_71bound : B6402EndpointBudget.rhs sc_b2_71.plan 5=(4105478811614299046920975603/60047937765376000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_71T]
  change (B6402ProfileSecant.vquotLbQ 1171584499 1 400 60 (89/16)-B6402EndpointBudget.slope sc_b2_71.plan*(89/16))*(78008825+1)+
    (5*(varsKerDExact 1048575 1165738693 59:ℚ)-1*((gMoment 1048575 1171584499 60:ℚ)-gMoment 1048575 1165738693 59))/_=_
  rw [sc_b2_71_qL,sc_b2_71_slope,sc_b2_71_cof.1,sc_b2_71_src.2,sc_b2_71_cof.2]; decide +kernel
private theorem sc_b2_71_val : target sc_b2_71.plan sc_b2_71.d 5=sc_b2_71r := by
  unfold target; dsimp only
  rw [sc_b2_71T,sc_b2_71bound,sc_b2_71_slope,sc_b2_71c0,sc_b2_71c1,sc_b2_71c2,sc_b2_71c3]; decide +kernel
private theorem sc_b2_71_prf : certifies 23 (slab2 (89/16) (223/40)) sc_b2_71w sc_b2_71r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_71 : Covers2 (89/16) (223/40) := leaf2 sc_b2_71 sc_b2_71_valid sc_b2_71w (BinaryRowFive.checked_as _ _ sc_b2_71_val sc_b2_71_prf)
private theorem sc_b2_72_src : varsKerDExact 1048575 2340862167 120=149219827956478 ∧ gMoment 1048575 2340862167 120=116823915775354148 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_cof : varsKerDExact 1048575 2334990147 119=147287287825479 ∧ gMoment 1048575 2334990147 119=114988450158945302 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l0 : rankKerD 976 120=108105236 ∧ localMoment 976 120=74702541570 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l1 : rankKerD 976 119=107261664 ∧ localMoment 976 119=74082334810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l2 : rankKerD 888 120=88967656 ∧ localMoment 888 120=56266445738 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l3 : rankKerD 887 119=88072552 ∧ localMoment 887 119=55610983958 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l4 : rankKerD 800 120=71696380 ∧ localMoment 800 120=41144905810 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l5 : rankKerD 798 119=70776559 ∧ localMoment 798 119=40498026212 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l6 : rankKerD 712 120=56291408 ∧ localMoment 712 120=29009452282 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_l7 : rankKerD 709 119=55373685 ∧ localMoment 709 119=28406486390 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem sc_b2_72_qL : B6402ProfileSecant.vquotLbQ 2340862167 1 800 120 (223/40) = (207138885956080016437/144115050636902400000) := by
  change ((varsKerDExact 1048575 2340862167 120:ℚ)-varsKerDUpperQ 1048575 ((2340862167:ℚ)-(223/40)*1048575) 119) / _ = _
  rw [sc_b2_72_src.1, show ((2340862167:ℚ)-(223/40)*1048575)=(((18680130891:ℤ):ℚ)/((8:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 18680130891 8 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 18680130891 8=79076014293145126369015 := by decide +kernel
  rw [atom]; decide +kernel
private theorem sc_b2_72_qR : B6402ProfileSecant.vquotLbQ 2340862167 1 800 120 (28/5) = (3242242449313106677/2251797666201600000) := by
  change ((varsKerDExact 1048575 2340862167 120:ℚ)-varsKerDUpperQ 1048575 ((2340862167:ℚ)-(28/5)*1048575) 119) / _ = _
  rw [sc_b2_72_src.1, show ((2340862167:ℚ)-(28/5)*1048575)=(((2334990147:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 119 (by decide) 2334990147 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 119 2334990147 1=1235534236549145817415 := by decide +kernel
  rw [atom]; decide +kernel
private def sc_b2_72 : Ticket := ⟨⟨2340862167,5872020,800,120,0,0,1,38969530,(223/40),(28/5)⟩,88,2919675687,2784,830471760,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
private theorem sc_b2_72_valid : soundScalarTicket 27000 sc_b2_72=true := by decide +kernel
private theorem sc_b2_72_slope : B6402EndpointBudget.slope sc_b2_72.plan=(8693484013037/85899345920000) := by
  change (B6402ProfileSecant.vquotLbQ 2340862167 1 800 120 (28/5)-B6402ProfileSecant.vquotLbQ 2340862167 1 800 120 (223/40))/(_-_)=_
  rw [sc_b2_72_qR,sc_b2_72_qL]; decide +kernel
private def sc_b2_72w : Weights := [(6,(8961037021137/160000)),(8,(338775778653641953447/85899345920000))]
private def sc_b2_72r : Row := ⟨[(0,(8218253790773/160000)),(1,(8720257728701/160000)),(2,(8961037021137/160000)),(3,(17881179083323/320000)),(22,(-338775778653641953447/85899345920000))],(153224849470156354537368487/4503595332403200000)⟩
private theorem sc_b2_72c0 : weightedCost sc_b2_72.plan sc_b2_72.d 0 38968930 5=32873015163092 := by
  change ((rankKerD 976 120:ℚ)-rankKerD 976 119)*(38968930+1)+5*(rankKerD 976 119:ℚ)-1*((localMoment 976 120:ℚ)-localMoment 976 119)=_
  rw [sc_b2_72_l0.1,sc_b2_72_l1.1,sc_b2_72_l0.2,sc_b2_72_l1.2]; decide +kernel
private theorem sc_b2_72c1 : weightedCost sc_b2_72.plan sc_b2_72.d 1 38968930 5=34881030914804 := by
  change ((rankKerD 888 120:ℚ)-rankKerD 887 119)*(38968930+1)+5*(rankKerD 887 119:ℚ)-1*((localMoment 888 120:ℚ)-localMoment 887 119)=_
  rw [sc_b2_72_l2.1,sc_b2_72_l3.1,sc_b2_72_l2.2,sc_b2_72_l3.2]; decide +kernel
private theorem sc_b2_72c2 : weightedCost sc_b2_72.plan sc_b2_72.d 2 38968930 5=35844148084548 := by
  change ((rankKerD 800 120:ℚ)-rankKerD 798 119)*(38968930+1)+5*(rankKerD 798 119:ℚ)-1*((localMoment 800 120:ℚ)-localMoment 798 119)=_
  rw [sc_b2_72_l4.1,sc_b2_72_l5.1,sc_b2_72_l4.2,sc_b2_72_l5.2]; decide +kernel
private theorem sc_b2_72c3 : weightedCost sc_b2_72.plan sc_b2_72.d 3 38968930 5=35762358166646 := by
  change ((rankKerD 712 120:ℚ)-rankKerD 709 119)*(38968930+1)+5*(rankKerD 709 119:ℚ)-1*((localMoment 712 120:ℚ)-localMoment 709 119)=_
  rw [sc_b2_72_l6.1,sc_b2_72_l7.1,sc_b2_72_l6.2,sc_b2_72_l7.2]; decide +kernel
private theorem sc_b2_72T : (sc_b2_72.plan.cap:ℚ)-sc_b2_72.plan.s*5=38968930 := by decide +kernel
private theorem sc_b2_72bound : B6402EndpointBudget.rhs sc_b2_72.plan 5=(153224849470156354537368487/4503595332403200000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [sc_b2_72T]
  change (B6402ProfileSecant.vquotLbQ 2340862167 1 800 120 (223/40)-B6402EndpointBudget.slope sc_b2_72.plan*(223/40))*(38968930+1)+
    (5*(varsKerDExact 1048575 2334990147 119:ℚ)-1*((gMoment 1048575 2340862167 120:ℚ)-gMoment 1048575 2334990147 119))/_=_
  rw [sc_b2_72_qL,sc_b2_72_slope,sc_b2_72_cof.1,sc_b2_72_src.2,sc_b2_72_cof.2]; decide +kernel
private theorem sc_b2_72_val : target sc_b2_72.plan sc_b2_72.d 5=sc_b2_72r := by
  unfold target; dsimp only
  rw [sc_b2_72T,sc_b2_72bound,sc_b2_72_slope,sc_b2_72c0,sc_b2_72c1,sc_b2_72c2,sc_b2_72c3]; decide +kernel
private theorem sc_b2_72_prf : certifies 23 (slab2 (223/40) (28/5)) sc_b2_72w sc_b2_72r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem cover_sc_b2_72 : Covers2 (223/40) (28/5) := leaf2 sc_b2_72 sc_b2_72_valid sc_b2_72w (BinaryRowFive.checked_as _ _ sc_b2_72_val sc_b2_72_prf)
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
end Sec_sc_b2_60

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
theorem scalarCover1a : Covers1a (5242874/1048575) (5512000/1048575) := (join1a (join1a (join1a (join1a (join1a (join1a cover_sc_b1a_0 cover_sc_b1a_1) (join1a cover_sc_b1a_2 cover_sc_b1a_3)) (join1a (join1a cover_sc_b1a_4 cover_sc_b1a_5) (join1a cover_sc_b1a_6 cover_sc_b1a_7))) (join1a (join1a (join1a cover_sc_b1a_8 cover_sc_b1a_9) (join1a cover_sc_b1a_10 cover_sc_b1a_11)) (join1a (join1a cover_sc_b1a_12 cover_sc_b1a_13) (join1a cover_sc_b1a_14 cover_sc_b1a_15)))) (join1a (join1a (join1a (join1a cover_sc_b1a_16 cover_sc_b1a_17) (join1a cover_sc_b1a_18 cover_sc_b1a_19)) (join1a (join1a cover_sc_b1a_20 cover_sc_b1a_21) (join1a cover_sc_b1a_22 cover_sc_b1a_23))) (join1a (join1a (join1a cover_sc_b1a_24 cover_sc_b1a_25) (join1a cover_sc_b1a_26 cover_sc_b1a_27)) (join1a (join1a cover_sc_b1a_28 cover_sc_b1a_29) (join1a cover_sc_b1a_30 cover_sc_b1a_31))))) (join1a (join1a (join1a (join1a (join1a cover_sc_b1a_32 cover_sc_b1a_33) (join1a cover_sc_b1a_34 cover_sc_b1a_35)) (join1a (join1a cover_sc_b1a_36 cover_sc_b1a_37) (join1a cover_sc_b1a_38 cover_sc_b1a_39))) (join1a (join1a (join1a cover_sc_b1a_40 cover_sc_b1a_41) (join1a cover_sc_b1a_42 cover_sc_b1a_43)) (join1a (join1a cover_sc_b1a_44 cover_sc_b1a_45) (join1a cover_sc_b1a_46 cover_sc_b1a_47)))) (join1a (join1a (join1a (join1a cover_sc_b1a_48 cover_sc_b1a_49) (join1a cover_sc_b1a_50 cover_sc_b1a_51)) (join1a (join1a cover_sc_b1a_52 cover_sc_b1a_53) (join1a cover_sc_b1a_54 cover_sc_b1a_55))) (join1a (join1a (join1a cover_sc_b1a_56 cover_sc_b1a_57) (join1a cover_sc_b1a_58 cover_sc_b1a_59)) (join1a (join1a cover_sc_b1a_60 cover_sc_b1a_61) (join1a cover_sc_b1a_62 (join1a cover_sc_b1a_63 cover_sc_b1a_64)))))))
theorem scalarCover1b : Covers1b (5512000/1048575) (28/5) := (join1b (join1b cover_sc_b1b_0 cover_sc_b1b_1) (join1b cover_sc_b1b_2 cover_sc_b1b_3))
theorem scalarCover2 : Covers2 (5242874/1048575) (28/5) := (join2 (join2 (join2 (join2 (join2 (join2 cover_sc_b2_0 cover_sc_b2_1) (join2 cover_sc_b2_2 cover_sc_b2_3)) (join2 (join2 cover_sc_b2_4 cover_sc_b2_5) (join2 cover_sc_b2_6 (join2 cover_sc_b2_7 cover_sc_b2_8)))) (join2 (join2 (join2 cover_sc_b2_9 cover_sc_b2_10) (join2 cover_sc_b2_11 cover_sc_b2_12)) (join2 (join2 cover_sc_b2_13 cover_sc_b2_14) (join2 cover_sc_b2_15 (join2 cover_sc_b2_16 cover_sc_b2_17))))) (join2 (join2 (join2 (join2 cover_sc_b2_18 cover_sc_b2_19) (join2 cover_sc_b2_20 cover_sc_b2_21)) (join2 (join2 cover_sc_b2_22 cover_sc_b2_23) (join2 cover_sc_b2_24 (join2 cover_sc_b2_25 cover_sc_b2_26)))) (join2 (join2 (join2 cover_sc_b2_27 cover_sc_b2_28) (join2 cover_sc_b2_29 cover_sc_b2_30)) (join2 (join2 cover_sc_b2_31 cover_sc_b2_32) (join2 cover_sc_b2_33 (join2 cover_sc_b2_34 cover_sc_b2_35)))))) (join2 (join2 (join2 (join2 (join2 cover_sc_b2_36 cover_sc_b2_37) (join2 cover_sc_b2_38 cover_sc_b2_39)) (join2 (join2 cover_sc_b2_40 cover_sc_b2_41) (join2 cover_sc_b2_42 (join2 cover_sc_b2_43 cover_sc_b2_44)))) (join2 (join2 (join2 cover_sc_b2_45 cover_sc_b2_46) (join2 cover_sc_b2_47 cover_sc_b2_48)) (join2 (join2 cover_sc_b2_49 cover_sc_b2_50) (join2 cover_sc_b2_51 (join2 cover_sc_b2_52 cover_sc_b2_53))))) (join2 (join2 (join2 (join2 cover_sc_b2_54 cover_sc_b2_55) (join2 cover_sc_b2_56 cover_sc_b2_57)) (join2 (join2 cover_sc_b2_58 cover_sc_b2_59) (join2 cover_sc_b2_60 (join2 cover_sc_b2_61 cover_sc_b2_62)))) (join2 (join2 (join2 cover_sc_b2_63 cover_sc_b2_64) (join2 cover_sc_b2_65 (join2 cover_sc_b2_66 cover_sc_b2_67))) (join2 (join2 cover_sc_b2_68 cover_sc_b2_69) (join2 cover_sc_b2_70 (join2 cover_sc_b2_71 cover_sc_b2_72)))))))
end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
