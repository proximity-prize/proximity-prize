import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.EvenRows74
import ProximityPrize.SubmissionBinaryLower.EvenSite74
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower
private def KH:=Int.Internal.Linear.Expr.add
private def AGA:=Int.Internal.Linear.Expr.num
private def AQq:=Int.Internal.Linear.Expr.var
private def OQ:=Int.Internal.Linear.Expr.mulL
private def Kr:=ugQ.Lh.le
private def Mu:=ugQ.Lh.alt
private def Kh:=@Lean.RArray.branch ugQ.Lh
private def Ly:=@Lean.RArray.leaf ugQ.Lh
private def Kt:=AGA 0
private def AN4:=AQq 1
private def BCt:=Kr Kt AN4
private def Arx:=Ly BCt
private def AiZ:=AQq 0
private def AUL:=OQ (-1) AN4
private def BMT:=KH AiZ AUL
private def A1t:=Kr Kt BMT
private def AuA:=Ly A1t
private def AyL:=Kh 1 Arx AuA
private def APl:=OQ (-1) AiZ
private def AVD:=AQq 2
private def AR9:=OQ (-1) AVD
private def Bh0:=KH APl AR9
private def Aky:=AGA 1
private def A43:=KH Bh0 Aky
private def ATo:=Kr Kt A43
private def BAA:=Ly ATo
private def AwF:=AQq 4
private def A4M:=Kr Kt AwF
private def AaT:=Ly A4M
private def A1u:=AQq 5
private def BkM:=OQ (-1) A1u
private def BVK:=KH BkM Aky
private def AmL:=Kr Kt BVK
private def AJ2:=Ly AmL
private def Aw5:=OQ 3 AiZ
private def B9n:=KH Aw5 AUL
private def BCu:=OQ (-4) AVD
private def BpT:=KH B9n BCu
private def AZ2:=AQq 3
private def AwG:=OQ 2 AZ2
private def Axh:=KH BpT AwG
private def AuB:=AQq 6
private def Ae5:=OQ (-1) AuB
private def AuC:=KH Axh Ae5
private def BXX:=Kr Kt AuC
private def Aqc:=Ly BXX
private def ASm:=AQq 10
private def AsR:=OQ (-1) ASm
private def BIu:=AQq 19
private def BSO:=OQ 32 BIu
private def BQw:=KH AsR BSO
private def APU:=Kr Kt BQw
private def APm:=Ly APU
private def BHL:=AQq 8
private def BVL:=AQq 14
private def BNh:=OQ (-64) BVL
private def Aad:=KH BHL BNh
private def BLI:=Kr Kt Aad
private def BD1:=Ly BLI
private def BSP:=OQ 2 BVL
private def Bfv:=OQ (-1) BIu
private def B5h:=KH BSP Bfv
private def AXJ:=KH B5h Aky
private def Bfw:=Kr Kt AXJ
private def Bfx:=Ly Bfw
private def AmK:=Kh 8 BD1 Bfx
private def CXi:=Kh 7 APm AmK
private def AwE:=OQ (-1) AwF
private def ATc:=KH AZ2 AwE
private def BvS:=KH ATc AuB
private def A1v:=AQq 15
private def C8B:=OQ (-16) A1v
private def A5l:=KH BvS C8B
private def BdS:=Kr Kt A5l
private def BNi:=Ly BdS
private def BPN:=OQ (-1) AZ2
private def Byd:=KH BPN AwF
private def A7V:=KH Byd Ae5
private def BPO:=OQ 16 A1v
private def AwH:=KH A7V BPO
private def BIv:=Kr Kt AwH
private def BQx:=Ly BIv
private def AUx:=Kh 10 BNi BQx
private def Apx:=AQq 11
private def BA4:=OQ (-1) Apx
private def BPP:=KH AwF BA4
private def Aw6:=Kr Kt BPP
private def BXY:=Ly Aw6
private def AtM:=AQq 7
private def BNj:=OQ (-1) AtM
private def CNP:=KH AiZ BNj
private def B9p:=OQ 2 Apx
private def BAC:=KH CNP B9p
private def BAD:=KH BAC Aky
private def AKo:=Kr Kt BAD
private def BLJ:=Ly AKo
private def B1w:=Kh 11 AUx (Kh 12 BXY BLJ)
private def BSQ:=KH BkM Apx
private def AUV:=AQq 17
private def Cdj:=OQ (-2) AUV
private def Aft:=KH BSQ Cdj
private def CDZ:=Kr Kt Aft
private def Bye:=Ly CDZ
private def CXk:=KH A1u BA4
private def CXl:=OQ 2 AUV
private def BbO:=KH CXk CXl
private def Byf:=Kr Kt BbO
private def BPQ:=Ly Byf
private def BE1:=AQq 12
private def CDa:=Kr Kt BE1
private def B1x:=Ly CDa
private def BVM:=KH AuB BNj
private def Bfz:=KH BVM AsR
private def B1y:=KH Bfz Apx
private def BVN:=KH B1y BE1
private def Aaz:=KH BVN Aky
private def CDb:=Kr Kt Aaz
private def A4N:=Ly CDb
private def APe:=AQq 13
private def DGU:=OQ (-2) APe
private def DGV:=KH AtM DGU
private def BPR:=Kr Kt DGV
private def BGJ:=Ly BPR
private def CXj:=Kh 16 B1x (Kh 17 A4N BGJ)
private def Afs:=Kr Kt AsR
private def CSG:=Ly Afs
private def Bm0:=AQq 9
private def AWz:=Kr Kt Bm0
private def BAB:=Ly AWz
private def Bfy:=OQ 2 AiZ
private def B9o:=OQ (-2) AuB
private def A2q:=KH Bfy B9o
private def Bh2:=KH A2q AtM
private def CrA:=Kr Kt Bh2
private def BkN:=Kr Kt AR9
private def Avk:=Kr Kt BkM
private def Aeq:=Mu BkN Avk
private def BPS:=Ly Aeq
private def BB3:=AGA (-2)
private def CDc:=KH AwF BB3
private def BY8:=Kr Kt CDc
private def Byh:=Mu BkN BY8
private def ACf:=OQ (-1808) AiZ
private def CSI:=OQ 592 AN4
private def B5i:=KH ACf CSI
private def CrB:=OQ 1216 AVD
private def Cjx:=KH B5i CrB
private def B5j:=OQ (-369) AZ2
private def CSJ:=KH Cjx B5j
private def CrC:=OQ (-239) AwF
private def CDd:=KH CSJ CrC
private def B1z:=OQ 592 A1u
private def BkO:=KH CDd B1z
private def Cdm:=OQ 223 AuB
private def B10:=KH BkO Cdm
private def Byi:=OQ (-94) BHL
private def CNR:=KH B10 Byi
private def BpU:=OQ (-592) Bm0
private def BLK:=KH CNR BpU
private def CDe:=OQ 256 ASm
private def CHj:=KH BLK CDe
private def CHk:=OQ (-608) Apx
private def CDf:=KH CHj CHk
private def CzE:=OQ (-256) BE1
private def Bh3:=KH CDf CzE
private def A4O:=OQ 624 APe
private def BvT:=KH Bh3 A4O
private def Apy:=AGA (-1)
private def B5k:=KH BvT Apy
private def CDg:=Kr Kt B5k
private def BdU:=Kr Kt BHL
private def BY9:=OQ (-1) BHL
private def Cdn:=KH BY9 Apy
private def C8C:=Kr Kt Cdn
private def CzF:=Mu BdU C8C
private def Cdo:=Ly CzF
private def CNS:=KH AtM Apy
private def CrD:=Kr Kt CNS
private def Cjy:=Kr Kt BNj
private def CrE:=Mu CrD Cjy
private def BvU:=Ly CrE
private def Cjz:=KH APe Apy
private def CNT:=Kr Kt Cjz
private def BdV:=OQ (-1) APe
private def CXm:=Kr Kt BdV
private def CSH:=Mu CNT CXm
private def Bh1:=Ly CSH
private def Cdk:=KH AwF Apy
private def Cdl:=Kr Kt Cdk
private def CNQ:=Kr Kt AwE
private def Cq9:=Mu Cdl CNQ
private def BdT:=Ly Cq9
private def Byg:=KH A1u Apy
private def BSR:=Kr Kt Byg
private def CzG:=Mu BSR Avk
private def AON:=Ly CzG
private def Cj1:=KH AZ2 Apy
private def C8D:=Kr Kt Cj1
private def Cj2:=Kr Kt BPN
private def B9q:=Mu C8D Cj2
private def B5l:=Ly B9q
private def CzH:=KH AuB Apy
private def A8X:=Kr Kt CzH
private def DGW:=Kr Kt Ae5
private def CSL:=Mu A8X DGW
private def Bm1:=Ly CSL
private def CXo:=KH Apx Apy
private def C8E:=Kr Kt CXo
private def DRH:=Kr Kt BA4
private def Dcp:=Mu C8E DRH
private def BZA:=Ly Dcp
private def CDh:=KH A1v Apy
private def DGX:=Kr Kt CDh
private def CSM:=OQ (-1) A1v
private def DGY:=Kr Kt CSM
private def BNk:=Mu DGX DGY
private def BvV:=Ly BNk
private def Cj3:=KH AiZ Apx
private def DGZ:=KH Cj3 BdV
private def DRI:=Kr Kt DGZ
private def B5m:=KH APl BA4
private def Cdp:=KH B5m APe
private def C8F:=KH Cdp Apy
private def CrH:=Kr Kt C8F
private def CrI:=Mu DRI CrH
private def CrJ:=Ly CrI
private def D4G:=KH AiZ Apy
private def Dcq:=Kr Kt D4G
private def EKP:=Kr Kt APl
private def CSN:=Mu Dcq EKP
private def CSO:=Ly CSN
private def DGa:=KH AN4 Apy
private def Dpk:=Kr Kt DGa
private def BvW:=Kr Kt AUL
private def DGb:=Mu Dpk BvW
private def BkP:=Ly DGb
private def DGc:=KH AuB BB3
private def CrK:=Kr Kt DGc
private def BB4:=KH Ae5 Aky
private def Dpl:=Kr Kt BB4
private def EKQ:=Mu CrK Dpl
private def Cj4:=Ly EKQ
private def Cj5:=OQ 8 A1v
private def CXp:=OQ (-8) A1v
private def DGd:=Kr Kt AZ2
private def Dpm:=KH BPN Apy
private def CrF:=Kr Kt Dpm
private def Cj0:=Mu DGd CrF
private def Dpj:=Kr Kt AVD
private def CrG:=KH AR9 Apy
private def Dcn:=Kr Kt CrG
private def Dco:=Mu Dpj Dcn
private def CXn:=Ly Dco
private def CSK:=Kr Kt A1v
private def D4F:=KH CSM Apy
private def BE2:=Kr Kt D4F
private def Byj:=Mu CSK BE2
private def C8G:=Ly Byj
private def Dpo:=Kr Kt AUV
private def BbP:=OQ (-1) AUV
private def CSP:=KH BbP Apy
private def CrL:=Kr Kt CSP
private def CrM:=Mu Dpo CrL
private def Cj6:=Ly CrM
private def CDi:=KH AUV Apy
private def B9r:=Kr Kt CDi
private def CzI:=Kr Kt BbP
private def Dcr:=Mu B9r CzI
private def BVO:=Ly Dcr
private def BdW:=AGA (-3)
private def B5n:=KH APe BdW
private def D4H:=Kr Kt B5n
private def BdX:=AGA 2
private def DGe:=KH BdV BdX
private def C8H:=Kr Kt DGe
private def C8I:=Mu D4H C8H
private def CSQ:=Ly C8I
private def Dcs:=Kr Kt (KH AwF BdW)
private def Dct:=Kr Kt (KH AwE BdX)
private def BkQ:=KH AVD Apy
private def DGf:=Kr Kt BkQ
private def Dcu:=Mu DGf BkN
private def CNU:=Ly Dcu
private def Dcv:=KH Apx BdW
private def C8J:=Kr Kt Dcv
private def DGg:=KH BA4 BdX
private def BXZ:=Kr Kt DGg
private def AwI:=Mu C8J BXZ
private def CNV:=Ly AwI
private def C8K:=KH AUV BB3
private def Cj7:=Kr Kt C8K
private def DGh:=KH BbP Aky
private def DRM:=Kr Kt DGh
private def DRN:=Mu Cj7 DRM
private def CrN:=Ly DRN
private def Dcw:=KH AZ2 BdW
private def Dcx:=Kr Kt Dcw
private def D4I:=KH BPN BdX
private def Dcy:=Kr Kt D4I
private def Dcz:=Mu Dcx Dcy
private def Cdq:=Ly Dcz
private def C8L:=Kr Kt Apx
private def D4J:=KH BA4 Apy
private def D4K:=Kr Kt D4J
private def EwB:=Mu C8L D4K
private def Dpp:=Ly EwB
private def EKR:=Kr Kt AuB
private def EKS:=KH Ae5 Apy
private def DRJ:=Kr Kt EKS
private def DRK:=Mu EKR DRJ
private def DRL:=Ly DRK
private def Ebh:=Kr Kt AtM
private def FM0:=Kr Kt (KH BNj Apy)
private def Dpn:=Kr Kt APe
private def Ght:=KH BdV Apy
private def Ghu:=Kr Kt Ght
private def Fvs:=Mu Dpn Ghu
private def Ebi:=Ly Fvs
private def D4M:=KH AuB Aky
private def EwC:=Kr Kt D4M
private def Fvt:=KH Ae5 BB3
private def Ghw:=Kr Kt Fvt
private def EwD:=Mu EwC Ghw
private def Fvu:=KH APe Aky
private def Fvv:=Kr Kt Fvu
private def BE3:=KH BdV BB3
private def Ghx:=Kr Kt BE3
private def EwE:=Mu Fvv Ghx
private def C8M:=AGA 3
private def CzJ:=AGA (-4)
private def Ebj:=OQ (-2) AiZ
private def CXr:=AGA (-5)
private def B9s:=AGA 4
private def FM1:=Kr Kt BVL
private def Fvw:=OQ (-1) BVL
private def Fvx:=KH Fvw Apy
private def BVP:=Kr Kt Fvx
private def C8N:=Mu FM1 BVP
private def EKU:=Ly C8N
private def Ghy:=KH BNj Aky
private def FM2:=Kr Kt Ghy
private def Dpq:=Mu BkN FM2
private def D4N:=Ly Dpq
private def Fvy:=Kr Kt Cj3
private def Dc1:=Ly Fvy
private def CNW:=AQq 16
private def Ghz:=OQ (-4) CNW
private def DGi:=KH BPP Ghz
private def BkR:=Kr Kt DGi
private def Fvz:=KH AwE Apx
private def Fv0:=OQ 4 CNW
private def EwF:=KH Fvz Fv0
private def EKV:=KH EwF BdX
private def Fv1:=Kr Kt EKV
private def C8O:=Ly Fv1
private def BZB:=AQq 18
private def DRP:=OQ (-2) BZB
private def EwG:=KH BE1 DRP
private def B9t:=Kr Kt EwG
private def Ebk:=Ly B9t
private def Cj9:=OQ (-1) BE1
private def Gh0:=OQ 2 BZB
private def EwH:=KH Cj9 Gh0
private def EwI:=Kr Kt EwH
private def DRQ:=Ly EwI
private def EwJ:=AGA (-32)
private def DGj:=KH ASm EwJ
private def CSR:=Kr Kt DGj
private def Byk:=Ly CSR
private def EwK:=KH BkM Bm0
private def Ary:=Kr Kt EwK
private def CXq:=Ly Ary
private def Cj8:=KH Bh0 A1u
private def CrO:=Kr Kt Cj8
private def CDj:=Ly CrO
private def D4L:=OQ (-2) CNW
private def Ghv:=KH BE1 D4L
private def EKT:=Kr Kt Ghv
private def DRO:=Ly EKT
private def Dc0:=KH AiZ AwF
private def DGk:=KH Dc0 Ae5
private def Fv3:=Kr Kt DGk
private def CzK:=Ly Fv3
private def B9u:=AGA (-16)
private def CNX:=KH BZB B9u
private def Ebo:=Kr Kt CNX
private def AmM:=OQ (-1) BZB
private def CzL:=AGA 15
private def DGl:=KH AmM CzL
private def CrP:=Kr Kt DGl
private def CNY:=Mu Ebo CrP
private def CSS:=Ly CNY
private def DGm:=KH BHL Apy
private def EwL:=Kr Kt DGm
private def Gh1:=Kr Kt BY9
private def CXs:=Mu EwL Gh1
private def CST:=Ly CXs
private def FM4:=AGA (-33)
private def Gh2:=KH ASm FM4
private def CzM:=Kr Kt Gh2
private def B11:=AGA 32
private def Gh3:=KH AsR B11
private def EwM:=Kr Kt Gh3
private def EKZ:=Mu CzM EwM
private def DRR:=Ly EKZ
private def EKa:=KH BIu BB3
private def DGn:=Kr Kt EKa
private def Fv4:=KH Bfv Aky
private def FM5:=Kr Kt Fv4
private def Gh4:=Mu DGn FM5
private def C8Q:=Ly Gh4
private def Ebp:=KH APe BB3
private def Fv5:=Kr Kt Ebp
private def Fv6:=KH BdV Aky
private def Fv7:=Kr Kt Fv6
private def EwN:=Mu Fv5 Fv7
private def Cdr:=Ly EwN
private def CXt:=KH Apx BB3
private def D4P:=Kr Kt CXt
private def Ebq:=KH BA4 Aky
private def Dpr:=Kr Kt Ebq
private def Gh5:=Mu D4P Dpr
private def Dps:=Ly Gh5
private def Fv8:=Kr Kt (KH APe CzJ)
private def DRS:=Kr Kt (KH BdV C8M)
private def CSU:=Kr Kt (KH Apx CzJ)
private def FM6:=Kr Kt (KH BA4 C8M)
private def CzN:=AGA (-6)
private def B12:=AGA 5
private def Ebr:=KH Apx BdV
private def EwO:=Kr Kt Ebr
private def FM7:=KH BA4 APe
private def EKW:=KH FM7 Apy
private def FM3:=Kr Kt EKW
private def Fv2:=Mu EwO FM3
private def D4O:=Ly Fv2
private def EKX:=AGA (-11)
private def Ebl:=OQ 2 CNW
private def C8P:=AGA (-13)
private def EKY:=AGA 12
private def Ebm:=Kr Kt (KH APe CXr)
private def Ebn:=Kr Kt (KH BdV B9s)
private def EwQ:=KH Apx CXr
private def Fv9:=Kr Kt EwQ
private def EwR:=KH BA4 B9s
private def FwA:=Kr Kt EwR
private def Gh9:=Mu Fv9 FwA
private def D4Q:=Ly Gh9
private def GiA:=KH CNW CXr
private def FwB:=Kr Kt GiA
private def CkB:=OQ (-1) CNW
private def GiB:=KH CkB B9s
private def FM9:=Kr Kt GiB
private def DGo:=Mu FwB FM9
private def Dc2:=Ly DGo
private def EKb:=Kr Kt (KH AuB BdW)
private def EKc:=Kr Kt (KH Ae5 BdX)
private def FNA:=KH AZ2 BB3
private def EwS:=Kr Kt FNA
private def FNB:=KH BPN Aky
private def GiC:=Kr Kt FNB
private def FwC:=Mu EwS GiC
private def EwT:=Ly FwC
private def Ebs:=OQ (-2) AVD
private def D4R:=KH (KH B9n Ebs) AZ2
private def CzO:=OQ (-3) AiZ
private def BvX:=KH CzO AN4
private def Cds:=OQ 2 AVD
private def Bm2:=KH (KH BvX Cds) BPN
private def FNC:=Kr Kt (KH BZB (AGA (-15)))
private def FwD:=Kr Kt (KH AmM (AGA 14))
private def D4S:=AGA (-14)
private def Cdt:=Kr Kt (KH BZB D4S)
private def CkC:=AGA 13
private def DGp:=Kr Kt (KH AmM CkC)
private def CSV:=KH Bm0 Apy
private def Ebt:=Kr Kt CSV
private def CXu:=OQ (-1) Bm0
private def CXv:=Kr Kt CXu
private def Ebu:=Mu Ebt CXv
private def D4T:=Ly Ebu
private def Ebv:=KH AwF AuB
private def EwU:=KH Ebv BNj
private def Dpt:=OQ (-2) ASm
private def FwE:=KH EwU Dpt
private def EwV:=Kr Kt FwE
private def EKd:=Ly EwV
private def FND:=KH AwE Ae5
private def EwW:=KH FND AtM
private def Dpu:=OQ 2 ASm
private def D4U:=KH EwW Dpu
private def I3L:=Kr Kt D4U
private def FwF:=Ly I3L
private def I3M:=KH AiZ BCu
private def CkA:=OQ 2 AwF
private def EwP:=KH I3M CkA
private def I3H:=KH EwP Ae5
private def Gh6:=Kr Kt I3H
private def FM8:=Ly Gh6
private def Gh7:=OQ 5 AiZ
private def I3I:=OQ 4 AwF
private def I3J:=KH Gh7 I3I
private def Gh8:=OQ (-2) A1u
private def I3K:=KH I3J Gh8
private def I3P:=OQ (-5) AuB
private def I3Q:=KH I3K I3P
private def EwX:=OQ 4 ASm
private def I3R:=KH I3Q EwX
private def FwH:=KH I3R BdX
private def I3S:=Kr Kt FwH
private def EKe:=Ly I3S
private def FwI:=KH A1v BdW
private def HmK:=Kr Kt FwI
private def I3T:=KH CSM BdX
private def I3U:=Kr Kt I3T
private def I3V:=Mu HmK I3U
private def FwJ:=Ly I3V
private def HmL:=AGA (-10)
private def GiF:=KH BE1 HmL
private def I3W:=Kr Kt GiF
private def HmM:=KH Cj9 (AGA 9)
private def I3X:=Kr Kt HmM
private def HmN:=Mu I3W I3X
private def FwK:=Ly HmN
private def I3Y:=KH CNW CzN
private def GiG:=Kr Kt I3Y
private def I3Z:=KH CkB B12
private def I3a:=Kr Kt I3Z
private def I3b:=Mu GiG I3a
private def FwL:=Ly I3b
private def GiH:=KH BHL BdW
private def EwY:=Kr Kt GiH
private def HmO:=KH BY9 BdX
private def FwM:=Kr Kt HmO
private def I3c:=Mu EwY FwM
private def Dpv:=Ly I3c
private def FNF:=KH BVL Apy
private def HmP:=Kr Kt FNF
private def I3d:=Kr Kt Fvw
private def I3e:=Mu HmP I3d
private def EwZ:=Ly I3e
private def FwN:=KH AtM BdW
private def HmQ:=Kr Kt FwN
private def I3f:=KH BNj BdX
private def GiI:=Kr Kt I3f
private def I3g:=Mu HmQ GiI
private def CHl:=Ly I3g
private def HmR:=Kr Kt (KH BE1 (AGA (-31)))
private def HmS:=Kr Kt (KH Cj9 (AGA 30))
private def I3h:=KH CNW B9u
private def Ewa:=Kr Kt I3h
private def I3i:=KH CkB CzL
private def I3j:=Kr Kt I3i
private def GiJ:=Mu Ewa I3j
private def FwO:=Ly GiJ
private def GiK:=AGA (-9)
private def HmH:=Kr Kt (KH A1v GiK)
private def FwG:=Kr Kt (KH CSM (AGA 8))
private def GiD:=AGA (-8)
private def HmI:=Kr Kt (KH A1v GiD)
private def HmJ:=Kr Kt (KH CSM (AGA 7))
private def FNE:=AGA (-17)
private def D4V:=AGA 16
private def GiE:=AGA (-22)
private def I3N:=KH AwF GiE
private def I3O:=Kr Kt I3N
private def EKf:=AGA 21
private def I3n:=KH AwE EKf
private def I3o:=Kr Kt I3n
private def I3p:=Mu I3O I3o
private def FwR:=Ly I3p
private def GiM:=AGA (-23)
private def I3q:=KH AwF GiM
private def FNG:=Kr Kt I3q
private def HmT:=KH AwE (AGA 22)
private def HmU:=Kr Kt HmT
private def GiN:=Mu FNG HmU
private def FwS:=Ly GiN
private def HmV:=Kr Kt (KH AwF (AGA (-25)))
private def HmW:=Kr Kt (KH AwE (AGA 24))
private def HmX:=Kr Kt (KH AwF (AGA (-24)))
private def FNH:=Kr Kt (KH AwE (AGA 23))
private def I3r:=KH (KH AtM BdV) BdW
private def I3s:=KH (KH BNj APe) BdX
private def HmY:=Mu (Kr Kt I3r) (Kr Kt I3s)
private def GiO:=KH AtM CzJ
private def A3Y:=Kr Kt GiO
private def Dpw:=KH BNj C8M
private def I3t:=Kr Kt Dpw
private def GiP:=Mu A3Y I3t
private def Dpx:=KH AtM BB3
private def I3u:=Kr Kt Dpx
private def GiQ:=Mu I3u FM2
private def HmZ:=AGA (-27)
private def FwT:=KH AZ2 HmZ
private def Hma:=Kr Kt FwT
private def Hmb:=AGA 26
private def Hmc:=KH BPN Hmb
private def I3v:=Kr Kt Hmc
private def I3w:=Mu Hma I3v
private def Ebx:=Ly I3w
private def I3x:=KH A1v BB3
private def Hmd:=Kr Kt I3x
private def I3y:=KH CSM Aky
private def I3z:=Kr Kt I3y
private def Ewc:=Mu Hmd I3z
private def CkE:=AGA (-26)
private def I30:=KH AwF CkE
private def I31:=Kr Kt I30
private def CkF:=AGA 25
private def I32:=KH AwE CkF
private def I33:=Kr Kt I32
private def I34:=Mu I31 I33
private def Eby:=Ly I34
private def GiR:=AGA (-20)
private def Hme:=KH AZ2 GiR
private def FwU:=Kr Kt Hme
private def D4W:=AGA 19
private def FwP:=KH BPN D4W
private def Ebw:=Kr Kt FwP
private def CkD:=Mu FwU Ebw
private def FwQ:=Ly CkD
private def GiL:=AGA (-7)
private def I3k:=KH CNW GiL
private def I3l:=Kr Kt I3k
private def Ewb:=AGA 6
private def C8R:=KH CkB Ewb
private def I3m:=Kr Kt C8R
private def I38:=Mu I3l I3m
private def CkG:=Ly I38
private def I39:=KH BHL BB3
private def I4A:=Kr Kt I39
private def GiW:=KH BY9 Aky
private def FwX:=Kr Kt GiW
private def FwY:=Mu I4A FwX
private def Ebz:=Ly FwY
private def FNJ:=Kr Kt (KH AZ2 GiE)
private def Hmf:=Kr Kt (KH BPN EKf)
private def FwZ:=AGA (-12)
private def Hmg:=Kr Kt (KH BE1 FwZ)
private def Hmh:=Kr Kt (KH Cj9 (AGA 11))
private def Hmi:=KH AwF HmZ
private def I4B:=Kr Kt Hmi
private def I4C:=KH AwE Hmb
private def GiX:=Kr Kt I4C
private def FNK:=Mu I4B GiX
private def EKg:=Ly FNK
private def Dpy:=KH BE1 C8P
private def Dpz:=Kr Kt Dpy
private def I4D:=KH Cj9 EKY
private def I4E:=Kr Kt I4D
private def I4F:=Mu Dpz I4E
private def Fwa:=Ly I4F
private def Fwb:=Kr Kt (KH AtM CXr)
private def Hmj:=Kr Kt (KH BNj B9s)
private def Fwc:=Kh 2 AuA BAA
private def Hmk:=KH AwF Ae5
private def Hml:=KH Hmk Apy
private def GiY:=Kr Kt Hml
private def CNZ:=Mu Avk GiY
private def CXw:=OQ (-476) AiZ
private def Eb0:=OQ 114 AN4
private def Ewd:=KH CXw Eb0
private def Fwd:=OQ 525 AVD
private def Fwe:=KH Ewd Fwd
private def Eb1:=OQ (-148) AZ2
private def GiZ:=KH Fwe Eb1
private def Hmm:=OQ (-120) AwF
private def I4G:=KH GiZ Hmm
private def Eb2:=OQ 250 A1u
private def Gia:=KH I4G Eb2
private def Hmn:=OQ 104 AuB
private def Hmo:=KH Gia Hmn
private def Hmp:=OQ (-39) BHL
private def Hmq:=KH Hmo Hmp
private def I4H:=OQ (-250) Bm0
private def I4I:=KH Hmq I4H
private def I4J:=KH I4I (OQ 98 ASm)
private def I4K:=OQ (-97) Apx
private def Gib:=KH I4J I4K
private def I35:=OQ (-98) BE1
private def GiS:=KH Gib I35
private def I36:=OQ 113 APe
private def FNI:=KH GiS I36
private def GiT:=KH FNI Apy
private def GiU:=Kr Kt GiT
private def GiV:=Kr Kt ASm
private def FwV:=Kr Kt (KH AsR Apy)
private def I37:=Kr Kt (KH BE1 Apy)
private def FwW:=Mu I37 (Kr Kt Cj9)
private def DRT:=Ly Ebh
private def Fwf:=Kh 3 BAA (Kh 4 AaT DRT)
private def Hmu:=Mu BkN CrD
private def Dc3:=Ly Hmu
private def Fwg:=Kr Kt (KH BZB CzN)
private def Gif:=Kr Kt (KH AmM B12)
private def I4L:=KH BZB FNE
private def I4M:=Kr Kt I4L
private def I4N:=KH AmM D4V
private def I4O:=Kr Kt I4N
private def Ewg:=Mu I4M I4O
private def Hmv:=Kh 15 Byk (Kh 16 CXq CDj)
private def C8S:=OQ (-2) AwF
private def Ewh:=KH C8S AuB
private def Gig:=Kr Kt (KH Ewh BdX)
private def FNM:=KH CkA Ae5
private def Hmw:=Kr Kt (KH FNM BdW)
private def Gih:=OQ (-2) Apx
private def I4P:=KH (KH Gih APe) BdX
private def FNN:=KH (KH B9p BdV) BdW
private def Gii:=Mu (Kr Kt I4P) (Kr Kt FNN)
private def Hmx:=OQ (-3) Apx
private def Gij:=KH (KH AtM Hmx) Aky
private def Hmy:=KH BNj (OQ 3 Apx)
private def I4Q:=Kr Kt (KH Hmy BB3)
private def Fwh:=Mu (Kr Kt Gij) I4Q
private def I4R:=OQ (-1364) AiZ
private def Gik:=OQ 380 AN4
private def I4S:=KH I4R Gik
private def Gil:=OQ 1484 AVD
private def I4T:=KH I4S Gil
private def Fwi:=OQ (-453) AZ2
private def I4U:=KH I4T Fwi
private def Fwj:=OQ (-362) AwF
private def I4V:=KH I4U Fwj
private def Gim:=OQ 808 A1u
private def I4W:=KH I4V Gim
private def FNO:=OQ 356 AuB
private def Ewi:=KH I4W FNO
private def Gin:=OQ (-121) BHL
private def Hmz:=KH Ewi Gin
private def Ewj:=OQ (-808) Bm0
private def Gio:=KH Hmz Ewj
private def Hm0:=OQ 222 ASm
private def I4X:=KH Gio Hm0
private def I4Y:=OQ (-170) Apx
private def I4Z:=KH I4X I4Y
private def I4a:=OQ (-222) BE1
private def Eb3:=KH I4Z I4a
private def I4b:=OQ 176 APe
private def I4c:=KH Eb3 I4b
private def I4d:=KH I4c Apy
private def Gic:=Kr Kt I4d
private def D4X:=KH Ae5 ASm
private def FNL:=KH AuB AsR
private def Ewe:=Kr Kt (KH CNW CzJ)
private def Ewf:=Kr Kt (KH CkB C8M)
private def Hmr:=Kr Kt (KH Ewh Aky)
private def Gid:=Kr Kt (KH FNM BB3)
private def Hms:=KH (KH AiZ Ebs) CkA
private def Hmt:=KH (KH APl Cds) C8S
private def Gie:=Kr Kt (KH ASm (AGA (-34)))
private def Hm1:=Kr Kt (KH AsR (AGA 33))
private def Gip:=Kr Kt (KH Apx GiL)
private def Eb4:=Kr Kt (KH BA4 Ewb)
private def Giq:=Kr Kt (KH BHL CXr)
private def Hm2:=Kr Kt (KH BY9 B9s)
private def I4e:=Kr Kt (KH Ewh Apy)
private def Ewk:=Mu I4e (Kr Kt FNM)
private def Hm3:=KH AZ2 CkE
private def Gir:=Kr Kt Hm3
private def I4f:=KH BPN CkF
private def FNP:=Kr Kt I4f
private def CzP:=OQ (-38) AiZ
private def Hm4:=KH CzP (OQ 10 AN4)
private def I4g:=KH Hm4 (OQ 40 AVD)
private def I4h:=OQ (-12) AZ2
private def CzQ:=KH I4g I4h
private def Hm5:=OQ (-9) AwF
private def I4i:=KH CzQ Hm5
private def Gis:=KH I4i (OQ 17 A1u)
private def EKh:=KH Gis (OQ 8 AuB)
private def Ewl:=OQ (-3) BHL
private def DRU:=KH EKh Ewl
private def EKi:=OQ (-18) Bm0
private def Ewm:=KH DRU EKi
private def DRV:=KH Ewm (OQ 8 ASm)
private def I4j:=OQ (-8) Apx
private def I4k:=KH DRV I4j
private def I4l:=OQ (-8) BE1
private def Hm6:=KH I4k I4l
private def I4m:=KH Hm6 (OQ 10 APe)
private def I4n:=KH I4m Apy
private def Git:=Kr Kt I4n
private def Giu:=KH (KH AwG Ae5) CzJ
private def Fwk:=KH AwF AsR
private def FNQ:=OQ 16 BIu
private def Giv:=KH AwE ASm
private def FNR:=OQ (-16) BIu
private def Hm7:=Kr Kt (KH BY9 C8M)
private def Giw:=Kr Kt (KH BHL CzJ)
private def Hm8:=Kr Kt (KH AUV BdW)
private def Dp0:=Kr Kt (KH BbP BdX)
private def CrQ:=OQ 32 BVL
private def FNS:=OQ (-32) BVL
private def Fwl:=Kr Kt (KH BZB CXr)
private def Gix:=Kr Kt (KH AmM B9s)
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open BetaKernel.Table
structure A8M where
 b:ℤ
 v:ℤ
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 c:ℤ
 j:ℤ
 g:ℤ
 f:ℤ
 t:ℤ
 h:ℤ
def A8M.val (d:A8M) (i b v k r e w c j G f t h:ℤ):ℤ:=
 100000000*i+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.c*c+d.j*j+d.g*G+d.f*f+d.t*t+d.h*h
def A8M.total (d:A8M) (AIv z AS7 U y low b v a j c f D86:ℚ):ℚ:=
 200000000*low+2*d.b*b+2*d.v*v+d.k*AS7+2*d.r*U+2*d.e*y+2*d.w*(524288+z-AIv)+
 2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*D86+d.h*a
set_option maxHeartbeats 6500000
namespace EP78x615
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(Kh 37 (Kh 18 (Kh 9 (Kh 4 (Kh 2 AyL (Kh 3 BAA AaT)) (Kh 6 (Kh 5 AJ2 Aqc) CXi)) (Kh 13 B1w (Kh 15 (Kh 14 Bye BPQ) CXj))) (Kh 27 (Kh 22 (Kh 20 (Kh 19 CSG BAB) (Kh 21 (Ly CrA) BPS)) (Kh 24 (Kh 23 (Ly Byh) (Ly CDg)) (Kh 25 Cdo (Kh 26 BvU Bh1)))) (Kh 32 (Kh 29 (Kh 28 BdT AON) (Kh 30 B5l (Kh 31 Bm1 BZA))) (Kh 34 (Kh 33 BvV CrJ) (Kh 35 CSO (Kh 36 BkP Cj4)))))) (Kh 56 (Kh 46 (Kh 41 (Kh 39 (Kh 38 (Ly (Mu (Kr Kt (KH (KH Byd Cj5) BB3)) (Kr Kt (KH (KH ATc CXp) Aky)))) (Ly (Mu BY8 (Kr Kt (KH AwE Aky))))) (Kh 40 (Ly Cj0) CXn)) (Kh 43 (Kh 42 C8G Cj6) (Kh 44 BVO (Kh 45 CSQ (Ly (Mu Dcs Dct)))))) (Kh 51 (Kh 48 (Kh 47 CNU CNV) (Kh 49 (Ly (Mu (Kr Kt (KH (KH (KH AwF BkM) BbP) BB3)) (Kr Kt (KH (KH (KH AwE A1u) AUV) Aky)))) (Kh 50 CrN Cdq))) (Kh 53 (Kh 52 Dpp DRL) (Kh 54 (Ly (Mu Ebh FM0)) (Kh 55 Ebi (Ly (Mu (Kr Kt (KH Apx Aky)) (Kr Kt (KH BA4 BB3))))))))) (Kh 65 (Kh 60 (Kh 58 (Kh 57 (Ly (Mu (Kr Kt (KH (KH AiZ Ae5) Apy)) (Kr Kt (KH APl AuB)))) (Ly (Mu (Kr Kt (KH (KH BkM BbP) Apy)) (Kr Kt (KH A1u AUV))))) (Kh 59 (Ly (Mu (Kr Kt (KH AZ2 Aky)) (Kr Kt (KH BPN BB3)))) (Ly EwD))) (Kh 62 (Kh 61 (Ly (Mu (Kr Kt (KH AUV Aky)) (Kr Kt (KH BbP BB3)))) (Ly EwE)) (Kh 63 (Ly (Mu (Kr Kt (KH Apx BdX)) (Kr Kt (KH BA4 BdW)))) (Kh 64 (Ly (Mu (Kr Kt (KH AuB BdX)) (Kr Kt (KH Ae5 BdW)))) (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH AiZ (OQ (-3) A1u)) B9o) Apx) Cdj) BdW)) (Kr Kt (KH (KH (KH (KH (KH APl (OQ 3 A1u)) (OQ 2 AuB)) BA4) CXl) BdX)))))))) (Kh 70 (Kh 67 (Kh 66 (Ly (Mu (Kr Kt (KH Apx C8M)) (Kr Kt (KH BA4 CzJ)))) (Ly (Mu (Kr Kt (KH (KH Apx BbP) Aky)) (Kr Kt (KH (KH BA4 AUV) BB3))))) (Kh 68 (Ly (Mu (Kr Kt (KH (KH Bfy Ae5) Apx)) (Kr Kt (KH (KH (KH Ebj AuB) BA4) Apy)))) (Kh 69 (Ly (Mu (Kr Kt (KH (KH AZ2 BbP) BB3)) (Kr Kt (KH (KH BPN AUV) Aky)))) (Ly (Mu (Kr Kt (KH (KH AuB BA4) Apy)) (Kr Kt (KH Ae5 Apx))))))) (Kh 72 (Kh 71 (Ly (Mu (Kr Kt (KH (KH AuB BdV) Apy)) (Kr Kt (KH Ae5 APe)))) (Ly (Mu (Kr Kt (KH (KH AZ2 BA4) CXr)) (Kr Kt (KH (KH BPN Apx) B9s))))) (Kh 73 (Ly (Mu (Kr Kt (KH (KH AZ2 BbP) Apy)) (Kr Kt (KH BPN AUV)))) (Kh 74 (Ly (Mu (Kr Kt (KH (KH AZ2 CXp) BdW)) (Kr Kt (KH (KH BPN Cj5) BdX)))) EKU)))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 41
private abbrev llb:=BE 1745551
private def Zu:=BE 1410 0xd5
private def ddb:=BE 132485 0x2f10a000
private def ddc:=BE 529800 0x10457ec1c0c283
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 24 (KA 25 (KA 26 (KA 27 (KA 28 (KA 29 (KA 32 (llb 0x170f807c5d000249c49e0ff09b93fd4be25f2b8002727925fc38fc267c) (KA 33 (KA 21 (BE 1606542 0x26f8defa24fc5d00014bf924f8ff2ff30f0de524fa49f824f8) Zu) ddb)) (KA 31 (KA 34 (KA 35 (KA 36 (KA 37 (KA 38 (BE 1344399 0xee35e29007b9174000e4f8ae04de1402b8b9992f893e91f9) (KA 39 (KA 40 (BE 398216 0x69044a013e312a) (BE 1610638 0x12ff05c388e5013d7600126f024fc7fc09be7fe469d1dd649fa49f9)) (BE 1344399 0xee45e2900fb8974000e4f8ae04de1402b8b9992f893e91f9))) (BE 132485 0x2018140a)) (BE 1614734 0x24c19e9a77cddd22ec001349f99bc1ff31bd970049f9eec32e1)) (BE 1475471 0x5c223f6260ef12e8001a4f8ff026f3fe44de03d778127c943a)) (KM (KA 40 (BE 533384 0x1f1ac908023c3100) (llb 0x5c3e12fe03f17400092712783fc26e4ff52f897cae0009c9ea5f0078)) (BE 1876879 0x1267c04fb3cc7f246400231bbe7a70bfcca7193134f01bbe4ff02e5e07f78))) (KA 42 (BE 132228 0xd09cd) (BE 1876624 0x3d6780efbb0eecd5dc00684c049fcffc27997ff0f59d506601bb844fe74777832ed)))) (KA 31 (KA 43 (KA 44 (KA 45 (KA 46 (KA 47 (KA 48 (KA 49 (KA 32 (BE 1745806 0xb87dc9e62e80004d3849e29b81fe6ef84be2b8312fe0d3f044f8) (BE 1876880 0xc3f03f807f933ef9f346400231bbe7a70bfcacf029c64c4d3c8ff02e5e07f78)) (BE 132484 0x85234e)) (BE 132485 0x2240e04b)) (BE 132486 0x801e84242)) (BE 1614735 0x3bbc5c2021e4fed77000c84c093f8ffc137e7ff252c83656e13dd287748)) (BE 1745807 0xd7bc776603fa4fed77000c84c049fc7fe13cc9ffca8331eb3db848eef065d9)) (KA 22 (BE 1745808 0x32ec49fe04baee00181dde44c049fc7fe0d80ffe293f87f43bb5b84e2030aa38) (KA 50 (KA 32 (BE 1745807 0x12f805fb87dc9e62e800012f8b4e127880e07f995e4b8312fe0f9f057f8) (BE 1606800 0x25fa927c127f5ddf75d0000c93e1de00f00783bc249f2ee3a5fc2f3e12ff0)) (BE 1475728 0x1dc539b083be401ae80001dc249f0ae028014015c141d725f36ff04bf0)))) (BE 132228 0xd89ae)) (llb 0x3d67927f3bb1dd9abb800d098127f3ff13ccbffaa0cc03770a3bbc32ed))) (KA 42 (BE 1876624 0x127f80ee4378eecd5dc00684c049fcffc27997ff249fc50664fe700bdc28777832ed) (BE 1876624 0x3d6780fddd9abb800d098093f9ff84f32ffe1eb3aa0cc0377089fce7760777832ed))) (KA 28 (KA 42 (KA 21 (BE 1745808 0xca1c06fd84537f2bb800627778130127f1ff97fe2ca181303bb5b84e5650c548) Zu) (BE 1876624 0x3d6780fc9bf89e645dc00684c049fcffd7fe1eb3aa0cc0377089fce7760777832ed)) (KA 22 (KA 30 (BE 1442447 0x1f8327d9be04005d8004776a1e24f87fe3ff25f00d9704eeacb9) (BE 1442447 0x26327d9be25f05d800477749f0ffc7fe4be01b2e09dd7b610f4)) (KA 30 (BE 1442447 0x239327d9be8bb00087754be49f0ffc7fe4be01b2e13bb3340ce4) (BE 1610383 0x130a4fd4df84bf1760023ba927e7fd7fd12fc0377047772ca23fcc))))) (KA 51 (KA 28 (KA 42 (KA 21 (BE 1745808 0x69de037ff6452c85dc00313bbc098093f8ffc09bf3ff8b4ee7bb5b84e5ff0ca18) Zu) (BE 132484 0x23b244)) (KA 22 (llb 0x97f816d27f8a5917700183bbd13024fe7fe09bf7ff009ee13dd997fc650c) (llb 0x97f816d27f8a591770018eec898127f3ff04dfbff804f70a3bbcd3bca0cc))) (KA 22 (KA 52 (KA 39 (KA 34 (KA 30 (KA 32 (BE 1745808 0x13f1b87f25e02e800004bf949c24f03fc13713fc92f25c124f097c64f1) (BE 1606544 0x25fc38f9eef90f40705d00004bfa24f8ff01379ff212f9ee524fa24f9)) (BE 1475471 0x170c72f7dcaba00012fe927c77813780f0ef224f00fd27c770a4f9)) (BE 263557 0x20613438c)) (KA 42 (BE 1614992 0x34204b7e377e56639190004249c0ddf0bfc1d386ff0b77c133edc786cc0ebe1) (KA 28 (KA 30 (KA 35 (KA 40 (BE 398214 0x1a26400c712a) (BE 1614991 0x1b2a777a3ba697700062130127f0ffc09bf1ffc4a596b84127f0eec3ba51)) (BE 1442703 0x12fc05f598dafcb0548c80049238dde17f874e57fabdf9c78dde1663)) (KA 53 (KA 35 (KM (BE 529797 0x3e11050283) (BE 1610894 0x3b807eaeefaebd45d0000649f19b81fe35785dc4978093e459f1)) (BE 1610639 0x1d727b6603f997613157600103bba49f8ff8137cffca733ae0093f1dd3)) (KA 54 (BE 132739 0x101191) (KA 55 (KA 56 (BE 1311886 0x97c25f09bc6b0c3bb85d0000e4f03fc8ff94bc24f03b851f1) (BE 132739 0x109014)) (KA 57 (BE 1885072 0x40cf9dd802fc94cc8cc00149fa4377c17fc1d3c57fc10339f39645215990b33098c1) (BE 132740 0x82a4404)))))) (BE 1614992 0xd0929ff2b3152df346400109270377c2ff074e1bfc13f8533edc786cc0ebe1)))) (KA 54 (KA 58 (BE 1610638 0xb81c87cf78207e06b974000097f449f2b7f0ff34bf807e49f0ee124f9) (BE 1475470 0x771c4f9ae06bf035d74000d27cb5f8ff34bfc4be127c77091f9)) (KA 55 (KM (BE 1745807 0x97c26f193c02bdc3e0438ba000012fea4f03fc8ff55c124f097c4e1f04bf8) (BE 1876879 0xb3c037c99f021d1900080ff21bbe7a70bfcca7193134f01bbe07f12a5e06f78)) (KA 59 (KA 34 (KA 60 (BE 1610896 0x93faa4fc4d8023ed3b95d800203bb924fc3be00f803e0ef8527ef700f74265d1) (KA 39 (BE 1475728 0x1f3ef30b851c3e574000097f249f0ff01378ff803c24dee97e1dc149f1) (KM (BE 529797 0x57c274283) (BE 1610639 0x25e023fbbfa6e013cba000324f87784dc01e0ef2938bb925e049f51f1)))) (BE 263557 0x23693438c)) (KA 61 (KA 60 (BE 1614735 0x62dc49fc4987e3703dcbb00043bb249f989d87fc927e1a77970177472e1) (BE 1876879 0x9e9c47cf12601172ec0013127e4c5987fc51f39296797005a4e1dd0eec32e1)) (KA 62 (KA 60 (BE 1610383 0x7c26fc93f84c022d760020eef24fcffaff949f807ee07ba673234ec) (BE 132740 0x3b4484)) (KA 28 (KA 63 (KA 64 (KA 58 (BE 1475472 0x70f18c203ccb840ef97f6ba00012fe927c7f81379ff070f24de023f70a4f9) (KA 35 (KM (BE 530053 0x87df0503) (BE 1610639 0x12f015fddfb3700ae5d0001927c3bc26e00f077949c5dc92f024fa2579)) (BE 1614736 0xeb91cd900f80d7cb9a866cbb00043bb249f87fc26f17fc1d7266f65c05dd3))) (BE 394375 0x4249826f0c803d4)) (KA 33 (KA 39 (BE 1475726 0x37801e02de5c2a9bf0ba00004bf924f87f8bfd493e1dc193f049f0) (KA 65 (KM (BE 529797 0xafc274283) (BE 1877135 0xb3c05fe4cfba9e846400100ff10ddf1bfc17f964c269e01bbe03f849ef80c9f0)) (KA 66 (BE 132740 0x80c8484) (KA 67 (KA 68 (BE 1475215 0x2e13783601069be0235d00025fe49f3fd7f881009d68cee2b86488) (KA 69 (KA 70 (KM ddc (BE 1442959 0x51e497c0cfecf797f046400104bf2dde0bfc97fa06c44be1bbc12f8c8f1)) (KM ddc (BE 1614991 0x8bc12f80dfb67de5ff08c8002025fc9bbe17f8aff20d8497c0ddf097c291f1))) (KM (BE 529800 0x12e3ec9d0c283) (KA 71 (KA 72 (BE 1614992 0x97f48bc067db3eee9f8464001038fe4ddf0bfc57f825f18d8594f84be197f851e0) (BE 1344656 0x2b706c025f7370ba0001c9f0ae028014015c1ad3a5f06861dc16c61220)) (BE 1475728 0x9701dfadf723f85d0000d27c15c14e0a702b915884be093e12e14bf027f0))))) (BE 132741 0x6e0e28000))))) ddb)) (KA 60 (BE 1749648 0x50cd93fc11e5dc0031ddc84c093f8ffc4df2ffca4fe52c006d7097765ba53ba0) (KA 33 (BE 1614736 0xd980d79bfca19b5dc0030777913024fe3ff2ffc0d91131ae11eec63ca2940) ddb))))))))) (KA 21 (KA 52 (KA 34 (BE 1614479 0x3f0c0463605dc0063bb0eef04c127f3ff09bf7ff497f00ddc224ff32ed) (BE 263557 0x20613438c)) (KA 54 (BE 1614734 0x62dcc9814f7035cbb00041dd0eec527e62761ff369de5c0127eb2e1) (KA 55 (KA 39 (BE 1475726 0x12fc137c77985c3cba000077025fc527c3fc5fea49f2e1f097f0) (KM (BE 529797 0x57c240609) (BE 1876879 0xb3c037c99f021d19000807f03fc46ef9e9c2ff329c64c4d3c06efa2a5e06f78))) (KA 61 (BE 1610639 0x216f61ee898037d760010ee81ddca4fc7fc1a767fe4d3bd70049fa32e9) (KA 62 (KA 60 (BE 1745808 0x4dfc49ff05901eebb80061dd81dde04c049fc7fe5ff8a4fe04c6b84e5650c548) (BE 132740 0x3b4484)) (KA 39 (BE 1610383 0x1dd016cb8603b5d8008ee897f8de093f3fe09beffd1a7403e93fa44a2394) (KM (BE 529797 0x57c240609) (BE 1614480 0x1b3e04346400425f097f5bbe59e3a70178b3d6ee46c004e5f0ddfaa5e303c)))))))) (KA 54 (llb 0x1dd9deb381ad770018eec24fe098127f3ff13ccbffaa0cc03770a3bbc32ed) (KA 46 (KA 42 (BE 1745552 0x137f859008e4ff023aee0031dd913024fe7febff293f826003770a3bbcd1549e64) (KA 59 (BE 263560 0x590fa200a844c2) (KA 29 (KA 73 (BE 1610383 0xee815e81004cba000493e927c7789b807877a93977003e97f2a9e42bc) (BE 132485 0x2d746309)) (KM (BE 529797 0x8fd618609) (BE 1614480 0x1b3e04346400425f0ddf5bbe59e3a70178b3d6ee46c004e5f497f3d5e563c))))) (BE 1614735 0xd9007eeef02bd77000c3bb093f813024fe3ff04729ffc92ffae13e3f87e18))))))) (KA 74 (BE 792195 0x1ff11007) (BE 2146961 0x287fe0cb003409824fca6f93ff4a5803653fffc17707fe0b8449f82e10eee0552a7760))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(Kh 35 (Kh 17 (Kh 8 (Kh 4 (Kh 2 AyL (Kh 3 AJ2 Aqc)) (Kh 6 (Kh 5 D4N APm) (Kh 7 BD1 Bfx))) (Kh 12 (Kh 10 (Kh 9 BNi BQx) (Kh 11 Dc1 BXY)) (Kh 14 (Kh 13 BLJ Bye) (Kh 15 BPQ (Kh 16 (Ly BkR) C8O))))) (Kh 26 (Kh 21 (Kh 19 (Kh 18 Ebk DRQ) (Kh 20 A4N BGJ)) (Kh 23 (Kh 22 Byk CXq) (Kh 24 CDj (Kh 25 DRO CzK)))) (Kh 30 (Kh 28 (Kh 27 (Ly CDg) CSS) (Kh 29 CST DRR)) (Kh 32 (Kh 31 C8Q BvU) (Kh 33 Bh1 (Kh 34 BdT BZA)))))) (Kh 52 (Kh 43 (Kh 39 (Kh 37 (Kh 36 BVO B5l) (Kh 38 CNU Cj6)) (Kh 41 (Kh 40 Bm1 Cdr) (Kh 42 AON BvV))) (Kh 47 (Kh 45 (Kh 44 CSO Dps) (Kh 46 CSQ (Ly (Mu Fv8 DRS)))) (Kh 49 (Kh 48 (Ly (Mu CSU FM6)) CrN) (Kh 50 (Ly (Mu (Kr Kt (KH APe CzN)) (Kr Kt (KH BdV B12)))) (Kh 51 D4O (Ly (Mu (Kr Kt (KH (KH BHL (OQ (-3) BZB)) (AGA 10))) (Kr Kt (KH (KH BY9 (OQ 3 BZB)) EKX))))))))) (Kh 61 (Kh 56 (Kh 54 (Kh 53 (Ly (Mu (Kr Kt (KH Ebl C8P)) (Kr Kt (KH D4L EKY)))) CNV) (Kh 55 (Ly (Mu Ebm Ebn)) D4Q)) (Kh 58 (Kh 57 (Ly (Mu (Kr Kt (KH (KH Apx BbP) BdW)) (Kr Kt (KH (KH BA4 AUV) BdX)))) Dc2) (Kh 59 (Ly (Mu (Kr Kt (KH AtM B9s)) (Kr Kt (KH BNj CXr)))) (Kh 60 CXn Cj4)))) (Kh 65 (Kh 63 (Kh 62 (Ly (Mu (Kr Kt (KH CNW Apy)) (Kr Kt CkB))) (Ly (Mu EKb EKc))) (Kh 64 Ebi EwT)) (Kh 67 (Kh 66 (Ly (Mu (Kr Kt (KH (KH (KH (KH D4R Apx) BdV) BZB) B9u)) (Kr Kt (KH (KH (KH (KH Bm2 BA4) APe) AmM) CzL)))) (Ly EwE)) (Kh 68 (Ly (Mu FNC FwD)) (Kh 69 (Ly (Mu Cdt DGp)) D4T)))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 38
private def Zu:=BE 132483 0x2b3c4
private def ddb:=BE 263303 0x30147211262
private def ddc:=BE 132230 0x20d40cf2
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 27 (KA 28 (KA 29 (KA 30 (BE 1741458 0x267f3740047748eee127e89be6409b80136f1b82bbfc5d8371b801ddc4ad4315c) (BE 660867 0x1f80b85)) (KA 31 (KA 32 (KA 4 (KA 33 (KA 34 (KA 36 (BE 1479566 0x17067781743be000077124f99b803c5de927007f2fea7c42a88) (BE 1344397 0x1dc3de07e8ba20015c527ca6f1fec6e011d2f9a621788)) (BE 1442447 0x1f843207c18ff82ec7fe001026527dca11ff009e5000fbbb0b82cb9)) (BE 1442701 0x3280f82c5d9002126293e72803ffa280bc39dd82e05971)) Zu) (KA 36 (KA 37 (KA 34 (BE 1610639 0x1942537ebfe0bb03ff80081304eee127f3feb90007f7003bb8d3b8a0c8) (KM (BE 132230 0x202d244a) ddb)) (BE 1459087 0x4bf82e169be3c477c05d83bf0003ba927d788efe49f011de841808)) (BE 1344397 0x1dc737c7f92e880057149f5fe00fcfc19fe4be5308100))) (KA 36 (KA 37 (KA 33 (KM (BE 1610641 0x4bfc40cf2024df3ff05d81ffc004098297f093f24df5ff34bf809f701e3f8b108) ddc) (KM (BE 132232 0x80d290a400) ddc)) (BE 1479567 0x25fc5c126e2ff02e87fc0000de249f33727fa83c137c0477811700)) (KM (BE 1311633 0x143913226e4ff02e87fc00094312794dd1fed43277082b1bc7ab11d0) (BE 1610641 0x1533cde13702ec1ba0010ee89ddc24fc937c6404dc4a9970f7d700908832e9))))) (KA 31 (KA 32 (KA 4 (KA 39 (KA 34 (KA 36 (BE 1741712 0x5c001fa443be0000771093e66e00f177a49d3bff0ef077812fe89f102a88) (KA 35 (BE 1880978 0x49404bfc047008126865f8171f075430b84ff597e045c0079f57f07540ea8cbf150720d4c8) (KA 40 (BE 1610642 0x2f1b7701c1c0470002b8893e0ba05610ff4e08ec007e777f05d02e8cbc38211f1) (BE 1745808 0x26f04fc8ee197d4a107fc00003b8a4f43fc027fffe0ff03fc52f1a401700)))) (BE 1741713 0x4c4301c9c9f2ee0010ee9127e4c0714315da12ff2eff0bb05d80eee2e0232e9)) (KA 33 (BE 1741712 0x1266f743bea01324fc2ec06bf1ff6afa5dfe1760bb01ddc5c050d9053d8) (BE 1745808 0x1262a27618b7a009927e0bb044ec3fec69d853ddddfe0bb02ec3bb05c072e1))) Zu) (KA 36 (KA 37 (KA 34 (BE 1876881 0x6509137ed430ffc00101307bb0127f1ff5640ffff87fc1ff15c03bb034ee0a0c8) (KM (BE 132231 0x404a4ac00) ddb)) (BE 1745809 0x25fc2e0737801e44883be00001dc527901e277b49e5dff83bc0ef3f401800)) (BE 1606545 0xee326f8ee32100009d224f84c1ee11055001c1abbf85d05d112f911f9))) (KA 36 (KA 37 (KA 34 (BE 1876882 0x1942a6f250c3ff000404c1eec049f99bc9ff5640ffff87fc1ff15c03bb034ee0a0c8) (KM (BE 132231 0x404a4ac00) ddc)) (BE 1741713 0x4bf8b824dc9421ff0000378849f33727fa83c04df5fff87f83fcc7811700)) (KA 41 (KM (BE 1745811 0xbf48bf727721cc42802ba0001c9e29b80a02571dfa2771d77e0ae02b852f1dfc25f0) (BE 1741715 0x27ffa5677700086404777049f9137c50c57644ffa2602322aeff0bb05d8dc01177032e9)) (BE 1741714 0x28684c49b92843fe0002a18093e66e4ff57700d3abfff0ff07f8b7844cf0f60))))) (KA 42 (KA 32 (KA 4 (KA 43 (KM (KA 30 (BE 1745811 0x551cb8401fb8fec01080804905c0093f337836a41212e005ca5dfe0bb012424a05c072e1) (BE 1741713 0x9b85c3e02fa0fec0002af84f8893e66e05f2279b5cee00bbf82e827c097f424f9)) (BE 1737620 0x557dc9d7533ba0001c885d0199c093e4c0d14245c293a92b25d502efe17417458818dd01ec9)) (KA 34 (KA 40 (KA 44 (KA 35 (KA 45 (KA 41 (KA 46 (KA 47 (KA 48 (KA 49 (KA 50 (BE 1606290 0xc7462006eabe03f000391174927da11428b801faa177f1742e83338c450761184) (BE 132484 0x9961cc)) (KA 51 (KA 52 (BE 1745812 0x38804c8ef60cbbe32ec07700c3bb0710527f390864207321977777f06e81ba07778b845fbb097f8) (BE 1741715 0x2a405d137837d6e1f06f00ee0001a7c230449f2ff07f82305de46f4b8192fe877f16f0)) (BE 1745813 0x20c6330233edc3e23300ee0004da00d8c9e20e803a262801a519a2e01c3f83840e1025fd12862510))) (BE 132740 0x8080582)) (BE 132485 0x208961cc)) (KA 30 (BE 1745811 0x5cd2e452e4e38fec010808049124fcb6a0da90485722ddfe0bb01243bb05c04f93049a8) (BE 1745812 0x35e770f86bd75f441fd800157813e32788be02f909e4d7a2e00bbf817409f025fd117e20f0))) (KA 53 (KA 48 (KA 54 (KA 55 (KA 50 (KA 56 (BE 1606804 0xc52895deabe0c4e0000e44174249f1a105088b82c45aa05dfc1740ba03338310507604610) (BE 1606548 0x199e0e5b04ae01fd57c07f0001c885d0333824f9a10a122e2333caa0bbf85d05d162175185648)) (BE 132484 0x9961cc)) (BE 132485 0x20a961cc)) (KA 30 (BE 1745811 0xb84047b8fec01080804905c0093f337836a41212e005ca5dfe0bb012424a05c0510105518) (BE 1745812 0x35ebafadc3e02fa0fec000abc09f06bc24f117c05f213c9af45c0177f02e813e1879183e3bf0))) (BE 132484 0x12668e)) (BE 132485 0x278561cc))) (KA 30 (BE 1741457 0x17302e480ddc7f007804080a124927eed46d5090023bbfc5d82481ddcb813e4c24d4) (BE 1741458 0x1af1af370f80bd07f0078000abe27c893e97c17d13c01fb805dfc2e84f825fe22fc107c))) (BE 132484 0x2342c2)) (BE 132485 0x200b31cc)) (KA 30 (BE 1741713 0xb9a8b92dc7f60101014124493f3b50da9090023ddfe17604901ddc5c04f93049a8) (BE 1741714 0x170f9d7aebcd07f6000157c27c449f25f02f913c01fdc0177f05d04f812fe88bf020f8))) (BE 132229 0x88ecec))) Zu) (KM (KA 57 (KA 30 (BE 1741715 0x17276e62e3fb008080a09203bb824fced436a42421726ddfe1760491b80358170b08568) (BE 1745811 0x23f00ef70fb26fecde343fb00024f03fc097f127b01e337a2e00bbf81740ff293c12ff072f8)) (BE 1737620 0x3bf80ef70fbdf56f50001a7c92fe049f0ba1fe1fe5de4de817085dfc2e82e9113e10ff062f8)) (KA 30 (BE 1741715 0x2b8f6e62e3fb008080a09203bb824fced436a42412b8da15aaeff0bb0248dc0125b032e9) (BE 1741716 0xb87da8ff75e283fb0000abe13e04bf8127c97c0be44f128fd9b3e6e00bbf82e827c93bf024f9)))) (KA 58 (KA 39 (KA 59 (KA 36 (KA 41 (KA 34 (BE 1610641 0x777d01d24ec6f0001927c25426e13701b8047770ddfc1740ba32f137f825f8) (KM (BE 132484 0xa350d) (BE 1606547 0x777dab7cbf804f002ff024f85d01378ff42b793713a78ee1bbf85d05d1ef03b7815f9))) (KA 60 (KA 61 (KA 62 (KA 64 (KA 65 (BE 1606291 0x2ec3f80afddf3fc03b005fe093eec8a12ba0099b9911dc6efe2e85d3224d6e12cc) (BE 132233 0x82bf0000730600)) (BE 398727 0x4105b158acc100)) (BE 1745554 0x24c0777813fbb00ec015dd824fc2ec4de1ff003ddd4379ef55dfe1760bb2b814ad4315c)) (BE 1872787 0x93f1c30093e043c2df01dcde0003093e12a13709b80dc64ec10b4977f05d02e8f0c7861370)) (BE 1610899 0x127011feef825fd097f06f0000497f024f825413704dc0373c9c0ee0ddfc0ba02e8ea9e10af0))) (KA 43 (BE 1610385 0x26e3bbf01c02f37800001e49f12a26e26e06e00fc9c3b8ddfc2e82e99798f9) (BE 263814 0xcf8302600200))) (KA 32 (BE 1606545 0x3fc043b77c04fef50007f224f85d01af8ff6af26e1bbf85d05d1ef130f81af8) (BE 1606289 0x7f8086ddf013b7802e001fd127c5d1fe3fc02315f8dc6efe2e85d3de497e7f8))) (KA 63 (BE 1614481 0x12780a7ddf91f00bebf000001f2786f44be25f0af8046771bbf82e8174a5e77f12f8) (KA 28 (KA 66 (KA 67 (KA 29 (KA 30 (BE 1876625 0xa780a7267c05f19fc01e0123fc0ddf6ff17f803e3f8127e498633f88cad3c1fe079f9ff8) (BE 660867 0x1f80b85)) (KA 37 (KM (BE 1749905 0x5ff3e9e029e679ccfe24f803f5fe04644011267e377a2ff34cfca7f1098a93c6fbf133f8) ddc) (BE 1479565 0x3ffb9bf033dddc03fff82ec40204c293f9ff5c80650eb80b2e9))) (BE 1614991 0x2bf049e02ffddf247d42e84001c9e057c12f825f02be83b8a97877f04be0)) (KM (BE 1475472 0x3780bf7df42e0afe027ae880057895f849f3fe1fea57ecf975c69bc3bf8) (BE 1610639 0x1be035cdc16ef013d762010ee89ddc24fcffc3fe8b7770f7d700977832e9))) (KA 68 (KA 66 (KA 67 (KA 36 (KA 69 (KM (BE 2012051 0x49f1bfe7d3c053ccf3267f013cf2880229fe093d17f9899f94fe21306fffc2ff05fe293c499fc0e9f8) (BE 1606548 0x2ecc4ae053f77d4887c1c92fc04f0024bf824f9a10a115d27c1b97f8ee1bbf85d05d2c81824f9)) (BE 1606547 0x12fe6ecc4ae053f77d48912fc04f0024bf870f9a10a115d61bd8ee1bbf85d05d3a1187c18)) (KM (BE 1745810 0xff9cde031e87113001f9422001286127a1fe6a189dc10517ffe0ff03fc4de1eac23a0) (BE 1741459 0x177003c4af031a7fe02f008c811ddc24fda18a195da27fe2604646bbfc5d85d9b8045dc1975))) (BE 1614481 0x15f893c05feefc8f806600001f2786f44be25f0af8046771bbf82e8174a5e77f12f8)) (KA 37 (KM (BE 2012051 0x5ff1e9e02fe679933f893e011cf288022133f1bbd17f9899f94fe21306fffc2ff05fe293c4befc133f8) ddc) (BE 1876879 0xffc44df81cfdd804750c4010130849fc7fd59001942bfff87fc1ff15c072e1))) (BE 1610897 0xaff32700ffeef947d8001927c37a09b8097e15f43b8377f02e80ba19784dfe04bf0))))) (KA 36 (KM (BE 1606547 0xdc03ff77d8ffcbf804f002ff024f85d01378ff5ff25f0ee1bbf85d05d1ef14df837f8) (BE 1606547 0xdc03ff77da7fcbf804f002ff024f85d01378ff427fb3df8ee1bbf85d05d1ef037f815f9)) (BE 1610384 0xdc05777004e000ae449f0ba26e1fe00f8fc67d5dfc2e82e9979980080))))) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(Kh 42 (Kh 21 (Kh 10 (Kh 5 (Kh 2 AyL (Kh 3 AJ2 (Kh 4 Aqc D4N))) (Kh 7 (Kh 6 APm BD1) (Kh 8 Bfx (Kh 9 BNi BQx)))) (Kh 15 (Kh 12 (Kh 11 Dc1 BLJ) (Kh 13 (Ly BkR) (Kh 14 C8O BGJ))) (Kh 18 (Kh 16 Byk (Kh 17 CXq CDj)) (Kh 19 DRO (Kh 20 EKd FwF))))) (Kh 31 (Kh 26 (Kh 23 (Kh 22 FM8 EKe) (Kh 24 (Ly CDg) (Kh 25 FwJ FwK))) (Kh 28 (Kh 27 FwL Dpv) (Kh 29 C8Q (Kh 30 EwZ Bh1)))) (Kh 36 (Kh 33 (Kh 32 BZA Cdr) (Kh 34 Dps (Kh 35 CSQ CHl))) (Kh 39 (Kh 37 (Ly (Mu HmR HmS)) (Kh 38 FwO (Ly (Mu HmH FwG)))) (Kh 40 (Ly (Mu HmI HmJ)) (Kh 41 (Ly (Mu (Kr Kt (KH BHL (AGA (-65)))) (Kr Kt (KH BY9 (AGA 64))))) (Ly (Mu (Kr Kt (KH AZ2 (AGA (-65)))) (Kr Kt (KH BPN (AGA 64))))))))))) (Kh 63 (Kh 52 (Kh 47 (Kh 44 (Kh 43 CNU (Ly (Mu (Kr Kt (KH CNW FNE)) (Kr Kt (KH CkB D4V))))) (Kh 45 (Ly (Mu (Kr Kt (KH BIu CzJ)) (Kr Kt (KH Bfv C8M)))) (Kh 46 CST Dc2))) (Kh 49 (Kh 48 CXn FwR) (Kh 50 FwS (Kh 51 CNV (Ly (Mu HmV HmW)))))) (Kh 57 (Kh 54 (Kh 53 D4O (Ly (Mu HmX FNH))) (Kh 55 (Ly (Mu (Kr Kt (KH (KH AtM (OQ (-3) APe)) Aky)) (Kr Kt (KH (KH BNj (OQ 3 APe)) BB3)))) (Kh 56 (Ly (Mu (Kr Kt (KH (KH Apx DGU) BdX)) (Kr Kt (KH (KH BA4 (OQ 2 APe)) BdW)))) (Ly HmY)))) (Kh 60 (Kh 58 (Ly GiP) (Kh 59 (Ly GiQ) Ebx)) (Kh 61 (Ly (Mu Fv8 DRS)) (Kh 62 (Ly (Mu Ebh FM0)) CSO))))) (Kh 73 (Kh 68 (Kh 65 (Kh 64 (Ly Ewc) Eby) (Kh 66 FwQ (Kh 67 CkG Ebz))) (Kh 70 (Kh 69 (Ly (Mu FNJ Hmf)) BvU) (Kh 71 Ebi (Kh 72 (Ly (Mu Hmg Hmh)) DRR)))) (Kh 78 (Kh 75 (Kh 74 EKg (Ly EwE)) (Kh 76 Dpp (Kh 77 BkP Fwa))) (Kh 81 (Kh 79 (Ly (Mu Fwb Hmj)) (Kh 80 (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH (KH Bfy AUL) Ebs) AZ2) AsR) BdV) Ebl)) (Kr Kt (KH (KH (KH (KH (KH (KH (KH Ebj AN4) Cds) BPN) ASm) APe) D4L) Apy)))) (Ly (Mu (Kr Kt (KH AZ2 (AGA (-18)))) (Kr Kt (KH BPN (AGA 17))))))) (Kh 82 (Ly (Mu (Kr Kt (KH AVD Aky)) (Kr Kt (KH AR9 BB3)))) (Kh 83 (Ly (Mu (Kr Kt (KH AtM Aky)) (Kr Kt (KH BNj BB3)))) (Ly (Mu (Kr Kt (KH AtM BdX)) (Kr Kt (KH BNj BdW)))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 30
private def Zu:=BE 132483 0x2f244
private def ddb:=KA 46 (BE 132483 0x34192) (BE 2282387 0x12bff01fc64eb495f8009820ec1f0436cb09ff841dc05c7f36cb017bfe52541d5ff075703ab890784b15702e8a8)
private def ddc:=KA 4 (BE 1666 0x944) Zu
private def ddd:=BE 668556 0x85406fe011ffc42868242a01080
private def dde:=BE 664971 0x9226a6c7f240c096545008100
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 24 (KA 25 (KA 26 (KA 27 (KA 28 (KA 29 (KM (KA 4 (KA 31 (KA 32 (KA 33 (KA 34 (BE 2151314 0x102348cffd00880ca89a4211ff032a814cfcf80411fe30df38cff834d8119c368a0cf813dd38212c8) (BE 2147218 0x119b821bfb8cffd011032a2d21011ff86550299f9d2108ff58cff869b046701b458cf814eb38320c8)) (BE 2151314 0x212cc293ed467fe804406544d2108ff819540a67e4fcba11fe26419719ff069b023386d1419f03ca61)) (KA 36 (KA 37 (KA 38 (BE 2147219 0x8cfedfd80b3fc03f00b026a28a10bff04d501bbf98a105ff411908cff84670467013c58818135338218c8) (BE 1876882 0x1ddf04d5e0ad30405403f008cf20bfc46ef93c84ea23b8633f84641190eec2a01353208fd8)) (BE 1872785 0x1bbe3fe72300c0e6effd0081b8bba2dd0127e7ba1bb65d885bb170121fe05508)) (BE 1876881 0x177348c3031bbff40101b89dd0ddc0dd0127e5dd06ed8bb1b74170121fe05508))) (BE 2151314 0x212cc293ec467fe804406544d2108ff819540a67e4fcba11fe26419719ff069b023386d1419f03ca61)) Zu) (KA 39 (KA 37 (KA 40 (KA 41 (KA 38 (BE 2146963 0xeafc03e424f00d80980bb13c45f2c09ffc17705c7f5f2c4ffa257fa3aa3abfe3ab87573afc4ccae09354) (KA 42 (KA 43 (BE 1475472 0x3ff4ba3bbe01f96fe0037f0ff0ff049f2fe697e1b97bc3fc16fc17f8) (KA 44 (BE 1745553 0x5dfe5de17700bedf006c012a613fc3fe493f4ff0ddac0d5dfe176970257b9260) (BE 2007953 0x9fff2bf88ba05c3e5ff69bd800163c0bf13fc64f42fc0df15c0a7f3f7c18f0))) (BE 1741714 0x47781355477e01ff3580065007f8893e4a007f2ef8474577f05d02e884449f302bb8))) (BE 2007954 0x2255018ae98fff2201e06013b09dc46bb418ff89dc1ce7c8d76b76bf580fe3010c044d4cc9f359)) (BE 1737616 0x508143e43ffc26fe0019f2ff1127e897e5403fff1fe1fe31e225f89f0)) (BE 2282387 0x5257e52bffc3276009820ec1f0436cb09ff841dc05c7f36cb017bfe52541d5ff075703ab890784b15702e8a8)) (BE 1737360 0x177c04616f977f805c00af97f1fe449f5fc3fa0efc2e4bab3c897e6f8))) (BE 132483 0x20507)) (BE 2142865 0x2cffe05d0297f45c3e000493c8ff12fc24f24dccaf0e1d170567d4bf0108f2fb8)) (KA 28 (BE 660868 0xfc04ff006) (BE 2142866 0x1507f452fe8b87c00092791fe25f849e49b995e1c3a2e002efe05d167d4bf0108f2fb8))) (KA 45 (KA 28 (BE 1606291 0x177f5cbedb7c000b629089bcff16e093e89bc24bc266d85dfc5d4b850ae11c4) (KA 47 (KA 48 (KA 4 (KM (KA 31 (KA 49 (KA 32 (KA 50 (KA 51 (KA 52 (BE 2007953 0x97c0775174043d9ffa3fc0b87c00003b900e277849e203aae0567879e4169e3570) (BE 2012049 0xd27ccbf4232025f65fcc52f800412fc8867c2ff012ff1bbc05cfc10cf8395f9148e5f96ef1)) (BE 2147217 0x42b85efa0ea8087ddffa4ff0734f800403872617170f0b8f1617573426ef010afa18b78d270)) (KA 53 (KA 54 (BE 2143120 0x33c25793df40ba021ecffe87f80b87c000249e693d18f91702b3e12fc9f7819f0) (KA 55 (BE 2143120 0x95e093c257924f40ba021ecffe87f80b87c000249e693c01f9702b3e12fcb8784bf0) (KA 56 (BE 1745809 0x44f83bd089f82e809767fcdc3e00003bca5f03fc1df093cbbf17bc9703b7ca4f1) (BE 263558 0x100135ad00d)))) (BE 1746064 0x2ffdc5d61cbec7f82e1f00000978b9f0cbe093c0bf8099f24bc4b80e5f149e1))) (KA 57 (BE 2143377 0x8deb232ce9e3efff92ff02297c00100c7886f858f837791c78a290bbf802c7e419df0bfe0) (BE 2143376 0x8f9e578c2eb1378ecffe43fc02e1f0000249e349e425e22e02b3e097e2bbe071e0))) (BE 2012048 0x1cafb23201bf8f81a4fc5fe114be00104bf2219f225fe37780b9f8219fb148e5f96ef1)) (BE 2142864 0x95e82e806fc7c26f367ff87f8170f800124f003d2794dea5fa2e0acf897e9279)) (KA 58 (BE 2142865 0x46f00cc8c8077d3cf7ffe5fe114be002063d0df2c7c6ef004dc7a8a4bbf80b1fc19df2ff8) (BE 2143376 0x8fa657882eb93786cffe43fc02e1f0000249e349e425e22e02b3e097e2bbe071e0))) (KM Zu (KA 42 (BE 2012049 0x8c90dff80bfc3c6bffc967f98a5f0008787881f05fe3bbc40f871f48a44afcc70fc72f0) (BE 2143120 0x12bc82e94bf00be9bc6cffe87f80b87c000249e693d09791702b3e047caef838f0)))) (BE 1741455 0x8570e1f4ba027bfc5c3e0008bcea8d093e11c4dd24c4dcdc001b127d)) (BE 2142865 0xb1fa464043efffcbfc2297c0040c7a1be58f8dde5d3a58e0c798a4bbf801e184f29b8))) (KA 48 (KA 4 (KA 58 (KA 31 (KA 59 (KA 49 (KA 32 (KA 50 (KA 51 (KA 60 (KA 52 (BE 2143122 0x63c01ff1f6cca027d7f82297c002031e437c58f86ef11beb1483bffe3bf877f00b1fa107f8098f8) (BE 1880978 0x12f08a4c9c2c0cf3c5e801012f26a40bfc12f86ef1380a2a28955f719fc119023205efd6ef1)) (BE 2278544 0x61781cd0e25c0bdf2352809fa7f8401001bc41bd05c7a21eff087b043d802c0321059402a450)) (BE 1610385 0x5c001ffa025f818dfe4000d4a6e5aa093e0844dc01bbbf85d05d07d3973a1bf4)) (KA 53 (KA 34 (BE 1880722 0x11480234e1603f52d601f3c5f00204bd3520bfc25f1bbc9c052a292abe00f8cfe119046417bfb779) (BE 2008209 0x1702cde797d5379c871000237827f864f1142137875efe15e82bd004bf9063087c00)) (BE 1614737 0xb82c70c0a7a11e3fc40004bc944265f093c12fe190292f3bbf817405d097ca4f1))) (BE 2008208 0x2e0973472fb26f014253fc20008de1c9e437875efe15e82bd004bf9063087c00)) (BE 1880977 0x452045ea023caab023f8faaff100412fc9522925fe37782abf0e9da33f8232046425f96ef1)) (BE 2278547 0x349dbb2ad4bf21bf862f5f0002025f88e9c05fe097f037784e9c04be408bd43abff0eaf0757812fc4dde1)) (BE 2143377 0x9ba6578aa0b78f947f805c3e0000493c693c24dc52fc45c0167ff0b3e0b3e097e249e1)) (KM (BE 132483 0x1bbce) (BE 2143377 0x127a6578aa0b937907f805c3e0000493c693ca97c25c0167ff0b3e0b3e097e295e04be0))) (KA 42 (BE 2011794 0xd2a1bff01f967fb14be0023c3c81f0bfceef2e9c71f004e290afff15f857e1c3a1c3f3978) (KM Zu (BE 2143121 0x95e5504a5f805f4de83fc05c3e000124f349ea97c4b8059ffc59f0b3e093ca57825f0)))) (KA 61 (KA 62 (KA 47 (BE 1745554 0x494037ac8170e05bb87c000d4045007f993ca6e07f2730044ae0177f05d02e801f279) (BE 2011795 0xbc0a300331031047ec0b714be0020a816340bfc5411bbcba705fd59f3148233f8464119003f779)) (BE 1745810 0x97f085780cf0af816e7f85c3e000097c931f24bf893c11fb09b9cbe2b802efe05d0174e4f1)) (BE 2278290 0x85700ff552027d3fc0e69f0008017e0b1e047e42fe171e2c2e77be2e6818fff8c7f0c7f3f9f040f0))))) (KA 4 (KM (KA 46 (BE 132483 0x34192) (BE 2151315 0x167fe03faa0d7167e0016080a29f082ffc202a1bbf19f0871fd18b2119ff0467023387c1404f026a671bec0)) ddb) (KM Zu ddb))) (KA 63 (KA 64 (KA 45 (KA 65 (KA 66 (KM (KA 4 (BE 2016146 0x1357823ea82a777e0014c79417fc777c67c0475420284774633fc119811983bb82a08928e89f00) Zu) (KA 67 (KA 42 (KA 68 (BE 1606547 0x7508ffc11f1cdd9df8003500ff0277824f950325f89d1bbf85d05d1910277857183b38) (BE 533387 0x872f814ef031f4041100c40)) (BE 1475471 0x5d03ff02fffc02f96fdddf0006fe1fe293e5fcd2fc372f789df87f0)) (KA 69 (KA 68 (BE 1737619 0x1c04af12201ff823e26fd737c0018387f812fe049fa25f8e61effc77877912fe12df071f8) (BE 1340304 0x2fe0bf9bfe053dd00ef37eddf000ff81ff327dbf07e10fc2e54be51f9)) (BE 2142867 0x70e6a0814bfc2e1f04f800493c8ff12fc24f24dccaf3c3c970167ff2cf8b3ea5f897e1378)))) (KA 42 (KA 70 (KA 31 (KA 71 (KA 72 (BE 2016144 0xe3f170f34aff029c75491fc047eeaf8004399f04ff1b8f199f0bdf36ea570f1e1f099f0) (KA 73 (KM ddc (BE 1749903 0x27f05fe0bfc06791900dfc7c3a7accf0004b3fc377b04c549e13fc267f0e9f8)) ddd)) (BE 2016144 0x12bf870f018e3aa48fe023f757c0021ccf817bf9b8f0e3f099f0bdf36ea570f1e1f099f0)) (BE 668558 0xa73817f802bc6fe2143410432a01080)) (KA 72 (KA 74 (KA 31 (BE 1876881 0xbfc442f818eea806f257fb2af8010fff013fe2ff02e3e7ff09fcf2a514be2ff05afe105f8) (BE 668558 0xa356702ff00578dfc42890432a01080)) (BE 1876627 0x15a60279a809f3bbe0040079e42ff1dd81bbe9e417f42cfc3b8c67f11908c9a807760b68838cc)) (KA 61 (BE 2016144 0xc2f34aff933e01fc75491fc047eeaf8004399f04ff1b8f0e3f1bdf36ea570f1e1f099f0) (BE 1745809 0x59f99bd4a5f170f993c03f8ba02bc00293c4ff025fc49e43f93be2b8292fe13df079f8)))) (BE 1881487 0x3bf80e1d30ba14bf4616f8000064dc01fe0a4f00b7804dc04be1a161f87812fc0))) (KA 47 (KA 62 (KA 75 (BE 1880977 0x14bc0339c8f021cea80a7cabe0021bff09fe0bfc0b8f85fe185c13f8a171654b4bc17f865f1) (KA 66 (BE 1344400 0x39f84de047cf8ae80a76f00037f0ff193e5379670b7055e0195579f71) (BE 263812 0x8c1320d))) (BE 533640 0x10007c27604de10100)) (KA 28 (BE 1606546 0x5f85f811fbbfb2ef80037f0ff124f913787f1b706f02e1bbf85d212f925781378) (KA 31 (KA 71 (KA 35 (KA 32 (BE 1475726 0x7f80bfff85759de7ddf0001bf8927c4d7c897c5b8bde161f035f0) (BE 1475726 0x3fc05fffc2ba935f24df7ddf0001bf8927d097c5b8bde161f035f0)) (BE 1475470 0xff017ffe2ba013edcd2ff6ef80037f249f24df1b97bc61fc2df8)) (BE 1880976 0xb3fe70e021c0f8919014f5e7c002374e071fceef089e0e9c38f9abc570e254bc72f0)) (BE 2143121 0x52f0170f80ff2fc42e806fa5e567ff800092788ff149e24dc03f8b8722e0567cdc381370))))) (KA 69 (KA 65 (KA 42 (KA 77 (KA 66 (BE 2142866 0x52ff0b87c08f50405700092791fe25f849e49b995e1c3a2e02cffe59f167d4bf0108f2fb8) (KM (BE 2016402 0x9fea5eff02fe8feb70f2eeaf80020e67c571e0202b099f05ef8dba82eafe03aa01d50b878787c133e0) (BE 2016402 0x9fe799f12f7f817f47f5e1797757c0010733e2b8f010158def8dba82eafe03aa01d50b878787c133e0))) (KM ddc (BE 2016402 0x257f799f01af47f5e1797757c0010733e02f7f1b8f010158def8dba82eafe03aa01d50b878787c133e0))) (KM (KA 31 (KA 35 (KA 32 (KA 33 (KA 78 (KA 34 (BE 1880722 0x2ff007e97804f957c008007bff13fc971f26a822be27f32bcb2a3d5fc3aa0ea9a5e4f0f8457c) (BE 1880722 0x457c11ebfc01f30be027cabe004003dff89fe4b8f9354a7f32bcb2a3d5fc3aa0ea9a5e4f0f8457c)) (BE 1881234 0x85c08fd7fa095fc655f000837fe09fe12e3e1354185c09fc6ca83d5fc0ea80ea8697853bf81abf0)) (BE 1733266 0x13540b6477808ceaf0ed300fc77e00003e8007fd127d2764fe4937423b577f2e8ba48911ed)) (BE 1745810 0x297013e08912ff93729bc01fc9be000311c0ff193c87f13bc52616ffc0de0379987e3cf0)) (BE 1741714 0x297813e11225ff3bcfbed26f800191c1fe224f99b81fce4c2dff83781bcce1f04bf8)) (BE 1733522 0x14bc09f2244bf80ae79f83cfec9be001c7007fc893e4a0f1fc497f212696ffc6f0de624f9)) (BE 1733522 0x2398a5e04f91225fc05f137ec9be001c7007fc893ebf9077e024d2dff8de1bcca5f02df8))) (KA 62 (KM (KA 73 (BE 1610642 0x126007edc2d280870880af00191c1fe023024f99b81fc5de7bff06f0378c980461281) (BE 1610642 0x5f8057b780fff7af77c000e7e0ff124f8ee8117c1fc5de2ee1bbf82e817465e31f1)) (BE 1876883 0x1e124d424f4c0ff1d3f4eef8008cf20bfc3bb01bbe97f1b3c4ee18cfe11904646a00eec044e9)) (KA 47 (BE 529802 0x1a43f02dcfd838c12140) (KA 31 (KA 71 (KA 32 (KA 52 (BE 1606801 0xff012f25fa7fbbbceddf0001bf8893e0ba07f23706efe0ba05d0f7850fe05bf0) (BE 132740 0x139410b)) (BE 1876881 0xbfd8ea010fdd807715a6071fe3bbe00233c886ef93c90ee18cfe11904646a01353208fd8)) (BE 1880978 0x167fce1c04381f016f5e7c002374e071fceef0ad20e9c38f9abc18cfe08c8119170e254bc72f0)) (BE 2142866 0x2978170f80fe5f9a8201bd2f007c00249e47f949e49b80fe5c3a2e02cffe59f167c00f70e09b8))))) (KA 42 (KA 73 (BE 2143123 0x2979b875170f811f504057800249e23fc25f824f126e01fc8ef89700b3ff8b3e167ca5f804f7c79f0) (KA 70 ddd (KA 61 (BE 664971 0x257246c7f240c096545008100) (BE 2142867 0x137802f4bc0b87d49e01fd41015c00249e47f897e127a0fe8ef92e02cffe59f167d4bf013df3cf8)))) (BE 2143122 0x1c3a52f0170f811f504a5f8097000493c47f8a4f126e01fc8ef89700b3ff8b3e167ce9782df0)))) (KA 70 (KA 62 (KA 75 (BE 1610642 0x1df407aafc497e097f77c000e7e0ff124f8ee84fc0fe6ee1bbf82e817465e31f1) (KA 76 (KA 47 (BE 668556 0xb560087c02dff8850d04854022) (KA 71 (KA 45 (KA 51 (KA 72 (BE 1610640 0xbf883d57e27f010e5d014fddf00039f83fc493e67e07f2ef83b965e31f1) (BE 1746063 0x12be459f81fe7b87c137512be64bf88ba02be000a4f1c9e14dc5c38970349e1)) (BE 1610638 0xff00780979fa974053f77c000e7e449f17f09f992fc3b965e31f1)) (KA 79 (KA 51 (BE 2008209 0x7fc65cb3e056543eec2ee80af80225302ff8424fc56f15783a67f0a6414c84700c5c1) (BE 1606545 0x1fe011c3c04bdf80d7eef8003bf0ff124f81dd8bf325f8ee1bbf85d05d1af19f1)) (BE 132231 0x2606fe402421))) (BE 1610386 0x17f00f007e7e04bf77c00001f3f04ff493e7744fc4fd47c3b8ddfc2e82e99798f9))) (BE 1880723 0x65f00dcf77825f2af801000f7fe27f85fe0b8f935461709fca1714bc32a3d5fc3aa0ea9a5e17fa))) (KA 47 (BE 664459 0x2e92600ef80b7fe4658915080) (KA 26 (KA 80 (BE 1876882 0x1c3807f97c043897f029dff185be00034dc0ff193c1cd04dce5f08584bbf817405d312be25f0) (KA 81 (BE 529291 0xf09013edf0b055c7029250) (KA 69 (KM (BE 1610642 0x4fc087937dffc7bbe00073f07f8927c77409bea5e2ee1bbf82e817465e249f12f0) (BE 1606546 0x3fc02fbf813726fb1ff96ef80037f0ff124f85d425f86e1bbf85d05d1ef11df87f0)) (BE 1876626 0x776017d6805593574eef801001e790bfc8ddf7a72751202a1dc633f88c8464d4045418790)))) (BE 1610386 0xf02bcbfef77c00001f3f0ff249f3ba27e27ea3e1dc6efe174174cbc92fc9f8)))) (KA 71 (KA 82 (BE 1610640 0x13f00aeff026fd9f813feef8001cfc893e3ba84bf0ee1bbf82e817465e31f1) (KA 51 (KA 45 (KA 72 (BE 1876880 0x44f8bfdb97012e8c80a7af3e0023e9c41f01bbe7a731c7e2bc5e1c01f0e5c02f0) (KA 42 (KA 83 dde (BE 1750160 0x387559f00ff3dc3f72bca174057c0009278a5f8127849b8d2f84b8165f812df0e3e0)) (BE 1746063 0x70e92cfc0ff3dc3f64afa8ba225fc097800293c72785371cbe15c0c4af84be0))) (KA 42 (KA 83 dde (BE 2143378 0x1c3ac7f9c5c3f72bcb504057c0009278a5f8127849b8d2f84b802cffe167c167c52fc012df0e3e0)) (BE 2143377 0xe1d43fce2e1fb95e5a82297e025e000493c693c24dc697c25c0167ff0b3e0b3e395e04be0))) (BE 1876882 0x2ff013fcb80d7af3e0023e9c41f01bbe05698e9cc71f8af0633f84641191e1c01f0e5c02f0))) (KA 26 (BE 132739 0xb2392) (BE 1876627 0x85fb5e7c00800fe9c5fe01f0377c15a674e3975c38af0c67f11908c9e1c03e072f9e38))))) (BE 1880723 0x655f04f804003dff89fe17f82e3e4d5185c27f285c52f0ca8f57f0ea83aa69785fe0f77848bc))) h (by decide+kernel)

end P2
theorem run {i b v k r e w a c j G f t:ℤ} (p:Bxs i b v k r e w a c j G f)
 (h:0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(r-f)/2-(r-f)/2%2<=t)):
 0≤1808*i-592*b-1216*v+369*k+239*r-592*e-223*w+94*c+592*j-256*G+608*f+256*t-624*(a/2):=by
 obtain ⟨⟨ii,bn,bi,vn,iv,ik,rn,en,eu,an,w4,so⟩,tv,⟨gf,gm,cr,um⟩,⟨fi,fr,af,fe,ff⟩,br⟩:=p
 obtain ⟨tn,te,tr,tl⟩:=h
 by_contra! KG
 rcases br with ⟨g0,j0,wp,ie,wi,we,wk,wv⟩|⟨gl,je,iv0,ws|⟨wh,wa,wi,wu⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x3:0≤(r):=OC rn
  have x4:0≤(-1)*(e)+1:=OC eu
  have x5:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x6:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x7:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x8:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x9:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have KW:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LH:0≤(r)+(-1)*(f):=OC fr
  have LS:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LU:0≤(-1)*(e)+(f)+(-2)*((f/2)):=OC fe
  have Kp:0≤(e)+(-1)*(f)+2*((f/2)):=OC fe
  have KN:0≤(t):=OC tn
  have La:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have Ku:0≤(a)+(-2)*((a/2)):=OC ii
  have KV:0≤(-1)*(G):=OC g0
  have KL:0≤(j):=OC j0
  have MI:0≤2*(i)+(-2)*(w)+(a):=OC wp
  have MU:(0≤(-1)*(v)∨0≤(-1)*(e)):=OC wv
  have MJ:(0≤(-1)*(v)∨0≤(r)+(-2)):=OC wv
  have MD:0≤(-1808)*(i)+592*(b)+1216*(v)+(-369)*(k)+(-239)*(r)+592*(e)+223*(w)+(-94)*(c)+(-592)*(j)+256*(G)+(-608)*(f)+(-256)*(t)+624*((a/2))+(-1):=OC KG
  have Mq:(0≤(c)∨0≤(-1)*(c)+(-1)):=OC ii
  have NJ:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have Ms:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have Lr:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have NP:(0≤(e)+(-1)∨0≤(-1)*(e)):=OC ii
  have Nb:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have Nk:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have OV:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have PK:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have O9:(0≤(i)+(f)+(-1)*((a/2))∨0≤(-1)*(i)+(-1)*(f)+((a/2))+(-1)):=OC ii
  have RG:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have Ri:(0≤(b)+(-1)∨0≤(-1)*(b)):=OC ii
  have TU:(0≤(w)+(-2)∨0≤(-1)*(w)+1):=OC ii
  have TG:(0≤(-1)*(k)+(r)+8*(((k-r+w)/16))+(-2)∨0≤(k)+(-1)*(r)+(-8)*(((k-r+w)/16))+1):=OC ii
  have VE:(0≤(r)+(-2)∨0≤(-1)*(r)+1):=OC ii
  have VX:(0≤(k)∨0≤(-1)*(k)+(-1)):=OC ii
  have Xa:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have Xd:(0≤(((k-r+w)/16))∨0≤(-1)*(((k-r+w)/16))+(-1)):=OC ii
  have Xk:(0≤((f/2))∨0≤(-1)*((f/2))+(-1)):=OC ii
  have pQ:(0≤((f/2))+(-1)∨0≤(-1)*((f/2))):=OC ii
  have sN:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have sO:(0≤(r)+(-3)∨0≤(-1)*(r)+2):=OC ii
  have x46:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have x47:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have yM:(0≤(r)+(-1)*(e)+(-1)*((f/2))+(-2)∨0≤(-1)*(r)+(e)+((f/2))+1):=OC ii
  have x49:(0≤((f/2))+(-2)∨0≤(-1)*((f/2))+1):=OC ii
  have x50:(0≤(k)+(-3)∨0≤(-1)*(k)+2):=OC ii
  have x51:(0≤(f)∨0≤(-1)*(f)+(-1)):=OC ii
  have x52:(0≤(w)∨0≤(-1)*(w)+(-1)):=OC ii
  have x53:(0≤(a)∨0≤(-1)*(a)+(-1)):=OC ii
  have x54:(0≤((a/2))∨0≤(-1)*((a/2))+(-1)):=OC ii
  have x55:(0≤(f)+1∨0≤(-1)*(f)+(-2)):=OC ii
  have x56:(0≤(i)+(-1)*(w)+(-1)∨0≤(-1)*(i)+(w)):=OC ii
  have x57:(0≤(-1)*(e)+(-1)*((f/2))+(-1)∨0≤(e)+((f/2))):=OC ii
  have x58:(0≤(k)+1∨0≤(-1)*(k)+(-2)):=OC ii
  have x59:(0≤(w)+1∨0≤(-1)*(w)+(-2)):=OC ii
  have x60:(0≤((f/2))+1∨0≤(-1)*((f/2))+(-2)):=OC ii
  have x61:(0≤((a/2))+1∨0≤(-1)*((a/2))+(-2)):=OC ii
  have x62:(0≤(f)+2∨0≤(-1)*(f)+(-3)):=OC ii
  have x63:(0≤(w)+2∨0≤(-1)*(w)+(-3)):=OC ii
  have x64:(0≤(i)+(-3)*(e)+(-2)*(w)+(f)+(-2)*((f/2))+(-3)∨0≤(-1)*(i)+3*(e)+2*(w)+(-1)*(f)+2*((f/2))+2):=OC ii
  have x65:(0≤(f)+3∨0≤(-1)*(f)+(-4)):=OC ii
  have x66:(0≤(f)+(-1)*((f/2))+1∨0≤(-1)*(f)+((f/2))+(-2)):=OC ii
  have x67:(0≤2*(i)+(-1)*(w)+(f)∨0≤(-2)*(i)+(w)+(-1)*(f)+(-1)):=OC ii
  have x68:(0≤(k)+(-1)*((f/2))+(-2)∨0≤(-1)*(k)+((f/2))+1):=OC ii
  have x69:(0≤(w)+(-1)*(f)+(-1)∨0≤(-1)*(w)+(f)):=OC ii
  have x70:(0≤(w)+(-1)*((a/2))+(-1)∨0≤(-1)*(w)+((a/2))):=OC ii
  have x71:(0≤(k)+(-1)*(f)+(-5)∨0≤(-1)*(k)+(f)+4):=OC ii
  have x72:(0≤(k)+(-1)*((f/2))+(-1)∨0≤(-1)*(k)+((f/2))):=OC ii
  have x73:(0≤(k)+(-8)*(((k-r+w)/16))+(-3)∨0≤(-1)*(k)+8*(((k-r+w)/16))+2):=OC ii
  have x74:(0≤((G/64))∨0≤(-1)*((G/64))+(-1)):=OC ii
  exact P0.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,LS⟩⟩,⟨⟨LU,Kp⟩,⟨KN,⟨La,Ku⟩⟩⟩⟩⟩,⟨⟨⟨⟨KV,KL⟩,⟨MI,MU⟩⟩,⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩⟩,⟨⟨⟨Lr,NP⟩,⟨Nb,⟨Nk,OV⟩⟩⟩,⟨⟨PK,O9⟩,⟨RG,⟨Ri,TU⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨TG,VE⟩,⟨VX,Xa⟩⟩,⟨⟨Xd,Xk⟩,⟨pQ,⟨sN,sO⟩⟩⟩⟩,⟨⟨⟨x46,x47⟩,⟨yM,⟨x49,x50⟩⟩⟩,⟨⟨x51,x52⟩,⟨x53,⟨x54,x55⟩⟩⟩⟩⟩,⟨⟨⟨⟨x56,x57⟩,⟨x58,x59⟩⟩,⟨⟨x60,x61⟩,⟨x62,⟨x63,x64⟩⟩⟩⟩,⟨⟨⟨x65,x66⟩,⟨x67,⟨x68,x69⟩⟩⟩,⟨⟨x70,x71⟩,⟨x72,⟨x73,x74⟩⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(e)+1:=OC eu
  have x3:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x4:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have x5:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x6:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x7:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x8:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have x9:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have KW:0≤(i)+(f):=OC fi
  have LH:0≤(r)+(-1)*(f):=OC fr
  have LS:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LU:0≤(-1)*(e)+(f)+(-2)*((f/2)):=OC fe
  have Kp:0≤(e)+(-1)*(f)+2*((f/2)):=OC fe
  have KN:0≤(r)+(-1)*(f)+(-4)*(((r-f)/4)):=OC ff
  have La:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have Ku:0≤(t)+(-2)*((t/2)):=OC te
  have KV:0≤(-1)*(t)+2*((t/2)):=OC te
  have KL:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have MI:0≤(a)+(-2)*((a/2)):=OC ii
  have MU:0≤(G)+(-32):=OC gl
  have MJ:0≤(-1)*(e)+(j):=OC je
  have MD:0≤(-1)*(i)+(-1)*(v)+(e):=OC iv0
  have Mq:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have NJ:0≤(i)+(r)+(-1)*(w):=OC ws
  have Ms:0≤(-1808)*(i)+592*(b)+1216*(v)+(-369)*(k)+(-239)*(r)+592*(e)+223*(w)+(-94)*(c)+(-592)*(j)+256*(G)+(-608)*(f)+(-256)*(t)+624*((a/2))+(-1):=OC KG
  have Lr:(0≤((t/2))+(-16)∨0≤(-1)*((t/2))+15):=OC ii
  have NP:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have Nb:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have Nk:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have OV:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have PK:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have O9:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have RG:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have Ri:(0≤((f/2))+(-1)∨0≤(-1)*((f/2))):=OC ii
  have TU:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have TG:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have VE:(0≤((f/2))∨0≤(-1)*((f/2))+(-1)):=OC ii
  have VX:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have Xa:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have Xd:(0≤(e)+(-1)∨0≤(-1)*(e)):=OC ii
  have Xk:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have pQ:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have sN:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have sO:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have x46:(0≤((a/2))+(-4)∨0≤(-1)*((a/2))+3):=OC ii
  have x47:(0≤(f)+(-4)∨0≤(-1)*(f)+3):=OC ii
  have yM:(0≤((f/2))+(-2)∨0≤(-1)*((f/2))+1):=OC ii
  have x49:(0≤((a/2))+(-6)∨0≤(-1)*((a/2))+5):=OC ii
  have x50:(0≤(f)+(-1)*((a/2))∨0≤(-1)*(f)+((a/2))+(-1)):=OC ii
  have x51:(0≤(c)+(-3)*((t/2))+10∨0≤(-1)*(c)+3*((t/2))+(-11)):=OC ii
  have x52:(0≤2*(((r-f)/4))+(-13)∨0≤(-2)*(((r-f)/4))+12):=OC ii
  have x53:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have x54:(0≤((a/2))+(-5)∨0≤(-1)*((a/2))+4):=OC ii
  have x55:(0≤(f)+(-5)∨0≤(-1)*(f)+4):=OC ii
  have x56:(0≤(f)+(-1)*((f/2))+(-3)∨0≤(-1)*(f)+((f/2))+2):=OC ii
  have x57:(0≤(((r-f)/4))+(-5)∨0≤(-1)*(((r-f)/4))+4):=OC ii
  have x58:(0≤(a)+4∨0≤(-1)*(a)+(-5)):=OC ii
  have x59:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have x60:(0≤(w)+(-2)∨0≤(-1)*(w)+1):=OC ii
  have x61:(0≤(((r-f)/4))+(-1)∨0≤(-1)*(((r-f)/4))):=OC ii
  have x62:(0≤(w)+(-3)∨0≤(-1)*(w)+2):=OC ii
  have x63:(0≤((a/2))∨0≤(-1)*((a/2))+(-1)):=OC ii
  have x64:(0≤(k)+(-2)∨0≤(-1)*(k)+1):=OC ii
  have x65:(0≤3*(i)+(-1)*(b)+(-2)*(v)+(k)+(f)+(-1)*((a/2))+((t/2))+(-16)∨0≤(-3)*(i)+(b)+2*(v)+(-1)*(k)+(-1)*(f)+((a/2))+(-1)*((t/2))+15):=OC ii
  have x66:(0≤((a/2))+1∨0≤(-1)*((a/2))+(-2)):=OC ii
  have x67:(0≤((t/2))+(-15)∨0≤(-1)*((t/2))+14):=OC ii
  have x68:(0≤((t/2))+(-14)∨0≤(-1)*((t/2))+13):=OC ii
  have x69:(0≤(j)+(-1)∨0≤(-1)*(j)):=OC ii
  exact P1.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,x7⟩⟩⟩,⟨⟨⟨x8,x9⟩,⟨KW,LH⟩⟩,⟨⟨LS,LU⟩,⟨Kp,⟨KN,La⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ku,KV⟩,⟨KL,MI⟩⟩,⟨⟨MU,MJ⟩,⟨MD,⟨Mq,NJ⟩⟩⟩⟩,⟨⟨⟨Ms,Lr⟩,⟨NP,Nb⟩⟩,⟨⟨Nk,OV⟩,⟨PK,⟨O9,RG⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Ri,TU⟩,⟨TG,VE⟩⟩,⟨⟨VX,Xa⟩,⟨Xd,Xk⟩⟩⟩,⟨⟨⟨pQ,sN⟩,⟨sO,x46⟩⟩,⟨⟨x47,yM⟩,⟨x49,⟨x50,x51⟩⟩⟩⟩⟩,⟨⟨⟨⟨x52,x53⟩,⟨x54,x55⟩⟩,⟨⟨x56,x57⟩,⟨x58,⟨x59,x60⟩⟩⟩⟩,⟨⟨⟨x61,x62⟩,⟨x63,x64⟩⟩,⟨⟨x65,x66⟩,⟨x67,⟨x68,x69⟩⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(e)+1:=OC eu
  have x3:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x4:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have x5:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x6:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x7:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x8:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have x9:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have KW:0≤(i)+(f):=OC fi
  have LH:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LS:0≤(r)+(-1)*(f)+(-4)*(((r-f)/4)):=OC ff
  have LU:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have Kp:0≤(a)+(-2)*((a/2)):=OC ii
  have KN:0≤(G)+(-32):=OC gl
  have La:0≤(-1)*(e)+(j):=OC je
  have Ku:0≤(-1)*(i)+(-1)*(v)+(e):=OC iv0
  have KV:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have KL:0≤(r)+(w)+(-1)*(a)+(-2)*(G):=OC wa
  have MI:0≤(-1)*(r)+(-1)*(w)+(a)+2*(G):=OC wa
  have MU:0≤(i)+(-4)*(v)+2*(r)+(-1)*(w):=OC wi
  have MJ:0≤5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+4*(G)+2:=OC wu
  have MD:0≤(-1808)*(i)+592*(b)+1216*(v)+(-369)*(k)+(-239)*(r)+592*(e)+223*(w)+(-94)*(c)+(-592)*(j)+256*(G)+(-608)*(f)+(-256)*(t)+624*((a/2))+(-1):=OC KG
  have Mq:(0≤(((k-r+w)/16))+(-3)∨0≤(-1)*(((k-r+w)/16))+2):=OC ii
  have NJ:(0≤(t)+(-10)∨0≤(-1)*(t)+9):=OC ii
  have Ms:(0≤(((r-f)/4))+(-6)∨0≤(-1)*(((r-f)/4))+5):=OC ii
  have Lr:(0≤(c)+(-3)∨0≤(-1)*(c)+2):=OC ii
  have NP:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have Nb:(0≤((G/64))+(-1)∨0≤(-1)*((G/64))):=OC ii
  have Nk:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have OV:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have PK:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have O9:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have RG:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have Ri:(0≤(a)+(-3)∨0≤(-1)*(a)+2):=OC ii
  have TU:(0≤(t)+(-31)∨0≤(-1)*(t)+30):=OC ii
  have TG:(0≤(((r-f)/4))+(-16)∨0≤(-1)*(((r-f)/4))+15):=OC ii
  have VE:(0≤(((k-r+w)/16))+(-9)∨0≤(-1)*(((k-r+w)/16))+8):=OC ii
  have VX:(0≤(((k-r+w)/16))+(-8)∨0≤(-1)*(((k-r+w)/16))+7):=OC ii
  have Xa:(0≤(c)+(-65)∨0≤(-1)*(c)+64):=OC ii
  have Xd:(0≤(k)+(-65)∨0≤(-1)*(k)+64):=OC ii
  have Xk:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have pQ:(0≤(((r-f)/4))+(-17)∨0≤(-1)*(((r-f)/4))+16):=OC ii
  have sN:(0≤((G/32))+(-4)∨0≤(-1)*((G/32))+3):=OC ii
  have sO:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have x46:(0≤(((r-f)/4))+(-5)∨0≤(-1)*(((r-f)/4))+4):=OC ii
  have x47:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have yM:(0≤(r)+(-22)∨0≤(-1)*(r)+21):=OC ii
  have x49:(0≤(r)+(-23)∨0≤(-1)*(r)+22):=OC ii
  have x50:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have x51:(0≤(r)+(-25)∨0≤(-1)*(r)+24):=OC ii
  have x52:(0≤(f)+(-1)*((a/2))∨0≤(-1)*(f)+((a/2))+(-1)):=OC ii
  have x53:(0≤(r)+(-24)∨0≤(-1)*(r)+23):=OC ii
  have x54:(0≤(a)+(-3)*((a/2))+1∨0≤(-1)*(a)+3*((a/2))+(-2)):=OC ii
  have x55:(0≤(f)+(-2)*((a/2))+2∨0≤(-1)*(f)+2*((a/2))+(-3)):=OC ii
  have x56:(0≤(a)+(-1)*((a/2))+(-3)∨0≤(-1)*(a)+((a/2))+2):=OC ii
  have x57:(0≤(a)+(-4)∨0≤(-1)*(a)+3):=OC ii
  have x58:(0≤(a)+(-2)∨0≤(-1)*(a)+1):=OC ii
  have x59:(0≤(k)+(-27)∨0≤(-1)*(k)+26):=OC ii
  have x60:(0≤((a/2))+(-4)∨0≤(-1)*((a/2))+3):=OC ii
  have x61:(0≤(a)∨0≤(-1)*(a)+(-1)):=OC ii
  have x62:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have x63:(0≤(((k-r+w)/16))+(-2)∨0≤(-1)*(((k-r+w)/16))+1):=OC ii
  have x64:(0≤(r)+(-26)∨0≤(-1)*(r)+25):=OC ii
  have x65:(0≤(k)+(-20)∨0≤(-1)*(k)+19):=OC ii
  have x66:(0≤(((r-f)/4))+(-7)∨0≤(-1)*(((r-f)/4))+6):=OC ii
  have x67:(0≤(c)+(-2)∨0≤(-1)*(c)+1):=OC ii
  have x68:(0≤(k)+(-22)∨0≤(-1)*(k)+21):=OC ii
  have x69:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have x70:(0≤((a/2))∨0≤(-1)*((a/2))+(-1)):=OC ii
  have x71:(0≤(t)+(-12)∨0≤(-1)*(t)+11):=OC ii
  have x72:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have x73:(0≤(r)+(-27)∨0≤(-1)*(r)+26):=OC ii
  have x74:(0≤((a/2))+1∨0≤(-1)*((a/2))+(-2)):=OC ii
  have x75:(0≤(f)∨0≤(-1)*(f)+(-1)):=OC ii
  have x76:(0≤(b)+(-1)∨0≤(-1)*(b)):=OC ii
  have x77:(0≤(t)+(-13)∨0≤(-1)*(t)+12):=OC ii
  have x78:(0≤(a)+(-5)∨0≤(-1)*(a)+4):=OC ii
  have x79:(0≤2*(i)+(-1)*(b)+(-2)*(v)+(k)+(-1)*(G)+(-1)*((a/2))+2*(((r-f)/4))∨0≤(-2)*(i)+(b)+2*(v)+(-1)*(k)+(G)+((a/2))+(-2)*(((r-f)/4))+(-1)):=OC ii
  have x80:(0≤(k)+(-18)∨0≤(-1)*(k)+17):=OC ii
  have x81:(0≤(v)+1∨0≤(-1)*(v)+(-2)):=OC ii
  have x82:(0≤(a)+1∨0≤(-1)*(a)+(-2)):=OC ii
  have x83:(0≤(a)+2∨0≤(-1)*(a)+(-3)):=OC ii
  exact P2.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,x6⟩,⟨x7,⟨x8,x9⟩⟩⟩⟩,⟨⟨⟨KW,LH⟩,⟨LS,⟨LU,Kp⟩⟩⟩,⟨⟨KN,⟨La,Ku⟩⟩,⟨KV,⟨KL,MI⟩⟩⟩⟩⟩,⟨⟨⟨⟨MU,MJ⟩,⟨MD,⟨Mq,NJ⟩⟩⟩,⟨⟨Ms,Lr⟩,⟨NP,⟨Nb,Nk⟩⟩⟩⟩,⟨⟨⟨OV,PK⟩,⟨O9,⟨RG,Ri⟩⟩⟩,⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xk,pQ⟩,⟨sN,⟨sO,x46⟩⟩⟩,⟨⟨x47,yM⟩,⟨x49,⟨x50,x51⟩⟩⟩⟩,⟨⟨⟨x52,x53⟩,⟨x54,⟨x55,x56⟩⟩⟩,⟨⟨x57,⟨x58,x59⟩⟩,⟨x60,⟨x61,x62⟩⟩⟩⟩⟩,⟨⟨⟨⟨x63,x64⟩,⟨x65,⟨x66,x67⟩⟩⟩,⟨⟨x68,x69⟩,⟨x70,⟨x71,x72⟩⟩⟩⟩,⟨⟨⟨x73,x74⟩,⟨x75,⟨x76,x77⟩⟩⟩,⟨⟨x78,⟨x79,x80⟩⟩,⟨x81,⟨x82,x83⟩⟩⟩⟩⟩⟩⟩
end EP78x615
namespace EP78x625
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(Kh 25 (Kh 12 (Kh 6 (Kh 3 (Kh 1 Arx Fwc) (Kh 4 AJ2 (Kh 5 Aqc APm))) (Kh 9 (Kh 7 BD1 (Kh 8 Bfx BNi)) (Kh 10 BQx (Kh 11 Dc1 BXY)))) (Kh 18 (Kh 15 (Kh 13 BLJ (Kh 14 Bye BPQ)) CXj) (Kh 21 (Kh 19 CSG (Kh 20 BAB (Ly CrA))) (Kh 23 (Kh 22 (Ly CNZ) BPS) (Kh 24 (Ly Byh) (Ly GiU)))))) (Kh 38 (Kh 31 (Kh 28 (Kh 26 Cdo (Kh 27 BvU Bh1)) (Kh 29 BdT (Kh 30 BZA BVO))) (Kh 34 (Kh 32 CNU (Kh 33 Bm1 Cdr)) (Kh 36 (Kh 35 Cdq BvV) (Kh 37 CSO Cj6)))) (Kh 44 (Kh 41 (Kh 39 C8G (Kh 40 CHl (Ly (Mu GiV FwV)))) (Kh 42 (Ly FwW) (Kh 43 Cj4 Dps))) (Kh 47 (Kh 45 Ebi (Kh 46 BkP (Ly (Mu A4M (Kr Kt (KH AwE Apy)))))) (Kh 49 (Kh 48 B5l D4O) (Kh 50 CSQ EKU))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 25 (KA 21 (KA 26 (KA 27 (KA 28 (KA 29 (KA 23 (BE 1180303 0x49c4d002725f981d3e630c382c391c16c03693a60380) (KA 30 (KA 31 (KA 32 (KA 34 (KA 35 (BE 1741710 0x127f809e4d00097cc2ba1f3138030ce140217a93a9066081503268) (BE 1602449 0xeff8175b0a1c9a004868a47ce290700e0148681877e5012d5859a85078)) (BE 397958 0x48681ac550)) (BE 1344144 0xac342009a68011de5a2af9c520e01c029150008e4cb933c59bac)) (BE 1180559 0xe4d268008499f980e8f9861838161a4702de49a980700)) (BE 132228 0x81cce))) (BE 1340047 0x2d89dc555530008f98381f3308636e14ce403f249c9139)) (BE 1340047 0x1304aaaa60011f30703e6610c6dc299c96c4037249c9139)) (KA 23 (KA 32 (BE 1311631 0x25b1c306f026c0063933f383487ce1874c3a6c43bf92744f9) (BE 1057679 0x771c22026803927e67e6186986a0778d2d49a279)) (KA 32 (BE 1344143 0x10a009f094d0023bcbe71803e730d61a60007e4cb932a29294) (BE 1209230 0x3a9c0530000ee2f997cc612c2981648b923031598)))) (KA 23 (KA 36 (KA 37 (BE 1344144 0xd8e2df013c704d0021c9a820743e730c381c32d8def006e4d279) (BE 1475216 0x85b017a6801502a0e83e730c381c3085ac70ef0aaa017932726279)) (BE 1180559 0x10404f470268008e49f980e8f9861838161b778d8d49a279)) (BE 1344399 0x2381340043bc5f381d07ce30c1c070d30564c5c98b1e2778))) (KA 23 (KA 37 (KA 38 (KA 39 (KA 33 (KA 42 (KA 43 (KA 30 (BE 1180816 0x215a8509a0010e48bbc7e605203801c00a425084986887f61ab0) (BE 132484 0x32f283)) (BE 1209487 0x2950b289d5d300001c91ee17cc3081ab1c226ade481f314e1)) (BE 1606544 0x281c9fe28003f26000020c910b9f90000600600006934f911db81698)) (BE 1741712 0x1c024ff8e1007e4d00081066442f3f3051887c146450393a7cc46cd02828)) (BE 1741713 0x28049fe286017c9a001020cc885e7e60a3038007c1462a1493a544476f02d38)) (BE 1745809 0x2b3f04d180be74800a1549976e0f8054815203e066815d455949a03721fb03a90)) (KA 44 (KA 45 (KA 38 (BE 1741711 0x505d27f80ce4d00081066442f3f305181c003e0a32281c9d3e623669) (BE 1610639 0x4701f0bfff019ce80020571976cc9424a86703203fd2ba05db3141)) (BE 1209232 0x27084ded80be980003927b8be6038590b201c1ed6fdd921f0b)) (KA 46 (BE 1209231 0x2c8f0674c05f4c0001c92745f3184b087436aec90b74a71) (KA 38 (BE 1606543 0x7c0b82c9fc06726000020c9fb1f9061261310881699934f91711) (BE 1746064 0xa01eb3fc3a400282a91976e07c015202a403e075b03a902b249a005db88841))))) (KA 37 (KA 22 (KA 27 (KA 42 (KA 43 (KA 30 (BE 1180816 0x215a8509a0011e483bc7e605203801c00a425084986887f61ab0) (BE 132484 0x32f283)) (BE 1180303 0x3c4c2810c9a005e48ef0d07cc6187058736403e933e693d)) (KA 47 (KA 33 (BE 1315983 0x93a0a18142e1340183203bc4f98003040608167cc5db82d30) (BE 1340559 0x49e4c19f03a600000f04190ce13e618458438124c45db82d30)) (KA 39 (KA 36 (BE 1184399 0x1b8a1b570159364f263befce41c2306402b49cf9d27d) (KA 33 (KA 48 (KA 30 (BE 1479568 0x7250e8017e81e26c0068f9e14a0e10708294540cf7d906459469018d0) (BE 132485 0xe0af283)) (BE 132484 0xad210c)) (BE 1442959 0xe4dcf82b87726e001c1df9fcf046a236411a911678321f3c4bd02040))) (KA 32 (BE 1311888 0x725ce11c1d06c626c003077cfe7061c0e1161c5838830263152018d0) (KA 38 (BE 529541 0x47d48388) (BE 1610639 0x7ffc0577c09d00040640571176cc9424a80217fa5740bb66f21810)))))) (BE 1049231 0xc1013b824c000b27203afc8c330ac002349261fd354)) (KA 27 (KA 29 (KA 30 (KA 33 (KA 31 (KA 40 (KA 41 (KA 49 (BE 1328271 0x24efe01fe26c042f9c0ef8be70f017502ce6c724e2e4c3be86dd0) (BE 1209487 0xe07c2a60d1300002c813103a17cc3093022485c90f143750)) (KA 34 (KA 49 (BE 1327759 0x49c0be26c12f9c3bebe73c1750b39e9801f24eb933be9b74) (BE 1340560 0x141c49cca1a2600009510ee13e614403c03c14434150643e886ed0)) (BE 1475471 0x3b03b29ed828133774980007e4be47603611dd8a049e69ce0))) (KA 34 (BE 1475726 0xa32927c26800427ce1de13e717000f828c4a098330f010d390) (BE 1209232 0x1496b34f4850e4d0020ef8d157ce780700a4340023d02450dc0))) (BE 1180304 0x3922840264d002108d10ac7e6148380700a494004693bf66ac)) (BE 1208975 0xe0983009a600059098874be661584e0008e49724f14dd4)) (BE 132228 0x818ee)) (BE 1340047 0x314b8254c000b20f98749f33086eae14dd403f249c9139)) (KA 32 (BE 1344143 0x10a009f094d0023bc3e75803e730d61a60007e4cb932a29294) (BE 1209230 0x3a9c0530000ee0f9a7cc612c2981648b923031598)))) (BE 1475216 0xc1b017a68011de8741f39861c0e1860d638aaa805e4c4fa8726279)))) (KA 50 (BE 791939 0x3fe0906) (BE 1741457 0x3aff03380400f0e8f9938161a47077849ac3fc268618498f98e48133410b4))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(Kh 23 (Kh 11 (Kh 5 (Kh 2 AyL Fwf) (Kh 8 (Kh 6 Aqc (Kh 7 Dc3 D4N)) (Kh 9 APm (Kh 10 BD1 Bfx)))) (Kh 17 (Kh 14 (Kh 12 BNi (Kh 13 BQx Dc1)) (Kh 15 BXY (Kh 16 C8O Ebk))) (Kh 20 (Kh 18 DRQ (Kh 19 A4N BGJ)) (Kh 21 Byk (Kh 22 CXq DRO))))) (Kh 34 (Kh 28 (Kh 25 (Kh 24 CzK (Ly GiU)) (Kh 26 BvV (Kh 27 Bh1 Dpv))) (Kh 31 (Kh 29 BZA (Kh 30 (Ly (Mu Fwg Gif)) C8Q)) (Kh 32 FwL (Kh 33 CSS CST)))) (Kh 40 (Kh 37 (Kh 35 DRR (Kh 36 CSO B5l)) (Kh 38 CNU (Kh 39 BdT CXn))) (Kh 43 (Kh 41 EwT (Kh 42 BvU Bm1)) (Kh 44 (Ly Ewg) (Kh 45 (Ly Cj0) (Ly (Mu Dcs Dct))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private def Zu:=BE 132227 0x5967
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 25 (KA 6 (BE 1602194 0x64fc0207824d03e7780ea9314843264dfc9a26935d8b8044249378) (KA 26 (KA 7 (BE 1602194 0x48c9f8040f049a07cef51d526290864c9bf9344d06bb57001e249378) Zu) (KA 27 (KA 28 (KA 29 (KA 30 (BE 1589905 0x327ea1152a405be782edc22b9c013e9f80e93c88ac0ddc55d10e21e04) (BE 1606545 0xa3f8a3050026070093f800010b9f920f15149325110f320c82dc826a8)) (BE 1602195 0x12570113f00012792c07ce741214a007844c4df898262e80443f10a761184)) (KA 31 (KA 30 (BE 1589905 0x327e00f152a405be782edc22b9ca2e9f80e93c88ac0ddc55d10ce1ddc) (BE 1606545 0xa30a3fa26070093f800010b8510f920f45019325110f320c828b82198)) (BE 1606543 0x147a52026070093f800015d9f9261251393461320c828a82188))) (BE 1737362 0xb8054a6efe0101baca302edd02944a710ddca3fca314660400f31343fac34fc)))) (KA 32 (KA 33 (KA 34 (KA 27 (KA 6 (BE 1344398 0x13463f8010c917ce5c030cc0448d5818a50522fb0bd0) (BE 1745806 0xe91fffc00a45db954824b333c0c907fd4f80aec95d0e1c3970)) (KA 30 (BE 660868 0xfc443f009) (BE 660867 0xffa88))) (KA 6 (KA 26 (BE 1209230 0x4cd4823f000320be670861300245581148fe85e0) (BE 1049486 0x184130c3ae04000e9f98c25585bee4092408939)) (KA 26 (KA 7 (BE 1209230 0x4cd4823f000320be670861300245181348fe85e0) Zu) (KA 37 (KA 28 (BE 1209231 0x6104c0c3b624f009fc0027ce611c624da992f233917e8) (KA 40 (BE 1471374 0x33b264003c03bfc0021f35857bae10a243120d5418a8) (BE 1184653 0x7fd672c4dc70913e68c36007e61864c9da1032578))) (BE 1061775 0xe4ae04d01fae1201de7e6966796659849b7e8568))))) (KA 6 (KA 41 (KA 26 (KA 28 (BE 1745810 0x703e27341567e00522edcaa40a909f02ba8ab23f1f83e00f81aa42683fb03a90) (KA 42 (BE 1741714 0x160009f3734d084c393f00300a88f9e5d60eb14d94c8392337f84d826c84198440) (KA 43 (BE 1606545 0x52804f0446a3010ac11f39700701521420fe2a5f85205211c989334f1) (BE 132488 0x80d065000011)))) (BE 1471377 0x1d00479abc04005811f34e85309e088537e1302611c9124ef8370)) (BE 1741457 0xe000f9d461c01f0081d9f99382619568b7ac3fc618619e48499029279)) (KA 26 (KA 38 (KA 7 (BE 1610642 0x1a540aaf20fdf8011176c1c42441221011bf47a7e0e80740590d70ef81830) Zu) (KA 44 (KA 43 (KA 7 (BE 1606289 0xa5009c100230115847ceb80702a450849aa5f8a41480e4d93003ee8350) Zu) (BE 529547 0x495c1f400000204c)) (BE 1741456 0x392023d2c80c4688f9e26c61c61c00f18816a9bfc4d84da1065492220))) (KA 36 (KA 37 (KA 40 (BE 1471378 0x1a401f815e01dfe0010f984a380401f719bf098130e00a043220d8c1908) (BE 1475472 0x1fe467202bb808017c8130b09801cdf8260261610c91760811570)) (BE 1602450 0x832042e950051ef0077f80041f343c689500ee347f1442888f418a81188)) (BE 1741456 0x392013f0c80c4688f9e26ce1c00f18816a9bfc4d84d9c381065492220))))) (KA 42 (KA 39 (KA 45 (KA 6 (BE 1745553 0x32404ffffc015176e1d2152125801e0297fcf4fe1d20e92ae8aec1f0af31818) (BE 1741713 0x892b8043f27e00643e784d838430e6031e48cdfe13609b15280832e9018d0)) (KA 36 (KA 6 (BE 1737361 0xa5008c577015e4fe00a0f9c4d0e030c00f012193a9bf89a1349066a921dbc169c) (KA 26 (BE 1741714 0x9c009e235b78727e00643e7856866433201120a8f2466ff09b04d90832e9018d0) (BE 1741713 0x602844027f0c3b7f00321f3c26c70e6031ed8cdfe13609b1c380832e9018d0))) (KA 35 (BE 1606289 0x30b013cffc0101e47ce268701860078099f337f13426ae30a40f444a) (BE 263046 0x2d2203bc80)))) (BE 1606289 0x30301b91fc0119247ce2687018600780923337f13426aa50a4bec5e8)) (KA 6 (BE 1610385 0xf6804fdb007c02be62760e03621da9de007cdfc268269e48498a02fd8d58) (KA 26 (BE 1475473 0x7b004fed52812005f213a1b01b00ec4ee737e098098924b900f141ba8) (BE 1745554 0xc9005e341edf8022270c49cc9c06443497b4e17e1840c232709a11382ad16e0)))))) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(Kh 34 (Kh 17 (Kh 8 (Kh 4 (Kh 2 AyL (Kh 3 AJ2 DRT)) (Kh 6 (Kh 5 Aqc D4N) (Kh 7 APm BD1))) (Kh 12 (Kh 10 (Kh 9 Bfx BNi) (Kh 11 BQx BLJ)) (Kh 14 (Kh 13 C8O BGJ) Hmv))) (Kh 25 (Kh 21 (Kh 19 (Kh 18 DRO EKd) (Kh 20 FwF FM8)) (Kh 23 (Kh 22 EKe (Ly GiU)) (Kh 24 (Ly Ewc) FwJ))) (Kh 29 (Kh 27 (Kh 26 FwR CST) (Kh 28 DRR C8Q)) (Kh 31 (Kh 30 EwZ Dpp) (Kh 32 Bh1 (Kh 33 BZA FwO)))))) (Kh 51 (Kh 42 (Kh 38 (Kh 36 (Kh 35 (Ly GiQ) FwK) (Kh 37 Cdr Dc2)) (Kh 40 (Kh 39 (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH (KH Bfy Ebs) CkA) (OQ (-4) A1u)) Ae5) (OQ 4 Bm0)) Apy)) (Kr Kt (KH (KH (KH (KH (KH Ebj Cds) C8S) (OQ 4 A1u)) AuB) (OQ (-4) Bm0))))) FwS) (Kh 41 (Ly GiP) Dps))) (Kh 46 (Kh 44 (Kh 43 (Ly (Mu (Kr Kt (KH Ebr Apy)) (Kr Kt FM7))) (Ly (Mu Gig Hmw))) (Kh 45 (Ly (Mu (Kr Kt (KH BVM (AGA (-41)))) (Kr Kt (KH (KH Ae5 AtM) (AGA 40))))) (Ly (Mu (Kr Kt (KH (KH AtM (OQ (-4) Apx)) C8M)) (Kr Kt (KH (KH BNj (OQ 4 Apx)) CzJ)))))) (Kh 48 (Kh 47 D4O (Ly Gii)) (Kh 49 (Ly HmY) (Kh 50 CNU Ebx))))) (Kh 60 (Kh 55 (Kh 53 (Kh 52 CXn CrJ) (Kh 54 (Ly (Mu (Kr Kt (KH (KH AwF BNj) GiR)) (Kr Kt (KH (KH AwE AtM) D4W)))) (Ly (Mu (Kr Kt (KH (KH AtM BA4) BdW)) (Kr Kt (KH (KH BNj Apx) BdX)))))) (Kh 57 (Kh 56 (Ly Fwh) CNV) (Kh 58 (Ly (Mu (Kr Kt (KH Ewh C8M)) (Kr Kt (KH FNM CzJ)))) (Kh 59 (Ly (Mu (Kr Kt (KH (KH AwF (OQ (-3) AtM)) D4S)) (Kr Kt (KH (KH AwE (OQ 3 AtM)) CkC)))) (Ly (Mu (Kr Kt (KH (KH (KH (KH Dc0 AuB) Dpt) Apx) CXr)) (Kr Kt (KH (KH (KH (KH (KH APl AwE) Ae5) Dpu) BA4) B9s)))))))) (Kh 64 (Kh 62 (Kh 61 D4T D4Q) (Kh 63 Eby FwQ)) (Kh 66 (Kh 65 EKg Fwa) (Kh 67 CkG (Kh 68 BvU CSO)))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private def Zu:=BE 1410 0x385
private def ddb:=BE 132483 0x2c4d
private def ddc:=BE 664459 0x24077340c7fec3096d5020840
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 23 (KA 24 (KA 25 (KA 26 (KA 27 (KA 28 (KA 29 (KA 30 (KA 31 (KA 32 (KA 5 (BE 1745810 0x1af06c07d7fc04018c56a06e20c6823266d406e0f8ff0af01c6067e8a648d3105308) (BE 132483 0x311c5)) (BE 2011794 0x1cfb87e56e67f806c0e80d833f1a3605bdc1b20ea5d2cd32de8229baf7fc92217b91157a579)) (KA 33 (BE 1876626 0xcccbee2ac007c0900408dca703d30088270ea7011c003f0bf8c28614dc6879883044) (BE 2007953 0x5efa18c30bff01202b042034b87a6056809c398d03654614ae30188436ac05458))) (BE 2011794 0x1cfb999fe01b03a0360cfc68d816f706c83a9774f0b7a08a6ebdff24885ee4455c1f956579)) (BE 132483 0x204c8)) (BE 660867 0x1f80a06)) (KA 34 (KA 32 (KA 35 (KA 5 (KA 39 (KA 40 (KA 41 (KA 42 (BE 2016144 0xda0440d0dc401fc7c80af0d33f90080207214b140f08c9104735333e643aa306a10) (KA 43 (KA 44 (BE 1880976 0x350e92286e8449600fd7ab81d23bbfc80505a6341cad385db12a46ddcf529aab1) (BE 2012048 0x19bc82d312f255e9804730a371fe40486ed237e32520604e1c18578468771db5284731)) (KA 45 (KA 46 (BE 1746063 0x2a4040c3039d253dfa01d03bbf880423ac7768def0b7633134fa3049a0) (BE 2016145 0x24b3447001fe9bc074c777fc805811c10c2824b823885db8de9012585260b7799429b5571)) (KA 47 (KA 48 (KA 46 (BE 262532 0x8805b) (BE 2147217 0xedfc11c008ffa702bd1a67f90110471248106e308e301193912d883710c1d1a6731c05b8031)) (BE 2016399 0x53288488303e74973dfb8074c3bbfe201623af1ddb85f606dde3313732c9f021ef0)) (BE 2016144 0x81d02998dc401fc7c80af0d33f90080207214b140f08c9114b35333e643aa306a10))))) (BE 2151312 0x276a0be24371803f8f980af4699fe4022040f214b8a07c232623f816a18a99cf99268031)) (KA 36 (BE 132483 0x3d8d) (BE 1741711 0x32c040fa70830c01f92ce09a327f90097dcfe666019399066c6ad02728))) (BE 1880976 0x6a1da4b0dd029154748eeff201416991077369c2ed82db02a46ddcf529aab1)) Zu) (KA 5 (KA 37 (BE 132483 0x21451) (BE 2147217 0xd7f22686d6702bd1a67f901104d1266106e309a30119393f806d12a6731b45b13018afd0)) Zu)) (BE 1741713 0x48496bde12ce09a0471893fc804bee2c3020cc7cc4e00610376cc9d88330e31)) (KA 49 (BE 1881232 0x5797238353700e90eeff100a18e202ea14961bb612a4024a011e16ee7c4a06f20) (KA 31 ddb (BE 1606800 0x20cf7189c064b3026011c424fe2002fb0b087e44600170c99c70e02a30))))) (KA 34 (KA 32 (KA 35 (KA 50 (KA 5 (KA 38 (KA 39 (KA 36 (KA 41 (KA 52 (KA 43 (KA 53 (BE 795785 0x490da530549fc1026) (BE 1885073 0x15dc4dded3a42916a92e019c02c169cb6506d3c2edc07140a953a7f81d301d30d4b35571)) (KA 54 (KA 55 (BE 1741713 0xa302405c232765a80875498048322c31f991843e25eff87b83dc08336e31) (KA 56 (KA 57 (BE 2012305 0xd760bd4174836eee4968582300a05a629ee1b4e0bb612a44eaff075607560d4a35561) (BE 1873041 0xdc9220eedd25458060200dc41709bc0176c42e4eafe1d5075402db4c3c8804e50)) (BE 131459 0x1006d))) (BE 1873041 0x3046e43304ec3445c2217c4022280fe61380c840b2fe1650594020ccc3b7805a70))) (BE 132741 0x660224000)) (BE 1877138 0x1bb40b934189327f0c0200b4223809280b505da1eec049032c15cff05cc0b9805709aaa1)) (KA 58 (BE 2008208 0x243a4ea66847080c3442a30044678df318c0298ff098c1318020ccf5604e40) (KA 59 (BE 2413713 0x4d843e6dabea029550c6818068029f08ac0453f0697462b014217f08428210a00c87a61164c2d860) (BE 132487 0x20494989000)))) (BE 1606801 0x24fa54483e0b0c04a31c148082744585113b894bc1c0937f04d0268078e7c61)) (BE 533641 0x10d6024282f38e040)) Zu) (KA 60 (KA 5 (BE 2278547 0x169d242ce1e71169964cc27def880480b4c446801eb0a0d848d001ea27de055cfe15720ab900520668e61) Zu) (BE 2413714 0xd4a9a83387a600c8847925b3b85acef8802406ed10f183481041a422341eb3817fdfc2ffa0bfe908e61))) (KA 37 (BE 132483 0x21451) (KA 5 (KA 61 (BE 2278035 0x1af80d611000fe749533fd01108e2920437188e301193a7f00dc55338fa7fcfa71f4e0380b0078508660e8) (BE 1880723 0x57ec0bf83bedd0013eeff40285a6883b892c5a7176c3c505481a879bb874fe0e903a46a5003d559)) Zu))) (BE 2143123 0x90821af7b1942388093fc80123ee230c20c81f310e0018437689270967f896612cce0c80e31)) (KA 49 (KA 31 ddb (BE 2007954 0x15e00771c895248984ddfc80431c01742928dda449008e2dd8537f8a6c29b4c481bc0)) (KA 31 ddb (BE 2007954 0x106007738c87048c82380127f20011f623089f2418002e24984b3f8964259470c1510))))) (KA 51 (BE 1737362 0x33ac0ce379927fa0245476ac6190f9ce10e0184179093c4dfc4d09a9a8f19) (BE 1880723 0x7e7019f3a0ddfe80508c9516092c465176c952049408f2ddc3a7f07481d2a2997fc0a90))) (KA 62 (KA 26 (KA 63 (KA 49 (KA 64 (KA 65 (KA 66 (BE 1745809 0x24bc8da04bce919dfc80a69284961728176e552148813b59640f50b940bb9058a8) (BE 1745809 0x48bc496134012f3a46b3f2029aa43548176e059054824515656681aa40d2d06538)) (KA 27 (BE 1880977 0x77e04beb381851f6fe4049c9d0f2604e409c394680f245edacd104d004e42ad85b90) (KA 31 (BE 1745809 0x3be043e6843087dbf2021c9c1e4813804e18acc24e07905ed59a049c0ab42dc0) (BE 1180560 0x17c3101073833081319f90046085e07ca30109d2995e0ce0bf0)))) ddc) (BE 1602448 0x64e037988c0b79a3dff204f08061c8f9cf00c20bc03bf6082012c1821f8)) (BE 1475472 0x2e5062208fcd8d6f9033c3030f2f9e78430c17c1595064208f4012d8)) (KA 67 (KA 31 (KA 5 (BE 1745810 0x11c3637e40436f81e91270c4ac11b01e803b831a385f83080c2057023828a02270) (BE 132483 0x311c5)) (KA 65 (BE 1606546 0x6c0e1810fe1677f9013771d901f387926007719bf84d04d1cf1d901c081ac8) (BE 1745811 0x24e177c087c68dedf9010e4e0f2409c0270c6ec2f20bda385f83080c219a049c0ab42dc0))) (KA 49 (KA 65 (KA 66 (KA 30 (BE 1606547 0xc3c11fc1577f9013770c30d901f387907027719bf84d04d1cf0060d90221820d8) (BE 132486 0x4ad107002)) (KA 32 (BE 1606290 0x6181078200fbbfd01003ddcec81f38f21c13b99bf89a134e78061b20886106c) (BE 669069 0x13c32107fca8140d060245002010200))) (KA 32 (KA 64 (BE 2143123 0x134147101fe17d6329093fc00123ee230c20c81f310e0018489384b3fc4b3096670643e886ed0) ddc) (BE 669070 0x4df9083fe54026040d060245002010200))) (BE 2143122 0x11c247100cf06405bc652127f800247dc46189f310e0018401789270967f896612cd1c382a30)))) (KA 68 (BE 1606547 0xb2e80812f9ff9013b30c308901f38f107006102f09f19bf84d04d1e30720892) (KA 51 (BE 664970 0x10a4ab6bf2c196345008200) (KA 30 (BE 1880978 0x15c80a73beb8dfc80936fa0f4c49c3895a08d00f48b1b1c2fe0c2818518e205206a0853f0) (BE 132740 0x4b48383)))))) (BE 1876627 0x31bf804801fbe8f4c57209c38256c8d03d20ef18d9c2fe30a1852238c8e0572070b8384c)) h (by decide+kernel)

end P2
theorem run {i b v k r e w a c j G f t:ℤ} (p:Bxs i b v k r e w a c j G f)
 (h:0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(r-f)/2-(r-f)/2%2<=t)):
 0≤476*i-114*b-525*v+148*k+120*r-250*e-104*w+39*c+250*j-98*G+97*f+98*t-113*(a/2):=by
 obtain ⟨⟨ii,bn,bi,vn,iv,ik,rn,en,eu,an,w4,so⟩,tv,⟨gf,gm,cr,um⟩,⟨fi,fr,af,fe,ff⟩,br⟩:=p
 obtain ⟨tn,te,tr,tl⟩:=h
 by_contra! KG
 rcases br with ⟨g0,j0,wp,ie,wi,we,wk,wv⟩|⟨gl,je,iv0,ws|⟨wh,wa,wi,wu⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x3:0≤(-1)*(e)+1:=OC eu
  have x4:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x5:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x6:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x7:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x8:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have x9:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have KW:0≤(i)+(f):=OC fi
  have LH:0≤(r)+(-1)*(f):=OC fr
  have LS:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LU:0≤(-1)*(e)+(f)+(-2)*((f/2)):=OC fe
  have Kp:0≤(e)+(-1)*(f)+2*((f/2)):=OC fe
  have KN:0≤(t):=OC tn
  have La:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have Ku:0≤(a)+(-2)*((a/2)):=OC ii
  have KV:0≤(-1)*(G):=OC g0
  have KL:0≤(j):=OC j0
  have MI:0≤2*(i)+(-2)*(w)+(a):=OC wp
  have MU:(0≤(-1)*(e)∨0≤(r)+(-1)*(w)+(-1)):=OC we
  have MJ:(0≤(-1)*(v)∨0≤(-1)*(e)):=OC wv
  have MD:(0≤(-1)*(v)∨0≤(r)+(-2)):=OC wv
  have Mq:0≤(-476)*(i)+114*(b)+525*(v)+(-148)*(k)+(-120)*(r)+250*(e)+104*(w)+(-39)*(c)+(-250)*(j)+98*(G)+(-97)*(f)+(-98)*(t)+113*((a/2))+(-1):=OC KG
  have NJ:(0≤(c)∨0≤(-1)*(c)+(-1)):=OC ii
  have Ms:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have Lr:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have NP:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have Nb:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have Nk:(0≤((f/2))+(-1)∨0≤(-1)*((f/2))):=OC ii
  have OV:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have PK:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have O9:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have RG:(0≤(k)+(-3)∨0≤(-1)*(k)+2):=OC ii
  have Ri:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have TU:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have TG:(0≤((f/2))∨0≤(-1)*((f/2))+(-1)):=OC ii
  have VE:(0≤(((k-r+w)/16))∨0≤(-1)*(((k-r+w)/16))+(-1)):=OC ii
  have VX:(0≤(a)+(-3)∨0≤(-1)*(a)+2):=OC ii
  have Xa:(0≤(G)∨0≤(-1)*(G)+(-1)):=OC ii
  have Xd:(0≤(t)+(-1)∨0≤(-1)*(t)):=OC ii
  have Xk:(0≤(w)+(-2)∨0≤(-1)*(w)+1):=OC ii
  have pQ:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have sN:(0≤((a/2))∨0≤(-1)*((a/2))+(-1)):=OC ii
  have sO:(0≤(b)+(-1)∨0≤(-1)*(b)):=OC ii
  have x46:(0≤(r)∨0≤(-1)*(r)+(-1)):=OC ii
  have x47:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have yM:(0≤(f)+(-1)*((a/2))∨0≤(-1)*(f)+((a/2))+(-1)):=OC ii
  have x49:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have x50:(0≤((G/64))∨0≤(-1)*((G/64))+(-1)):=OC ii
  exact P0.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨x9,⟨KW,LH⟩⟩⟩⟩,⟨⟨⟨LS,⟨LU,Kp⟩⟩,⟨KN,⟨La,Ku⟩⟩⟩,⟨⟨KV,⟨KL,MI⟩⟩,⟨⟨MU,MJ⟩,⟨MD,Mq⟩⟩⟩⟩⟩,⟨⟨⟨⟨NJ,⟨Ms,Lr⟩⟩,⟨NP,⟨Nb,Nk⟩⟩⟩,⟨⟨OV,⟨PK,O9⟩⟩,⟨⟨RG,Ri⟩,⟨TU,TG⟩⟩⟩⟩,⟨⟨⟨VE,⟨VX,Xa⟩⟩,⟨Xd,⟨Xk,pQ⟩⟩⟩,⟨⟨sN,⟨sO,x46⟩⟩,⟨⟨x47,yM⟩,⟨x49,x50⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x3:0≤(r):=OC rn
  have x4:0≤(a):=OC an
  have x5:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x6:(0≤(-1)*(v)∨0≤(a)+(-1)):=OC tv
  have x7:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have x8:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x9:0≤(c)+(-64)*((G/64)):=OD gm cr
  have KW:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have LH:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have LS:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LU:0≤(i)+(f):=OC fi
  have Kp:0≤(r)+(-1)*(f):=OC fr
  have KN:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have La:0≤(t)+(-2)*((t/2)):=OC te
  have Ku:0≤(-1)*(t)+2*((t/2)):=OC te
  have KV:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have KL:0≤(a)+(-2)*((a/2)):=OC ii
  have MI:0≤(G)+(-32):=OC gl
  have MU:0≤(-1)*(e)+(j):=OC je
  have MJ:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have MD:0≤(i)+(r)+(-1)*(w):=OC ws
  have Mq:0≤(-476)*(i)+114*(b)+525*(v)+(-148)*(k)+(-120)*(r)+250*(e)+104*(w)+(-39)*(c)+(-250)*(j)+98*(G)+(-97)*(f)+(-98)*(t)+113*((a/2))+(-1):=OC KG
  have NJ:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have Ms:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have Lr:(0≤(c)+(-3)∨0≤(-1)*(c)+2):=OC ii
  have NP:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have Nb:(0≤((t/2))+(-6)∨0≤(-1)*((t/2))+5):=OC ii
  have Nk:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have OV:(0≤(((r-f)/4))+(-6)∨0≤(-1)*(((r-f)/4))+5):=OC ii
  have PK:(0≤((t/2))+(-16)∨0≤(-1)*((t/2))+15):=OC ii
  have O9:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have RG:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have Ri:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have TU:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have TG:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have VE:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have VX:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have Xa:(0≤(k)+(-2)∨0≤(-1)*(k)+1):=OC ii
  have Xd:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have Xk:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have pQ:(0≤((t/2))+(-17)∨0≤(-1)*((t/2))+16):=OC ii
  have sN:(0≤(k)∨0≤(-1)*(k)+(-1)):=OC ii
  have sO:(0≤(r)+(-3)∨0≤(-1)*(r)+2):=OC ii
  exact P1.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,⟨LS,LU⟩⟩,⟨Kp,⟨KN,La⟩⟩⟩,⟨⟨Ku,⟨KV,KL⟩⟩,⟨MI,⟨MU,MJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨MD,Mq⟩,⟨NJ,⟨Ms,Lr⟩⟩⟩,⟨⟨NP,⟨Nb,Nk⟩⟩,⟨OV,⟨PK,O9⟩⟩⟩⟩,⟨⟨⟨RG,⟨Ri,TU⟩⟩,⟨TG,⟨VE,VX⟩⟩⟩,⟨⟨Xa,⟨Xd,Xk⟩⟩,⟨pQ,⟨sN,sO⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(e)+1:=OC eu
  have x3:0≤(a):=OC an
  have x4:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x5:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have x6:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x7:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x8:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x9:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have KW:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LH:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LS:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have LU:0≤(a)+(-2)*((a/2)):=OC ii
  have Kp:0≤(G)+(-32):=OC gl
  have KN:0≤(-1)*(e)+(j):=OC je
  have La:0≤(-1)*(i)+(-1)*(v)+(e):=OC iv0
  have Ku:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have KV:0≤(r)+(w)+(-1)*(a)+(-2)*(G):=OC wa
  have KL:0≤(-1)*(r)+(-1)*(w)+(a)+2*(G):=OC wa
  have MI:0≤(i)+(-4)*(v)+2*(r)+(-1)*(w):=OC wi
  have MU:0≤5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+4*(G)+2:=OC wu
  have MJ:0≤(-476)*(i)+114*(b)+525*(v)+(-148)*(k)+(-120)*(r)+250*(e)+104*(w)+(-39)*(c)+(-250)*(j)+98*(G)+(-97)*(f)+(-98)*(t)+113*((a/2))+(-1):=OC KG
  have MD:(0≤(((k-r+w)/16))+(-2)∨0≤(-1)*(((k-r+w)/16))+1):=OC ii
  have Mq:(0≤(((k-r+w)/16))+(-3)∨0≤(-1)*(((k-r+w)/16))+2):=OC ii
  have NJ:(0≤(r)+(-22)∨0≤(-1)*(r)+21):=OC ii
  have Ms:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have Lr:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have NP:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have Nb:(0≤((G/64))+(-1)∨0≤(-1)*((G/64))):=OC ii
  have Nk:(0≤(f)∨0≤(-1)*(f)+(-1)):=OC ii
  have OV:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have PK:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have O9:(0≤(((r-f)/4))+(-16)∨0≤(-1)*(((r-f)/4))+15):=OC ii
  have RG:(0≤(a)+(-2)∨0≤(-1)*(a)+1):=OC ii
  have Ri:(0≤(t)+(-10)∨0≤(-1)*(t)+9):=OC ii
  have TU:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have TG:(0≤(((r-f)/4))+(-5)∨0≤(-1)*(((r-f)/4))+4):=OC ii
  have VE:(0≤2*(i)+(-2)*(v)+2*(r)+(-4)*(e)+(-1)*(w)+4*(j)+(-1)∨0≤(-2)*(i)+2*(v)+(-2)*(r)+4*(e)+(w)+(-4)*(j)):=OC ii
  have VX:(0≤(r)+(-23)∨0≤(-1)*(r)+22):=OC ii
  have Xa:(0≤(a)+(-4)∨0≤(-1)*(a)+3):=OC ii
  have Xd:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have Xk:(0≤(f)+(-1)*((a/2))+(-1)∨0≤(-1)*(f)+((a/2))):=OC ii
  have pQ:(0≤(-2)*(r)+(w)+2∨0≤2*(r)+(-1)*(w)+(-3)):=OC ii
  have sN:(0≤(w)+(-1)*(a)+(-41)∨0≤(-1)*(w)+(a)+40):=OC ii
  have sO:(0≤(a)+(-4)*(f)+3∨0≤(-1)*(a)+4*(f)+(-4)):=OC ii
  have x46:(0≤(f)+(-1)*((a/2))∨0≤(-1)*(f)+((a/2))+(-1)):=OC ii
  have x47:(0≤(-2)*(f)+((a/2))+2∨0≤2*(f)+(-1)*((a/2))+(-3)):=OC ii
  have yM:(0≤(a)+(-1)*((a/2))+(-3)∨0≤(-1)*(a)+((a/2))+2):=OC ii
  have x49:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have x50:(0≤(k)+(-27)∨0≤(-1)*(k)+26):=OC ii
  have x51:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have x52:(0≤(i)+(f)+(-1)*((a/2))∨0≤(-1)*(i)+(-1)*(f)+((a/2))+(-1)):=OC ii
  have x53:(0≤(r)+(-1)*(a)+(-20)∨0≤(-1)*(r)+(a)+19):=OC ii
  have x54:(0≤(a)+(-1)*(f)+(-3)∨0≤(-1)*(a)+(f)+2):=OC ii
  have x55:(0≤(a)+(-3)*(f)+1∨0≤(-1)*(a)+3*(f)+(-2)):=OC ii
  have x56:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have x57:(0≤(-2)*(r)+(w)+3∨0≤2*(r)+(-1)*(w)+(-4)):=OC ii
  have x58:(0≤(r)+(-3)*(a)+(-14)∨0≤(-1)*(r)+3*(a)+13):=OC ii
  have x59:(0≤(i)+(r)+(w)+(-2)*(G)+(f)+(-5)∨0≤(-1)*(i)+(-1)*(r)+(-1)*(w)+2*(G)+(-1)*(f)+4):=OC ii
  have x60:(0≤(j)+(-1)∨0≤(-1)*(j)):=OC ii
  have x61:(0≤(f)+(-5)∨0≤(-1)*(f)+4):=OC ii
  have x62:(0≤(r)+(-26)∨0≤(-1)*(r)+25):=OC ii
  have x63:(0≤(k)+(-20)∨0≤(-1)*(k)+19):=OC ii
  have x64:(0≤(r)+(-27)∨0≤(-1)*(r)+26):=OC ii
  have x65:(0≤(t)+(-13)∨0≤(-1)*(t)+12):=OC ii
  have x66:(0≤(((r-f)/4))+(-7)∨0≤(-1)*(((r-f)/4))+6):=OC ii
  have x67:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have x68:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  exact P2.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,x7⟩⟩⟩,⟨⟨⟨x8,x9⟩,⟨KW,LH⟩⟩,⟨⟨LS,LU⟩,⟨Kp,⟨KN,La⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ku,KV⟩,⟨KL,MI⟩⟩,⟨⟨MU,MJ⟩,⟨MD,Mq⟩⟩⟩,⟨⟨⟨NJ,Ms⟩,⟨Lr,NP⟩⟩,⟨⟨Nb,Nk⟩,⟨OV,⟨PK,O9⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨RG,Ri⟩,⟨TU,TG⟩⟩,⟨⟨VE,VX⟩,⟨Xa,Xd⟩⟩⟩,⟨⟨⟨Xk,pQ⟩,⟨sN,sO⟩⟩,⟨⟨x46,x47⟩,⟨yM,⟨x49,x50⟩⟩⟩⟩⟩,⟨⟨⟨⟨x51,x52⟩,⟨x53,x54⟩⟩,⟨⟨x55,x56⟩,⟨x57,⟨x58,x59⟩⟩⟩⟩,⟨⟨⟨x60,x61⟩,⟨x62,x63⟩⟩,⟨⟨x64,x65⟩,⟨x66,⟨x67,x68⟩⟩⟩⟩⟩⟩⟩
end EP78x625
namespace EP78x893
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(Kh 24 (Kh 12 (Kh 6 (Kh 3 (Kh 1 Arx Fwc) (Kh 4 AJ2 (Kh 5 Aqc (Ly GiV)))) (Kh 9 CXi (Kh 10 BNi (Kh 11 BQx Dc1)))) (Kh 18 (Kh 15 (Kh 13 BXY (Kh 14 BLJ Bye)) (Kh 16 BPQ (Kh 17 B1x BGJ))) (Kh 21 (Kh 19 CSG (Kh 20 BAB CzK)) (Kh 22 (Ly CNZ) (Kh 23 BPS (Ly Gic)))))) (Kh 36 (Kh 30 (Kh 27 (Kh 25 Cdo (Kh 26 DRL B5l)) (Kh 28 CNU (Kh 29 BvV BvU))) (Kh 33 (Kh 31 Bh1 (Kh 32 CSO Cj6)) (Kh 34 (Ly EwD) (Kh 35 EwT C8G)))) (Kh 42 (Kh 39 (Kh 37 EKU (Kh 38 (Ly (Mu (Kr Kt (KH BHL Aky)) (Kr Kt (KH BY9 BB3)))) CrJ)) (Kh 40 (Ly (Mu (Kr Kt (KH BHL B12)) (Kr Kt (KH BY9 CzN)))) (Kh 41 BkP (Ly (Mu (Kr Kt (KH AZ2 Ewb)) (Kr Kt (KH BPN GiL))))))) (Kh 45 (Kh 43 BdT (Kh 44 BZA BVO)) (Kh 46 (Ly (Mu Fwb Hmj)) (Kh 47 CSQ (Ly (Mu (Kr Kt (KH (KH BSQ BbP) Apy)) (Kr Kt (KH CXk AUV))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private def Zu:=BE 398214 0x102e816e1520
private def ddb:=BE 791940 0x3fedf84005
private def ddc:=KA 36 (BE 791939 0x3fac807) ddb
private def ddd:=KA 36 (BE 791939 0x7fe07) ddb
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 21 (KA 24 (KA 25 (KA 26 (KA 27 (KA 28 (BE 1737615 0xe27dbc00008c9e065103278dd0570dd25700520e27172e0f3d06228) (BE 1876624 0x58ff10b39403c4002464fa327c6ec15e1bb457802cd8e00be5087c0568)) (BE 1475214 0x2e5c3895e000164f0b1c64f3742b8dd4ae01402b72f10dc)) (KA 29 (KA 30 (BE 1327759 0xb1c01e8c4a03c40393dc9e1bb10986ee4262d300fadd7c61) (KA 31 (BE 1614479 0x18512bf1920026f1800ce4fc81464fcddceeeb241d0803fc499079329) (BE 1331855 0x2e0af884e482380f100727b93c3769bb9098b4c03eb9641))) (KA 31 (KA 32 (BE 1479312 0x324cf4d55e009bc4004b2a902193e6ec2bc6ecb24bd0007f88641c991) (BE 1610640 0x14c7dd007880046e060b4e193e3760af0dd8298cabc5497b8829071321)) (BE 1328015 0x486457a48238078801c9e72783760578376d69884f972a81)))) (KA 27 (KA 33 (KA 34 (KA 28 (BE 1745552 0x713f6500780001c9ce4e0dd02b83750ae32e194171001b2e5c3cf43114) (BE 1737615 0xca36c7f6f000023279193c6e82b86e92b8028858e01f972e158f094b8)) Zu) (KA 35 (BE 1745552 0x389f728008c780001c9ce4e0dd02b83750ae32e194171001b2e5c3cf43114) (BE 1745552 0x817c056b50008a5dea5de53210714ca41c674328081002f94125fc387c2e24))) (BE 1479311 0x120ec083c4004e4fb93e6ec2bc6ed2bc2d38b1e01be22f00568))) ddc) (KA 22 (KA 35 (KA 24 (KA 38 (BE 1745806 0x2bcb89f015c7800000b971940e4e06e89ba6029388b938928e3270) (BE 132485 0x340cb000)) ddc) (KA 32 (KA 36 (BE 2011794 0x5abf840bf651008c01097e84bbc5320838532594020e19d12048b526503271af02168) ddb) (KA 39 (KA 40 (KA 41 (BE 1745807 0x3280dfc0783b1fc05f0000b9759381ba02b81ba42b800a2b1b64e24fb9) (BE 1344400 0x1a42f07fe017c00f278dd0570dd257056615380f554e32787b0271)) (BE 1745809 0x2940b51c0be893f011c02025fd25de299041c299093c5070ce80af10812e500bc7b)) (KA 36 (BE 791939 0x17fe07) ddb)))) (KA 27 (KA 28 (BE 1733521 0x713f0000c9e065123278c815c01bb55c02907121e3f1e03c1972e158f094b8) (KA 33 (KA 42 (KA 25 (KA 37 (KA 29 (KA 30 (KA 43 (KA 44 (KA 45 (KA 46 (BE 1881232 0x328a16aa205fa005025df24bbe14cc14e014cc54e019d42814b94424bfc114881d650) (BE 1881232 0x20f829c1d6aa205fa005025df24bbe14cc34cc54e019d42814b94424bfc114881d650)) (BE 1745809 0x83829c796a008f02fc008087d49778a641070a644a7139d0a04b94092fe168109f58)) (BE 132484 0x81418f)) (BE 132230 0x39248d42)) (BE 1876880 0x3c595f00e02d3f848c73a1004064fa193e1bb16ec83813842d35cb8c360)) (BE 1876880 0x1e200fcaf0b4fe15c1ce84010193e864f86ec0af06ed1530b4d72e10e04360)) ddd) (KA 34 (KA 37 (KA 30 (KA 43 (KA 47 (BE 1610896 0x163e4f02e222c61000386232783740570374163095c1694ae5c2b1e12970) (BE 132484 0x8d41ce)) (BE 132230 0x39248d42)) (BE 1610638 0xb4a1e0b886af4b188000c9e8c9e1ba2dd45480475cb8a7588f98)) ddd) Zu)) (BE 664968 0x12213f01b045018100)) (KA 35 (KA 37 (KA 30 (BE 1880976 0x1e23c4fce512ca2c004327964f03760f600dd93d80cba4e258b978499a0f6e8) (BE 1745807 0x781e27ce50457b000193964e06e89ba79707b02e23172e0e8d05ca8)) ddd) (KA 36 (BE 2011793 0x16afe102f80bc01012ef84bbc5320838532883867419402048b5265065f8e1e2e20) ddb)))) (KA 35 (KA 36 (BE 1745808 0x78fe389f00fcb97600064e1940e4e06e80ae06e90ae002938823c293ee37f0) ddb) (KA 36 (BE 2007697 0xb57f0817c03e12fe00f0080977c25de53210714ca41c67432808125a9650a4f0820) ddb))))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(Kh 22 (Kh 11 (Kh 5 (Kh 2 AyL Fwf) (Kh 8 (Kh 6 Aqc (Kh 7 Dc3 APm)) (Kh 9 BD1 (Kh 10 Bfx BNi)))) (Kh 16 (Kh 13 (Kh 12 BQx Dc1) (Kh 14 BXY (Kh 15 C8O Ebk))) (Kh 19 (Kh 17 DRQ (Kh 18 A4N BGJ)) (Kh 20 Byk (Kh 21 CXq DRO))))) (Kh 33 (Kh 27 (Kh 24 (Kh 23 CzK (Ly Gic)) (Kh 25 CSS (Kh 26 CST DRR))) (Kh 30 (Kh 28 C8Q (Kh 29 Bh1 B5l)) (Kh 31 DRL (Kh 32 CNU BvV)))) (Kh 38 (Kh 35 (Kh 34 EwT BvU) (Kh 36 BdT (Kh 37 Bm1 Cdq))) (Kh 41 (Kh 39 (Ly EwD) (Kh 40 (Ly Ewg) CXn)) (Kh 42 (Ly (Mu EKb EKc)) (Kh 43 CSO (Ly Cj0)))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 32
private abbrev lld:=BE 1606544
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 24 (KA 25 (KA 26 (KA 27 (BE 1872529 0xc87f29400c0a554c9fb5f019252913e001fe3fcf182910e26710920f0e8e86144) (BE 660867 0x1f80907)) (KA 28 (KA 29 (KA 30 (KA 31 (KM (BE 1737616 0x907ec283c0042e0000515232795705718525110906289120e0c0904da8) (BE 1872784 0xb4fe2461e61a3899c1e20cf00090c9f3530a9899cc2d3d0cbae341510)) (BE 1471375 0x120e49050858f0042e000169964f35c2b8885aa2d44d50c1778)) (KA 33 (BE 1610381 0x1c444836168f04008c9eb7437400fb489a804eb9727a6436c) (BE 1344397 0x120ace142e9e0400b279dd0dd34963c59729431081))) (BE 1340301 0x48210baf02000ce9c9e4dd8376eb02265ca618881)) (KA 6 (BE 1446798 0xafc9bb81e30dde2040a727e1bb939d0c8b641c1c4989329) (KA 29 (KA 31 (KA 33 (KA 30 (KM (BE 1737616 0xe27dd78eb83c006be000065d2327a051d72a310e25829972e0e9905d08) (BE 1872784 0xb4fe2461e61af899c1e20cf00090c9f553133985a795300cbae341510)) (BE 1610637 0xe21120cabc8f02002327a6e9da426aadd35cb89e9886d8)) (BE 1475469 0x15f4cadaaf278100264f5ba666dba090649ac1719c50)) (BE 1454991 0x172e4e240af91af01e20d7c002d32c9ea88d7a147b51a2c1c98)) (BE 1344397 0x1208af2781000ce1c9eb74d580897741729431081))))) (KA 34 (KA 28 (KA 35 (KA 29 (KA 36 (KA 31 (KA 37 (KM (BE 1737362 0x241f00d860085c00028aa327aae15cc2a51212090bf90a214a8a241c302426d4) (BE 1733522 0x13865a7ecc983c60010c9e720641f051002d32f1f8f01e06f1113e108307248)) (BE 398214 0x1026819e2520)) (BE 1741713 0x48399018302160000b488c9e4ae0571429144a17f0850428944c5431770)) (KA 31 (KA 30 (KM (BE 1733522 0x71b032eae27d993078c002193ce40c83e0a2087121e3f1e03c2172e15b5095e8) (BE 1872786 0x5a7f1230f30d1cd9e0012193e1121530a9899cc2d3978fe1e20f110cbae341510)) (BE 1745808 0x4d695f0c2e8009193e0f106ec1bb319cfc7f07881e22e21120e13b908a98)) (BE 1606545 0x20d8169b5cb91c48a336700023278440a90a91335f1f878078555383d78))) (BE 1602449 0x227a241064c3c60005513279c81907c1442f1f8f01e045caef8560)) (KA 29 (KA 31 (KA 38 (KA 33 (KM (BE 1737618 0xa32e27dd19b380000f4a464f08815215226681c4878fc3c03c2172e0e9905d08) (BE 529797 0x10101fa0b)) (BE 398214 0x48e819e2520)) (BE 1745808 0x2be009f0ba002464f83c41bb06eced309acbc7f07881e22e21120e0ee1063d8)) (BE 1610640 0x42cd72e78810b4000120c993c1e01ba0dd3199f8fc1e00f0a6231950)) (lld 0x120810bc000ce13278780dd0dd3560222f1f87807811729431081))) (KA 29 (KA 31 (KA 33 (KA 39 (KA 30 (KM (BE 1737618 0x1afc051e27dd792f08000cba464f40a3ae54621c48d7fc6b86ba172e0e9905d08) (BE 1741713 0x1bb50905a7e0d619315791904004327c6e92a42d23bbf86e837471a8110)) (BE 1741712 0xddaf10ac62af2320800864f8dd1b48084eb77f0dd06ea172e1217078f8)) (KA 30 (KM (BE 1737618 0xa3c4fbaf25e00d7c0000cba464f40a3ae54621c48d7fc6b86ba172e0e9905d08) (BE 1872786 0x648da7f123009c26be7e300090c9f4c9178922402d3978fe1e20f110cbad200c70)) (BE 1614737 0x26b484c1c42ddc4af4000b2706b861304d49693f1f81e007845cb8b1f89a38))) (lld 0xdd02be94adaaf40023278781dd3333f1f8780781241913581719c50)) (BE 1741457 0x15172ef102bd1786bc0005a48c9f014b5d28d6bfe35c35c0171a2ce48)) (lld 0xdd41208af4000ce13278781dd3560222f1f87807811729431081))) (KA 6 (BE 1872529 0x578046c901bbc008811193eabd6ecf380645b77f9bb1bb0241ce21009991) (BE 1410 0x366)))) (KA 35 (KA 29 (KA 6 (KM (BE 1868434 0x5fff0118081932788193ed78c94f044085ff1e3f9e23c415071100ca0dea638) (BE 1741713 0x135fa712800864f07802b8374c66335178fc1e00f019b0858214845f1bf0)) (KA 28 (KM (BE 1868690 0xbffeccd004064c8f10193e7243249e044042ff878fe3c43c45108a83837fa0b4b8) (BE 2012050 0x2957df01338a001087e3c33f0a7014e007111e61a5432e7e12e025c1e0243cc34886270)) (KM (BE 1868690 0x2fffb057f004064c8f10193eb249e044042ff878fe3c43c43241108a83837fa0b4b8) (BE 2012050 0x2957db6f338a001087e3c33f1a7003888f30d2a1973f097012e05380e0243cc34886270)))) (KA 40 (KA 6 (KA 41 (BE 1602448 0x3787900ae265a0004d64c9e3c05700ddb667e3f1e03c08bdc042cd52) (KA 42 (KM (BE 529797 0x282f8890a) (BE 1876881 0x1bcb1c455f7c047008897785a81070a64c9b1af86d5f85a816a051c0406864486c1)) (lld 0x171933bc135d2bed0023278780570dd3333f1f87807812418853c50))) (lld 0x5747c514cd000b813278780570dd3333f1f8780780850188c0c0)) (lld 0xcdc05752500013593278780570dd3333f1f878078110b8852f90890))) (KA 43 (BE 1602193 0x1c4807ff3e02bec38004d1d3278fb52b883f8ec39e5600ff1f9e0784fcf572e0bdd) (BE 1606289 0x241025a28001e24c9e4d85702010892b001fe3f1e03c1172950080841)))) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(Kh 46 (Kh 23 (Kh 11 (Kh 5 (Kh 2 AyL (Kh 3 AJ2 (Kh 4 DRT Aqc))) (Kh 8 (Kh 6 D4N (Kh 7 APm BD1)) (Kh 9 Bfx AUx))) (Kh 17 (Kh 14 (Kh 12 BLJ (Kh 13 C8O BGJ)) Hmv) (Kh 20 (Kh 18 DRO (Kh 19 EKd FwF)) (Kh 21 FM8 (Kh 22 EKe (Ly Gic)))))) (Kh 34 (Kh 28 (Kh 25 (Kh 24 FwJ CXn) (Kh 26 FwR (Kh 27 FwL C8Q))) (Kh 31 (Kh 29 EwZ (Kh 30 FwO Dpp)) (Kh 32 Bh1 (Kh 33 (Ly GiQ) BZA)))) (Kh 40 (Kh 37 (Kh 35 Ebx (Kh 36 FwK FwS)) (Kh 38 (Ly GiP) (Kh 39 Dps Cdr))) (Kh 43 (Kh 41 (Ly (Mu Gig Hmw)) (Kh 42 (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH Ae5 AtM) ASm) BdV) Cj5) D4S)) (Kr Kt (KH (KH (KH Bfz APe) CXp) CkC)))) CSQ)) (Kh 44 (Ly Fwh) (Kh 45 (Ly Gii) (Ly (Mu (Kr Kt (KH (KH AtM Gih) Apy)) (Kr Kt (KH BNj B9p)))))))))) (Kh 69 (Kh 57 (Kh 51 (Kh 48 (Kh 47 (Ly (Mu (Kr Kt (KH (KH (KH D4X Apx) Cj5) D4S)) (Kr Kt (KH (KH (KH FNL BA4) CXp) CkC)))) (Ly (Mu (Kr Kt (KH (KH Hmx APe) B9s)) (Kr Kt (KH (KH (OQ 3 Apx) BdV) CXr))))) (Kh 49 CSO (Kh 50 CHl (Ly (Mu (Kr Kt (KH (KH (KH (KH B9n CkA) Gh8) Ae5) Apy)) (Kr Kt (KH (KH (KH BvX C8S) (OQ 2 A1u)) AuB))))))) (Kh 54 (Kh 52 Dc2 (Kh 53 D4Q (Ly (Mu (Kr Kt (KH BE1 GiD)) (Kr Kt (KH Cj9 (AGA 7))))))) (Kh 55 (Ly (Mu Ewe Ewf)) (Kh 56 (Ly (Mu Hmr Gid)) (Ly (Mu (Kr Kt (KH Hmk EKf)) (Kr Kt (KH (KH AwE AuB) GiE)))))))) (Kh 63 (Kh 60 (Kh 58 (Ly (Mu Ewf Ewe)) (Kh 59 (Ly (Mu (Kr Kt (KH Apx GiK)) (Kr Kt (KH BA4 (AGA 8))))) (Ly (Mu (Kr Kt (KH Ebl CzN)) (Kr Kt (KH D4L B12)))))) (Kh 61 (Ly (Mu (Kr Kt (KH (KH Hms Ae5) BdV)) (Kr Kt (KH (KH (KH Hmt AuB) APe) Apy)))) (Kh 62 CNU Ebz))) (Kh 66 (Kh 64 (Ly (Mu AWz (Kr Kt (KH CXu Apy)))) (Kh 65 Dpv BkP)) (Kh 67 (Ly (Mu Gie Hm1)) (Kh 68 CNV (Ly (Mu Gip Eb4))))))) (Kh 81 (Kh 75 (Kh 72 (Kh 70 (Ly (Mu (Kr Kt (KH Apx EKX)) (Kr Kt (KH BA4 (AGA 10))))) (Kh 71 (Ly (Mu (Kr Kt (KH CNW BdW)) (Kr Kt (KH CkB BdX)))) (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH (KH (KH Aw5 CkA) BkM) B9o) ASm) Apx) Ebl) CzJ)) (Kr Kt (KH (KH (KH (KH (KH (KH (KH CzO C8S) A1u) (OQ 2 AuB)) AsR) BA4) D4L) C8M)))))) (Kh 73 (Ly (Mu (Kr Kt (KH (KH B9p BE1) (AGA (-29)))) (Kr Kt (KH (KH Gih Cj9) (AGA 28))))) (Kh 74 (Ly (Mu (Kr Kt (KH (KH Apx CNW) (AGA (-15)))) (Kr Kt (KH (KH BA4 CkB) (AGA 14))))) (Ly (Mu Giq Hm2))))) (Kh 78 (Kh 76 (Ly (Mu (Kr Kt A1u) (Kr Kt (KH BkM Apy)))) (Kh 77 (Ly (Mu (Kr Kt (KH (KH (KH (KH Bfy CkA) Gh8) Ae5) Apy)) (Kr Kt (KH (KH (KH Ebj C8S) (OQ 2 A1u)) AuB)))) BvU)) (Kh 79 (Ly Ewk) (Kh 80 (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH (KH (KH (OQ 8 AiZ) (OQ 16 AwF)) (OQ (-8) A1u)) (OQ (-12) AuB)) BY9) EwX) (OQ (-20) BVL)) (OQ 42 BIu))) (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (OQ (-8) AiZ) (OQ (-16) AwF)) (OQ 8 A1u)) (OQ 12 AuB)) BHL) (OQ (-4) ASm)) (OQ 20 BVL)) (OQ (-42) BIu)) Apy)))) (Ly (Mu (Kr Kt (KH (KH AtM BA4) (AGA 7))) (Kr Kt (KH (KH BNj Apx) GiD)))))))) (Kh 87 (Kh 84 (Kh 82 (Ly (Mu (Kr Kt (KH BE1 CzN)) (Kr Kt (KH Cj9 B12)))) (Kh 83 (Ly (Mu (Kr Kt (KH ATc BB3)) (Kr Kt (KH Byd Aky)))) (Ly (Mu (Kr Kt (KH AZ2 (AGA (-25)))) (Kr Kt (KH BPN (AGA 24))))))) (Kh 85 (Ly (Mu CSU FM6)) (Kh 86 (Ly (Mu Gir FNP)) Eby))) (Kh 90 (Kh 88 CST (Kh 89 FwQ Fwa)) (Kh 91 CkG (Kh 92 EKg (Ly (Mu (Kr Kt (KH AZ2 (AGA (-21)))) (Kr Kt (KH BPN (AGA 20))))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 27
private abbrev llc:=BE 2011794
private def Zu:=BE 132483 0x20488
private def ddb:=BE 132483 0x2f451
private def ddc:=BE 661124 0x24fd2fc007
private def ddd:=BE 661124 0x2efd2fc007
private def dde:=BE 669070 0x4f79b84fe44026040d060245002010200
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 23 (KA 24 (KA 25 (KA 26 (KM (KA 28 (KA 29 (KA 30 (KA 31 (BE 2282130 0x2044ce1c01b009808d855d931488ab811b81f8fd57401e4825f2973fc4b984b998d8a11554b560) (BE 1741713 0x9507907cd2362011b38990376264f9320180fc7f0f10788f1087e102bd8)) (BE 1741457 0x12227cc0138d9009b39320dd9327d57830015eef1fc788789e201395991)) (BE 1876881 0x1d70a1fee5f10045b812d41bb1193e4af054cc9ff83c404f17100051e7c26c0)) Zu) (KA 5 (KA 32 (KA 33 (KA 34 (BE 2282386 0x1fd802cd5bc0fc3e6cc01002cd20c081f340b361c67118b886549103f0440080080ba3ec4be718970) (BE 2139027 0xa5c0a9013921b7e1bb245cf800014722980dd0a3c327115cc117203c7e078004af8cecd7b1)) (BE 2413459 0x64941f7c965efc3e6c8fecf80040195c868c07cd06578719c462e2f8f17f601103f04400d4f804ef76d5b1)) (BE 2143122 0xcad35b7e0dd865711c4f80004ca046e8b2710ae21504e20078fc0780e5e172ce7f03820)) (KA 31 (BE 132483 0x311c5) (BE 2007954 0x2bcfd0fc3760ff09c4f800057206d44dd1c9cc541710078fc0f0011261603e2c20f0)))) (KM (KA 28 (BE 1876625 0xa1febae65f20096e096a1bb2327d2bc2a600793ff0f1027971000a79f1360) Zu) (KA 5 (KA 32 (KA 33 (KA 35 (KA 34 (KA 36 (KA 37 (KA 38 (KA 39 (KA 40 (KA 41 (BE 2151314 0x54ec1cd4111b01fd914cc01ffd5fe00140d58553b16ac84bbd553a0b57f02d50555855b4d7e003080) (BE 132229 0x167144a)) (KA 42 (KA 43 (BE 1746066 0xf7804edbf127619cc01021c2a080dd821d0193e39303ea0120a5e3f81e203c409799dee1) (KA 44 (BE 263556 0x8080e2d) (KA 45 (BE 1610898 0x20b82bd3c43de5cc000578882e0dd057c064f07904d867e3f03c00f0046b99a1c38e0) (KA 46 (BE 2274194 0x2fc9acd6f9a00cefebc0fe008059a51f86cd80719e63f1afc0440fc44000800c0ba3ec4f1301a2d8) (BE 132229 0x105390a))))) (KA 47 (BE 1610640 0x3b4758d8d788d93f077760046e8993d574fc7e0f00dd05cbb55383d78) (BE 2003856 0x1529651602029980a9ddf57f0040ae4ae80977e5abf16a00aab04016c6f74097a8)))) (BE 2274193 0x62f0bf206047e6803fb3af03f802016691811b3601c67e440fc44000800c0ba3ec4f1301a2d8)) (BE 1745810 0x5ce41956b89007ec33b00410e2a081bb08740c9f25787d40482af1fc1e2078825e6ef71)) (KA 39 (BE 132483 0x215cd) (BE 2007952 0x2bc50e0b340dd0711b2cfe0004b19e4e62a10f1f81e03a500b97613fa3820))) (BE 1610641 0x8b986e87101520957013c001472503928f8327848282ba78fc1e00f0067777b1)) (KA 48 (KA 49 (KA 50 (BE 2142867 0x12a30b805382bf875d1c4fc002095215e0dd8956327915e0a9a712078fe0f1141c6eb003ce61) (BE 263559 0x10101a04bf041)) (BE 2143121 0xe001eb80671ba22a575b7e72b88e27c00026506c9c42b99c400f1f80f01cbc2e5997b1)) (BE 1065867 0x2806f8104bfa308f91201368256))) (KA 51 ddb (KA 52 (KA 53 (KA 36 (KA 55 (BE 2139026 0x2e613740a900ffc200479a9fb1c4f8000147215c68f0c9c457371003c7e0780054d8cecd7b1) (KA 56 (BE 1737617 0xe033ac06ff13e000d5c374464f0940ae15241c4878fc3c03c0172ecaa703d78) (BE 2139027 0x217428e67580bf9a9fb1c4f8000147215c0dd0a3c327115c0a9271003c7e0780054d8cecd7b1))) (BE 1745810 0x1ba054807f297ddcc011f89f000028e59f0d1e19381f002b9b880f1f81e00780cecd7b1)) (KA 57 (KA 58 (KA 59 (BE 2413459 0xf9a05f9019e02e4b2f7ecfecf80040195c868c07cd06578719c462e6fec02207e08801a9f009deef9d60f8f0) (BE 2143123 0xb080d72549883f6a9df000812a9232053212ac025de48381fd2a9c05abf05a83c58065bd847cc4850)) (BE 1745555 0x12164c0e063b98023e27c00028eb3e06e8a3c64e0f802b8297e7103c7e0f007819d801ebd9)) (BE 132739 0x10d191))) (KA 31 (KA 60 (BE 1741714 0x1ebc03f242c4c0e04bab8064fde30e27c000d5c0dd1193c3e04a5f5c4078fc1e00f097b1) (BE 394631 0xbb0a22616247e5)) (BE 1745555 0x12164c0e04bcf815e00ff13e00014759f037451e32707c1297e7103c7e0f007819d801ebd9))))) (BE 2143122 0x1dd002b26b6fcec611c4f80004ca046e8b2710ae01b81eb89c400f1f80f01cbc2e5997b1)) (KA 31 (BE 132483 0xc4d) (BE 2278290 0x30b00af9eb6fe76344713f00024ca223762c9e41ba0074271201e3f80f10e5f0b973a6c07740))) (KA 61 (BE 2007698 0x716043c15f875a389f00032a83489ba72722b82a5388078fc1e050612a003efd0c08) (KA 31 (BE 132483 0x311c5) (BE 2278290 0x2e5c0778af9eb6fe76344713f00024ca223762c9e41ba0074271201e3f80f10e5f06163a6c07740)))))) (BE 1872530 0x23422477389f80123ba5910dd9193e5ec2bc3740e887131e3f8f10f14ad217bd)) (KA 62 (KA 26 (KA 36 (KM (KA 28 (BE 2146962 0x176ff0078f9cd0110968b9b47cd89690719f58bc3e68212564ff22042c99fec14a047fba0a91c) Zu) (BE 2409106 0x12e00ce656011c39ff22ac82d4708d8f80080cad00704550cae3f1c8db91a831b0810e7804fdd84050)) (KA 63 (KA 64 (KM (BE 2146963 0x35880d7466011c40fcf9b22cdf043be004035855301f348adad31725f84438440fc4404edc29f4af61) (BE 2409106 0x880324808fd4ffe7cd90d03a1fd9f002032ba3460f9a00707ea131725f87fb10353f8cacead9)) (KM ddc (BE 2409106 0x1924110008bd4ffe7cd90d03a1fd9f002032ba3460f9a00707ea131725f87fb10353f8cacead9))) (KA 66 (BE 2151057 0x4fa529740970067340e809d156a363e001025397af4115473ec689486dc86a0a360017f5713b59) (BE 2147217 0xd4fda20011ff9b1277b8fecf80080657234607cd0caf01c67931712fc1fec532b119ee8c920)))) (KA 33 (KA 67 (KA 51 (KM (BE 1741458 0x50fe75c8d7680424976c6ec494193eabc54c00ff1fc788279e209591cfc1364) (BE 2413458 0x17e50880015df3602ff53ffa09dee0fecf80040195c868c07cd06578719c462e6fec2d4f900b879d60f8f0)) (KA 68 (KA 54 (KM (BE 1741458 0x3ae02fd0ff0d7680424976c6ec494193eabc54c00ff1fc788279e209591cfc1364) (BE 2413458 0x17e5488000fdf36035f53ffa09dee0fecf80040195c868c07cd06578719c462e6fec2d4f900b879d60f8f0)) (KA 69 (KA 64 (KA 70 (KM (BE 1741458 0x3ae035d0ff0d7680424976c6ec494193eabc54c00ff1fc788279e209591cfc1364) (BE 2413458 0x7cd817e50880049f53ffa09dee0fecf80040195c868c07cd06578719c462e6fec2d4f900b879d60f8f0)) (KM (BE 1741458 0x3ae055d0ff0d7680424976c6ec494193eabc54c00ff1fc788279e209591cfc1364) (BE 2142866 0x2c3005cb50127e2ff832de2a77c00412aa46414c8956025de90707f554e5e2d12a211f32428))) (KA 63 (BE 2413203 0x212004e7881b1a04d868570fecf800806c6457107cd2ed9231703e64fec1805fcc028c02a12c9708005a0) (KA 71 (KA 70 (BE 2413459 0xf9b02fca597809f84ef707f67c00200cae434603e6832bc38ce231737f606a7ff1a9f0d4f900b879d60f8f0) (KA 72 (KA 73 (BE 2683539 0x4258046f2c009fe89e0bf1be001a050650f2e05da42833154dc8947026852fc6125cff24b9892e682f31a71a15bc8) (BE 2011793 0x11458a6417f08fe601f2d404b8a33953be0020b5d7bc3cbc0977a41c0c8fd538017d686399)) (BE 2016145 0xee80e5e084878b5c05a8097bad854ef800234e40a0e0a070c4f110709b7254e53dc14731))) (BE 132232 0x440bfc4540400)))) (KA 64 (KA 58 (KA 74 (KM (llc 0x59c03b164f035dabfc2726805078165b14cc3c104bbea0f158c00fb57f16aaa9c225914cf3670) (BE 2413202 0x44000fc42403de017f8269d87f67c004036322b883e686c68e33918b81f327f62c02a12c9dcf07210)) (KM ddd (BE 2413202 0x440005c42403de017f8269d87f67c004036322b883e686c68e33918b81f327f62c02a12c9dcf07210))) (BE 2016145 0x2d4b6a26c02e077d19854ef80020397287c0299072f097711070d4f254e5774153300bf0)) (KA 75 (BE 2142867 0x48500af10004eb0c077113d8a9df00104aa919053201280977a41c1fd553878bfcf163c5a2546399) (KA 76 (KA 77 (KA 78 (BE 2278035 0x113d9ae066cc02ba36009d26c07b46c7c0041346bca022a80e7dcfc7236e0d4546c0c93fcc931926009bb59) (KA 79 (KA 80 (BE 2142867 0x70001fdd5009c46ce077102d8e27f0018700a7006ee38080c9fa57c6285c4c7b9fcf723dc8026159926e0) (BE 2683795 0x863806c6009e294d1a3b813fd82e06317f0006c83938984706c6e1617c44cf80c232631612a64b121e820d9a04a97c6b9f0)) (BE 533642 0x103e5fac0abf6200193060))) (KA 58 (KA 81 (BE 2278290 0x299342a065700beee8a3fa043d2cc0a9df00044644595e12ee220e6a9c11bff88df08df4ffb0b870) (BE 1745809 0x200728c6f15878026fc4f8000058248011bf05cb8c9c4570237d388a64091222cc0)) (BE 1745809 0x51801bc783f14e00703df89f00000b049001ba05cb8c9c4570237d388a64091222cc0))) (BE 262791 0x2306b9203b500)))))) (KA 52 (KA 74 (KM (llc 0x59c043164f02fdabfc2726805078165b14cc3c104bbea0f158c00fb57f16aaa9c225914cf3670) (BE 2413202 0x440015c424031e017f8269d87f67c004036322b883e686c68e33918b81f327f62c02a12c9dcf07210)) (KA 53 (KA 36 (KM ddd (BE 2278545 0x25c422a80d4403fc0b91dd3f9057e608d8f800200e00436e170107e3846dc71b02ee920408211680)) (KA 75 (KA 65 (KA 82 (BE 1746063 0x153add2a66812d48a640fe807fd62b8b1c40203a42279492ef141d3f504db91) (llc 0x1f00399bb054c03f12cd017e77120be0010a3d584347c64f22bc00f9040f1fc1e2078a9a857b9)) (BE 2016400 0x14cd28e6216a414c807f403ff53d7ece0a9df000201cb8a1f023f6097708838d538aee83)) (KA 83 (BE 1615247 0x153b45a88a6407f4f800af6f61008074824f287a5025de141c9fa81a828183a0) (BE 2282640 0x2bcce9b360971045500d4403fc4247c9e67c000804d18aae41e7d81f8e10db8e79859dd04ed61)))) (KA 54 (BE 132739 0x101191) (BE 1745809 0x242e8f000fe60703bf3b0e27c0000a3967c06e851e19380fe02b814be9c45b9857b1)))) (KA 75 (KA 65 (KA 84 (KA 64 (KM (llc 0x782013b0c00ccb38164f02fdabfc362e805078165b14cc92efa83c563003ed5fc5aaaa708967529) (BE 2409106 0x424011ec6804e1681100093c02ff068570fecf80101b192b887cd20e33d31707ccbfb10300b8964f081)) (KM ddc (BE 2409106 0x424011ec6804e168910008bc02ff068570fecf80101b192b887cd20e33d31707ccbfb10300b8964f081))) (BE 2016401 0x2d45017ec16a5300b81afaf3054ef800100e5c50f802990337825dc220e0d4f12a715dd028e61)) (BE 2016401 0x14cd28e6216a4da881805c0d7fb382a77c0008072e287c014c807ec12ee110706a789538aee83)) (KA 84 (KA 83 (KA 53 (KA 66 (BE 2278544 0x2360f366813cccc9712456b84692e073c01013462149fc115401cfb87e3846dc048bdc09e1e2ed61) (BE 1746320 0x1bb011b181f56397084a5ccc1c20200dd84db819581bb80fc785b701952aadf0380e0)) (BE 1745552 0xe200a63c0047095880f81bf3b200051d140e45ce51e327040982b845cc0464ababd9)) (BE 2282641 0xaf33a6cd825c4f74407be381bf9e67c000804d18aae4022a839f607e38436e01091ca79859dd04ed61)) (BE 2015889 0x16a202b8b50056c02e06ba33153be001039750f80a643978977220e353d2a7002eee854cc05f8)))))) (KA 35 (KA 74 (KA 36 (KM (llc 0xb3813f6afe0b27a2726805078165b14cc3c104bbea0f158c00fb57f16aaa9c225914cf3670) (BE 2278289 0x12e012f02e045513515ee9fd057e611b1f00080700436e2e021f8e236e71b05dd28102088b40)) (BE 2016144 0x2d404bf53c0a6447f4023d19854ef80020397287c172f09771107354e5774153300bf0)) (KM ddd (BE 2413457 0x110006b9f344bf2ba9ffd04ef707f67c00200cae434616578719c462e6fec2d4f900b879d60f8f0))) (KA 75 (KA 48 (KA 51 ddb (BE 2016145 0xb51416a00aec02e82fc05fd19854ef80020397287c0299072f097711070d4f254e577414731)) (BE 2016401 0xe5e7b5120b5359bd860174458e153be00040397143e00d4fc65dc220e0d4f12a715dd028e61)) (KA 51 ddb (BE 2147473 0x9b3399dcd09715a707037f1b1f000404d188819a08aa01cfb87e380579e036e0370b946c147aba2ed61))))) (KA 75 (KA 48 (KA 64 (KM (BE 2012050 0x1b3803b9675b57f02c9e44e4c80503c0596c29983c1025df283c2b19dabf85aa55382258b981) (BE 2142866 0xb5007f214053f17f8b0c865bc54ef800825548c829912ac04bbd20e0feaa9cbc5a2546399)) (KM ddc (BE 2142866 0xb5006f214053f17f8b0c865bc54ef800825548c829912ac04bbd20e0feaa9cbc5a2546399))) (BE 2016401 0x1cbd82d4d66f75a899805c48b1c2a77c0008072e287c014c865dc220e0d4f12a715dd028e61)) (KA 83 (KA 25 (KA 66 (BE 2278544 0x2360f366813cccc970073c8ad768d25cc01013462149fc115401cfb87e3846dc048bdc09e1e2ed61) (KA 31 (BE 2147472 0x7f61cb6c71ace344001cf8b128c727e0020067823ac03e680d0ae038cf14a3f81f3011a4b3ab61) (BE 2147216 0x43e6c97007b9b7a24d834c00b54c46c7c00201941a2a832887e391a8946c003f112889bc0))) (BE 2146961 0x5aa0498c02c1467953bf0014397a10f98a66397c0977d20f053202c0d4e802ff3466d80670)) (KA 48 (BE 1880723 0x38e80d640b407788001b696f713f0008478a6f03760b97993c8af1dd13890f1fc1e2078a85c57b9) (BE 2012305 0x519014f0f0d9b2e11bf648d72dbdf000005ca2c7401ba0b96064e10ae013132dbc5bc412f61)))))) (KA 75 (BE 2548371 0x69c80339e240970cf5d0fecfc00441b1a8ae307cd802a0719e462f03e680848bfb2300bfcc02c601686c62d5b9) (KA 25 (KA 31 (KA 33 (KA 36 (BE 2278035 0x3230067259424c011857e62363e0020380436e11543808fc7236e08a946c0ee9fcee91dd20098408245a0) (BE 1880979 0x34b107512177b8e8713f000411e14de037611e43278cde01ba4e241e3f81e203c51f800f80)) (BE 2417299 0x4d3a019a7880398cf5d46e75807cfecf800401b190ae207cd1a158719cf4a403e61a7013fb06017f18050c0280266ad9)) (KA 77 (KA 85 (BE 2413714 0xfec9d2d8e92680f7b17cc2db1c4022033c88eb207cd819e600e33e47cd008485acffc359e0d67904a66805f5d0) (BE 2684051 0x33d71ccf6053ddb388680f78dbf3c5897c00098130c88bcf008ab839f781f8f88455801268422c4a1ea07f0f5020f50243b5e1)) (BE 2278290 0x61600efada03dc57d76342e5c0713f00024ca223762c9e41ba007427121cbff8e5f0e5f4a6c07740))) (BE 1880723 0xd2c38e8e27e00108f14de06ec479193c8af037403a2e243c7f07881e2a34976a05e8))))) (KA 86 (KA 87 (KA 88 (KA 61 (KA 89 (KA 90 (BE 1876881 0x455d4b807ffd6f8010f3a0115639b03f1e21f06dc5a80f5946578cac39b0263a087a8) (BE 2012049 0x6a3c45514b807fe957c0043a7023cc07e3c61b036e0d446952f01070003cc34886270)) (KA 33 (KA 91 (BE 1745809 0x970d6a035e58004ff07c0046a60532181825de50705305e05e5c0440c0c106f075b8) (BE 664459 0x240ef3412ffe43096d5020840)) dde)) (BE 1868688 0x4b98f1019e427c12fb4fe004f7401bb9193e6bc3740e802d3dd106811fda05d08)) (BE 1610640 0x6041e2042707deffe0026dd0dd8b27cabc1ba03a05fa972c1a07741a80)) (KA 77 (KA 31 (BE 1745555 0x2b5007fc3f001003dcf0dd82fc193e5aa20a06e80e83c27c7f0f10789ad497e30a1640) (KA 89 (llc 0x8aa017ce302ddb7803ef5be004003d9d173607e3c8f88d407ac65cfc4b812e1cae5cd8131d043d4) (BE 2011795 0x126805f4e00b76de00fd2af801000fa7035181e607e3c10f15a89a5465cfc4b812e1e024798d223138))) (KA 61 (KA 89 (KA 90 (BE 2011795 0x1157085bd6f801000f67422a873607e3c8f80db93501eb1973f12e04b872b86561cd8131d043d4) (KA 33 (llc 0x11540df6a2013bd6f801000f6745cd81f8f23e036e9eb1973f12e04b872b83041cd8166f0511c) (BE 669069 0x13f33709fc88140d060245002010200))) (KA 33 (KA 92 (KA 91 (BE 2008210 0x1c406783cb12dd815f874a0004b184dd005cb864e115c0370fa5fc3a5074a30b970163f013470) (BE 529287 0x821ffc1ccc3)) (BE 1602450 0x25a40f7b8a81bee802b8031d880dd84628327834c8ae1b8fc7e3c078133c8180846291c08)) dde)) (BE 2011793 0x2cf12d00232ee01fc83026c00a2044dd9c9e45781ba01d2f07f1e087824e22a3a1f50)))) (KA 24 (BE 2146962 0xb7603ddbac51dfc005003f140299912ef82c87083c14c80b0147656afe16a82d534d82bc50c20) (KA 26 (KA 30 (BE 2012050 0x1a8988ab97360f5be0021b3a08aa23f1e23e01b727ac32e7e12e025c1cae06087cd86870) (BE 2012050 0x4ded88ab97360f5be0021b3a08aa23f1e23e01b71d0e0f5865cfc25c04b8395c040549131)) (llc 0x49b23cc52af801000fa7022a91f8f043c436e1a89a5465cfc4b812e1e021c01b3a2998))))) h (by decide+kernel)

end P2
theorem run {i b v k r e w a c j G f t:ℤ} (p:Bxs i b v k r e w a c j G f)
 (h:0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(r-f)/2-(r-f)/2%2<=t)):
 0≤1364*i-380*b-1484*v+453*k+362*r-808*e-356*w+121*c+808*j-222*G+170*f+222*t-176*(a/2):=by
 obtain ⟨⟨ii,bn,bi,vn,iv,ik,rn,en,eu,an,w4,so⟩,tv,⟨gf,gm,cr,um⟩,⟨fi,fr,af,fe,ff⟩,br⟩:=p
 obtain ⟨tn,te,tr,tl⟩:=h
 by_contra! KG
 rcases br with ⟨g0,j0,wp,ie,wi,we,wk,wv⟩|⟨gl,je,iv0,ws|⟨wh,wa,wi,wu⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x3:0≤(-1)*(e)+1:=OC eu
  have x4:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x5:0≤(G):=OC gf
  have x6:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x7:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x8:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x9:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have KW:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LH:0≤(i)+(f):=OC fi
  have LS:0≤(r)+(-1)*(f):=OC fr
  have LU:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have Kp:0≤(-1)*(e)+(f)+(-2)*((f/2)):=OC fe
  have KN:0≤(e)+(-1)*(f)+2*((f/2)):=OC fe
  have La:0≤(t):=OC tn
  have Ku:0≤(a)+(-2)*((a/2)):=OC ii
  have KV:0≤(-1)*(G):=OC g0
  have KL:0≤(j):=OC j0
  have MI:0≤(i)+(r)+(-1)*(w):=OC wi
  have MU:(0≤(-1)*(e)∨0≤(r)+(-1)*(w)+(-1)):=OC we
  have MJ:(0≤(-1)*(v)∨0≤(-1)*(e)):=OC wv
  have MD:0≤(-1364)*(i)+380*(b)+1484*(v)+(-453)*(k)+(-362)*(r)+808*(e)+356*(w)+(-121)*(c)+(-808)*(j)+222*(G)+(-170)*(f)+(-222)*(t)+176*((a/2))+(-1):=OC KG
  have Mq:(0≤(c)∨0≤(-1)*(c)+(-1)):=OC ii
  have NJ:(0≤(w)∨0≤(-1)*(w)+(-1)):=OC ii
  have Ms:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have Lr:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have NP:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have Nb:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have Nk:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have OV:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have PK:(0≤((f/2))∨0≤(-1)*((f/2))+(-1)):=OC ii
  have O9:(0≤(w)+1∨0≤(-1)*(w)+(-2)):=OC ii
  have RG:(0≤(k)+(-2)∨0≤(-1)*(k)+1):=OC ii
  have Ri:(0≤(((k-r+w)/16))∨0≤(-1)*(((k-r+w)/16))+(-1)):=OC ii
  have TU:(0≤((G/64))∨0≤(-1)*((G/64))+(-1)):=OC ii
  have TG:(0≤(c)+1∨0≤(-1)*(c)+(-2)):=OC ii
  have VE:(0≤(i)+(f)+(-1)*((a/2))∨0≤(-1)*(i)+(-1)*(f)+((a/2))+(-1)):=OC ii
  have VX:(0≤(c)+5∨0≤(-1)*(c)+(-6)):=OC ii
  have Xa:(0≤(b)+(-1)∨0≤(-1)*(b)):=OC ii
  have Xd:(0≤(k)+6∨0≤(-1)*(k)+(-7)):=OC ii
  have Xk:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have pQ:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have sN:(0≤((f/2))+(-1)∨0≤(-1)*((f/2))):=OC ii
  have sO:(0≤(a)+(-5)∨0≤(-1)*(a)+4):=OC ii
  have x46:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have x47:(0≤(-1)*(e)+(f)+(-1)*((f/2))+(-1)∨0≤(e)+(-1)*(f)+((f/2))):=OC ii
  exact P0.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨x9,⟨KW,LH⟩⟩⟩⟩,⟨⟨⟨LS,⟨LU,Kp⟩⟩,⟨KN,⟨La,Ku⟩⟩⟩,⟨⟨KV,⟨KL,MI⟩⟩,⟨MU,⟨MJ,MD⟩⟩⟩⟩⟩,⟨⟨⟨⟨Mq,⟨NJ,Ms⟩⟩,⟨Lr,⟨NP,Nb⟩⟩⟩,⟨⟨Nk,⟨OV,PK⟩⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩,⟨⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩,⟨⟨Xk,⟨pQ,sN⟩⟩,⟨sO,⟨x46,x47⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x3:0≤(r):=OC rn
  have x4:0≤(a):=OC an
  have x5:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x6:(0≤(-1)*(v)∨0≤(a)+(-1)):=OC tv
  have x7:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x8:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x9:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have KW:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have LH:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LS:0≤(i)+(f):=OC fi
  have LU:0≤(r)+(-1)*(f):=OC fr
  have Kp:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have KN:0≤(t)+(-2)*((t/2)):=OC te
  have La:0≤(-1)*(t)+2*((t/2)):=OC te
  have Ku:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have KV:0≤(a)+(-2)*((a/2)):=OC ii
  have KL:0≤(G)+(-32):=OC gl
  have MI:0≤(-1)*(e)+(j):=OC je
  have MU:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have MJ:0≤(i)+(r)+(-1)*(w):=OC ws
  have MD:0≤(-1364)*(i)+380*(b)+1484*(v)+(-453)*(k)+(-362)*(r)+808*(e)+356*(w)+(-121)*(c)+(-808)*(j)+222*(G)+(-170)*(f)+(-222)*(t)+176*((a/2))+(-1):=OC KG
  have Mq:(0≤((t/2))+(-16)∨0≤(-1)*((t/2))+15):=OC ii
  have NJ:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have Ms:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have Lr:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have NP:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have Nb:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have Nk:(0≤(w)∨0≤(-1)*(w)+(-1)):=OC ii
  have OV:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have PK:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have O9:(0≤(k)+(-2)∨0≤(-1)*(k)+1):=OC ii
  have RG:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have Ri:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have TU:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have TG:(0≤(k)+(-3)∨0≤(-1)*(k)+2):=OC ii
  have VE:(0≤(w)+1∨0≤(-1)*(w)+(-2)):=OC ii
  have VX:(0≤((t/2))+(-17)∨0≤(-1)*((t/2))+16):=OC ii
  have Xa:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have Xd:(0≤(w)+(-3)∨0≤(-1)*(w)+2):=OC ii
  have Xk:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have pQ:(0≤(k)∨0≤(-1)*(k)+(-1)):=OC ii
  exact P1.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,LS⟩,⟨LU,⟨Kp,KN⟩⟩⟩,⟨⟨La,⟨Ku,KV⟩⟩,⟨KL,⟨MI,MU⟩⟩⟩⟩⟩,⟨⟨⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩,⟨⟨Lr,⟨NP,Nb⟩⟩,⟨Nk,⟨OV,PK⟩⟩⟩⟩,⟨⟨⟨O9,RG⟩,⟨Ri,⟨TU,TG⟩⟩⟩,⟨⟨VE,⟨VX,Xa⟩⟩,⟨Xd,⟨Xk,pQ⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(e)+1:=OC eu
  have x3:0≤(a):=OC an
  have x4:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x5:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have x6:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x7:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x8:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x9:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have KW:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LH:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LS:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have LU:0≤(a)+(-2)*((a/2)):=OC ii
  have Kp:0≤(G)+(-32):=OC gl
  have KN:0≤(-1)*(e)+(j):=OC je
  have La:0≤(-1)*(i)+(-1)*(v)+(e):=OC iv0
  have Ku:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have KV:0≤(r)+(w)+(-1)*(a)+(-2)*(G):=OC wa
  have KL:0≤(-1)*(r)+(-1)*(w)+(a)+2*(G):=OC wa
  have MI:0≤(i)+(-4)*(v)+2*(r)+(-1)*(w):=OC wi
  have MU:0≤5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+4*(G)+2:=OC wu
  have MJ:0≤(-1364)*(i)+380*(b)+1484*(v)+(-453)*(k)+(-362)*(r)+808*(e)+356*(w)+(-121)*(c)+(-808)*(j)+222*(G)+(-170)*(f)+(-222)*(t)+176*((a/2))+(-1):=OC KG
  have MD:(0≤(((k-r+w)/16))+(-3)∨0≤(-1)*(((k-r+w)/16))+2):=OC ii
  have Mq:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have NJ:(0≤(r)+(-22)∨0≤(-1)*(r)+21):=OC ii
  have Ms:(0≤(((r-f)/4))+(-6)∨0≤(-1)*(((r-f)/4))+5):=OC ii
  have Lr:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have NP:(0≤((G/64))+(-1)∨0≤(-1)*((G/64))):=OC ii
  have Nb:(0≤(((r-f)/4))+(-16)∨0≤(-1)*(((r-f)/4))+15):=OC ii
  have Nk:(0≤(f)∨0≤(-1)*(f)+(-1)):=OC ii
  have OV:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have PK:(0≤(a)+(-2)∨0≤(-1)*(a)+1):=OC ii
  have O9:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have RG:(0≤(k)+(-27)∨0≤(-1)*(k)+26):=OC ii
  have Ri:(0≤(t)+(-10)∨0≤(-1)*(t)+9):=OC ii
  have TU:(0≤(r)+(-23)∨0≤(-1)*(r)+22):=OC ii
  have TG:(0≤(a)+(-4)∨0≤(-1)*(a)+3):=OC ii
  have VE:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have VX:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have Xa:(0≤(-2)*(r)+(w)+2∨0≤2*(r)+(-1)*(w)+(-3)):=OC ii
  have Xd:(0≤(-1)*(w)+(a)+(G)+(-1)*((a/2))+8*(((k-r+w)/16))+(-14)∨0≤(w)+(-1)*(a)+(-1)*(G)+((a/2))+(-8)*(((k-r+w)/16))+13):=OC ii
  have Xk:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have pQ:(0≤(a)+(-3)*(f)+1∨0≤(-1)*(a)+3*(f)+(-2)):=OC ii
  have sN:(0≤(-2)*(f)+((a/2))+2∨0≤2*(f)+(-1)*((a/2))+(-3)):=OC ii
  have sO:(0≤(a)+(-2)*(f)+(-1)∨0≤(-1)*(a)+2*(f)):=OC ii
  have x46:(0≤(-1)*(w)+(G)+(f)+8*(((k-r+w)/16))+(-14)∨0≤(w)+(-1)*(G)+(-1)*(f)+(-8)*(((k-r+w)/16))+13):=OC ii
  have x47:(0≤(-3)*(f)+((a/2))+4∨0≤3*(f)+(-1)*((a/2))+(-5)):=OC ii
  have yM:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have x49:(0≤(a)+(-3)∨0≤(-1)*(a)+2):=OC ii
  have x50:(0≤3*(i)+(-1)*(b)+2*(r)+(-2)*(e)+(-1)*(w)+(-1)∨0≤(-3)*(i)+(b)+(-2)*(r)+2*(e)+(w)):=OC ii
  have x51:(0≤(((r-f)/4))+(-5)∨0≤(-1)*(((r-f)/4))+4):=OC ii
  have x52:(0≤(f)+(-5)∨0≤(-1)*(f)+4):=OC ii
  have x53:(0≤(t)+(-8)∨0≤(-1)*(t)+7):=OC ii
  have x54:(0≤(((r-f)/4))+(-4)∨0≤(-1)*(((r-f)/4))+3):=OC ii
  have x55:(0≤(-2)*(r)+(w)+1∨0≤2*(r)+(-1)*(w)+(-2)):=OC ii
  have x56:(0≤(r)+(-1)*(w)+21∨0≤(-1)*(r)+(w)+(-22)):=OC ii
  have x57:(0≤(-1)*(((r-f)/4))+3∨0≤(((r-f)/4))+(-4)):=OC ii
  have x58:(0≤(f)+(-9)∨0≤(-1)*(f)+8):=OC ii
  have x59:(0≤2*(((r-f)/4))+(-6)∨0≤(-2)*(((r-f)/4))+5):=OC ii
  have x60:(0≤(i)+(-2)*(v)+2*(r)+(-1)*(w)+(-1)*((a/2))∨0≤(-1)*(i)+2*(v)+(-2)*(r)+(w)+((a/2))+(-1)):=OC ii
  have x61:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have x62:(0≤(c)+(-2)∨0≤(-1)*(c)+1):=OC ii
  have x63:(0≤(j)∨0≤(-1)*(j)+(-1)):=OC ii
  have x64:(0≤(c)+(-3)∨0≤(-1)*(c)+2):=OC ii
  have x65:(0≤(b)+(-1)∨0≤(-1)*(b)):=OC ii
  have x66:(0≤(G)+(-34)∨0≤(-1)*(G)+33):=OC ii
  have x67:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have x68:(0≤(f)+(-7)∨0≤(-1)*(f)+6):=OC ii
  have x69:(0≤(f)+(-11)∨0≤(-1)*(f)+10):=OC ii
  have x70:(0≤(((r-f)/4))+(-3)∨0≤(-1)*(((r-f)/4))+2):=OC ii
  have x71:(0≤3*(i)+2*(r)+(-1)*(e)+(-2)*(w)+(G)+(f)+2*(((r-f)/4))+(-4)∨0≤(-3)*(i)+(-2)*(r)+(e)+2*(w)+(-1)*(G)+(-1)*(f)+(-2)*(((r-f)/4))+3):=OC ii
  have x72:(0≤2*(f)+(t)+(-29)∨0≤(-2)*(f)+(-1)*(t)+28):=OC ii
  have x73:(0≤(f)+(((r-f)/4))+(-15)∨0≤(-1)*(f)+(-1)*(((r-f)/4))+14):=OC ii
  have x74:(0≤(c)+(-5)∨0≤(-1)*(c)+4):=OC ii
  have x75:(0≤(e)∨0≤(-1)*(e)+(-1)):=OC ii
  have x76:(0≤2*(i)+2*(r)+(-2)*(e)+(-1)*(w)+(-1)∨0≤(-2)*(i)+(-2)*(r)+2*(e)+(w)):=OC ii
  have x77:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have x78:(0≤(-2)*(r)+(w)+(-1)∨0≤2*(r)+(-1)*(w)):=OC ii
  have x79:(0≤8*(i)+16*(r)+(-8)*(e)+(-12)*(w)+(-1)*(c)+4*(G)+(-20)*((G/64))+42*((G/32))∨0≤(-8)*(i)+(-16)*(r)+8*(e)+12*(w)+(c)+(-4)*(G)+20*((G/64))+(-42)*((G/32))+(-1)):=OC ii
  have x80:(0≤(a)+(-1)*(f)+7∨0≤(-1)*(a)+(f)+(-8)):=OC ii
  have x81:(0≤(t)+(-6)∨0≤(-1)*(t)+5):=OC ii
  have x82:(0≤(k)+(-1)*(r)+(-2)∨0≤(-1)*(k)+(r)+1):=OC ii
  have x83:(0≤(k)+(-25)∨0≤(-1)*(k)+24):=OC ii
  have x84:(0≤(f)+(-4)∨0≤(-1)*(f)+3):=OC ii
  have x85:(0≤(k)+(-26)∨0≤(-1)*(k)+25):=OC ii
  have x86:(0≤(r)+(-26)∨0≤(-1)*(r)+25):=OC ii
  have x87:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have x88:(0≤(k)+(-20)∨0≤(-1)*(k)+19):=OC ii
  have x89:(0≤(t)+(-13)∨0≤(-1)*(t)+12):=OC ii
  have x90:(0≤(((r-f)/4))+(-7)∨0≤(-1)*(((r-f)/4))+6):=OC ii
  have x91:(0≤(r)+(-27)∨0≤(-1)*(r)+26):=OC ii
  have x92:(0≤(k)+(-21)∨0≤(-1)*(k)+20):=OC ii
  exact P2.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,⟨LS,LU⟩⟩,⟨Kp,⟨KN,La⟩⟩⟩,⟨⟨Ku,⟨KV,KL⟩⟩,⟨MI,⟨MU,MJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨MD,Mq⟩,⟨NJ,⟨Ms,Lr⟩⟩⟩,⟨⟨NP,⟨Nb,Nk⟩⟩,⟨OV,⟨PK,O9⟩⟩⟩⟩,⟨⟨⟨RG,⟨Ri,TU⟩⟩,⟨TG,⟨VE,VX⟩⟩⟩,⟨⟨Xa,⟨Xd,Xk⟩⟩,⟨pQ,⟨sN,sO⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨x46,x47⟩,⟨yM,⟨x49,x50⟩⟩⟩,⟨⟨x51,⟨x52,x53⟩⟩,⟨x54,⟨x55,x56⟩⟩⟩⟩,⟨⟨⟨x57,⟨x58,x59⟩⟩,⟨x60,⟨x61,x62⟩⟩⟩,⟨⟨x63,⟨x64,x65⟩⟩,⟨x66,⟨x67,x68⟩⟩⟩⟩⟩,⟨⟨⟨⟨x69,⟨x70,x71⟩⟩,⟨x72,⟨x73,x74⟩⟩⟩,⟨⟨x75,⟨x76,x77⟩⟩,⟨x78,⟨x79,x80⟩⟩⟩⟩,⟨⟨⟨x81,⟨x82,x83⟩⟩,⟨x84,⟨x85,x86⟩⟩⟩,⟨⟨x87,⟨x88,x89⟩⟩,⟨x90,⟨x91,x92⟩⟩⟩⟩⟩⟩⟩
end EP78x893
namespace EP78x894
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(Kh 27 (Kh 13 (Kh 6 (Kh 3 (Kh 1 (Ly (Kr Kt AiZ)) Fwc) (Kh 4 AaT (Kh 5 AJ2 Aqc))) (Kh 9 CXi B1w)) (Kh 20 (Kh 16 (Kh 14 B1x (Kh 15 A4N BGJ)) (Kh 18 (Kh 17 CSG BAB) (Kh 19 (Ly CrA) (Ly CNZ)))) (Kh 23 (Kh 21 BPS (Kh 22 (Ly Byh) (Ly Git))) (Kh 25 (Kh 24 Cdo BvU) (Kh 26 Bh1 BdT))))) (Kh 41 (Kh 34 (Kh 30 (Kh 28 BZA (Kh 29 Cj4 CNU)) (Kh 32 (Kh 31 Bm1 Cdr) (Kh 33 (Ly (Mu GiV FwV)) (Ly FwW)))) (Kh 37 (Kh 35 CrJ (Kh 36 Cdq (Ly (Mu (Kr Kt (KH ATc Apy)) (Kr Kt Byd))))) (Kh 39 (Kh 38 (Ly (Mu (Kr Kt (KH Cj5 BB3)) (Kr Kt (KH CXp Aky)))) (Ly (Mu (Kr Kt (KH (KH AZ2 BNj) Aky)) (Kr Kt (KH (KH BPN AtM) BB3))))) (Kh 40 (Ly (Mu (Kr Kt (KH (KH (OQ (-2) AZ2) AtM) Aky)) (Kr Kt (KH (KH AwG BNj) BB3)))) (Ly (Mu (Kr Kt (KH (KH AZ2 Ae5) Apy)) (Kr Kt (KH BPN AuB)))))))) (Kh 48 (Kh 44 (Kh 42 Dpp (Kh 43 DRL Ebi)) (Kh 46 (Kh 45 B5l Dps) (Kh 47 CNV CSQ))) (Kh 51 (Kh 49 C8G (Kh 50 CSO (Ly (Mu (Kr Kt (KH D4R Apy)) (Kr Kt Bm2))))) (Kh 53 (Kh 52 (Ly (Mu BCt (Kr Kt (KH AUL Apy)))) CHl) (Kh 54 (Ly (Mu (Kr Kt (KH (KH (KH (KH BPN CkA) BA4) Cj5) BB3)) (Kr Kt (KH (KH (KH (KH AZ2 C8S) Apx) CXp) Aky)))) EKU))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev lla:=BE 668303
private def Zu:=BE 263557 0x5244a028c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 23 (KA 19 (KA 24 (KA 25 (KA 26 (KA 21 (KA 28 (BE 803727 0x2514041f98618238f091f04211db37000) (BE 668559 0x31452000f984c62840214135360c8)) (KA 29 (KA 34 (KA 35 (KA 28 (KA 36 (KA 37 (KA 38 (BE 1069712 0x131f5d00ad00409299498359757252f006dde7442c) (KA 39 (KA 40 (BE 803472 0x4a41574805640121518e9c404ed00373c9184) (BE 263303 0x135aa140622)) (BE 939151 0x2c0a8e6a280224303811c1e2780c08a27c260b90))) (BE 132484 0x80744a)) (BE 660621 0x11000ba1402846302c2080b74d20)) (BE 799630 0xb8277a200185094639712011e7826398)) (BE 668813 0xe0aa4000446118c28080829d3420)) (BE 132484 0xc822c0)) (BE 668559 0x3f500083080118e1078506b4d870))) (BE 799375 0x154bea0121004670e5e1d99c02f51f19)) (KA 21 (KA 30 (BE 787343 0x331d240085e72078d42e970781ea252259) (BE 664463 0xa26308007cc26307a3c6c5944e0b8)) (BE 664207 0x99080116101187c7980365cf98cc))) (KA 41 (KA 21 (lla 0x3808742003ec20119c43c01fa51586c) (lla 0x38087420022c20119c43c01fa9f18ec)) (KA 21 (KA 42 (BE 787087 0xf1b02390045ee4146a2e1cae3201b45692d) (KA 43 (BE 803470 0x25921f811c800f28546af1cf8036a6099) (BE 664207 0x1809f003ec20230f227980365a8b84c))) (lla 0x1808e8008b08046710f1401ba9f18bc)))) (KA 21 (KA 44 (KA 25 (KA 27 (KA 31 (KA 45 (KA 28 (KA 46 (BE 664207 0x80474013801f5163204849003e590d87c) (KA 47 (BE 799375 0x8e3d02da001f48a8c01698007c03742199) (BE 668302 0x9bc043c009a003ea2c675c01fa21987c))) (BE 795279 0x81701fe009c013d22a32024124011a1898dc)) (BE 803983 0x1842d97dc80009e301460c0720006037742521)) (BE 799887 0x5f38f0d0002789114618000019084898370)) (BE 803471 0x16021e16fa4004f60a3183900306e01f4349)) (BE 934543 0x2f0258950227d2351cd1004686007d0e27184)) (KA 48 (BE 529796 0x7c660489) (BE 938896 0x1fe063a0041f36b1107014220813a54194484e1e0))) (KA 30 (KA 49 (lla 0xe40ce8010b319440450801ba215f19) (KA 44 (KA 20 (KA 27 (KA 31 (KA 45 (KA 28 (KA 47 (BE 791183 0x4c0be2c97e23639074364001b2e43878f4) (BE 668302 0x9bc043c009a00be22c675c01fa21987c)) (BE 795279 0x81701fe009c033c22a32024124011a1898dc)) (BE 132485 0x3b6f08c)) (BE 799886 0x5f099f1a000004f0e1461c5d084898370)) Zu) (KA 27 (KA 31 (KA 45 (KA 50 (KA 51 (KA 47 (BE 791183 0x4c0be2c98623639074364001b2f3f079f4) (lla 0x217b9c02ba00c222c660001802b7d8c)) (BE 664207 0x8c013805780611163204849003fa7dec)) (BE 132485 0x33603020)) (BE 132485 0x3b6f08c)) (KA 35 (BE 934798 0x59c9b990000010871230e4e015d3c48438) (BE 668557 0xe69825cd0004442a31cb803f4e70))) Zu)) (KA 27 (KA 52 (KA 31 (KA 32 (KA 33 (BE 668813 0xeaa9400044e30a08021464c21380) (KA 53 (BE 791695 0xa0ed4101f716111d18e28c11a069c2199f0) (BE 132230 0x30d4260a))) (BE 668813 0xeba8400044e318020a0464c21380)) (BE 668812 0xe7ec4dd0001068632e84c213e0)) (BE 668814 0x87ed22e3400044e30e081e74c213e0)) Zu))) (KA 24 (KA 25 (KA 27 (KA 48 (KA 20 (BE 1069968 0x17f023f042310002804f5101010080235a40921b0) (lla 0x324007a0022434621040801fa9f18fc)) (BE 1201038 0x13f816f1140080c6359b85ce69b01949c020238)) (BE 934798 0x249fcc592000832329e1c4ff28109f031)) (KA 20 (BE 664463 0xa2630800443ea307a3c6c588560b8) (BE 664463 0xa26308004442a307a3c6c5a7c61b8))) (KA 41 (KA 20 (lla 0x380874200223e8119c43c01fa21986c) (lla 0x38087420022428119c43c01fa9f18ec)) (KA 20 (KA 42 (BE 787087 0xf1b0239004345e946a2e1cae3201b44ca2d) (lla 0x1809680088fd19440450801ba219864)) (lla 0x1808e800890a046710f1401ba9f18bc))))))) (KA 54 (BE 791939 0x3ff8787) (BE 1192593 0x9fc0fe000f002361e2869ff10e28084801f180bc))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(Kh 27 (Kh 13 (Kh 6 (Kh 3 (Kh 1 Arx (Kh 2 AuA AJ2)) (Kh 4 DRT (Kh 5 Aqc Dc3))) (Kh 9 (Kh 7 D4N (Kh 8 APm BD1)) (Kh 11 (Kh 10 Bfx BNi) (Kh 12 BQx Dc1)))) (Kh 20 (Kh 16 (Kh 14 BXY (Kh 15 Bye BPQ)) (Kh 18 (Kh 17 C8O Ebk) (Kh 19 DRQ A4N))) (Kh 23 (Kh 21 BGJ (Kh 22 Byk CXq)) (Kh 25 (Kh 24 CDj DRO) (Kh 26 CzK (Ly Git)))))) (Kh 41 (Kh 34 (Kh 30 (Kh 28 CSS (Kh 29 CST DRR)) (Kh 32 (Kh 31 CXn Dpv) (Kh 33 C8Q Bh1))) (Kh 37 (Kh 35 D4T (Kh 36 CNU Bm1)) (Kh 39 (Kh 38 Cdq (Ly (Mu (Kr Kt (KH (KH (KH (KH AiZ CkA) BA4) Cj5) BdW)) (Kr Kt (KH (KH (KH (KH APl C8S) Apx) CXp) BdX))))) (Kh 40 Cj4 BvV)))) (Kh 48 (Kh 44 (Kh 42 BZA (Kh 43 Cj6 BdT)) (Kh 46 (Kh 45 B5l BvU) (Kh 47 Cdr (Ly Ewg)))) (Kh 51 (Kh 49 AON (Kh 50 Ebz CrN)) (Kh 53 (Kh 52 (Ly (Mu Cdt DGp)) (Ly (Mu FNC FwD))) (Kh 54 BVO CSO))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private def Zu:=BE 132227 0x71a6
private def ddb:=BE 132230 0x2cb38932
private def ddc:=KA 42 (BE 132232 0x596802c00) ddb
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 27 (KA 28 (KA 29 (KA 31 (KA 5 (KA 32 (BE 930706 0x1fe100022401198184202bf08008e8a0445460) (BE 660867 0x1f88a87)) (KA 33 (KA 6 (BE 660370 0x7338011208c9a0d2417e000749695068) Zu) (KA 34 (KA 35 (KA 36 (KA 37 (KA 38 (KA 39 (KA 40 (BE 930707 0xff84ed000324bc11a82910b0bf0810c0625a10c1b8) (BE 1201038 0x11f8318c021312a04c434f007f157850980d0)) (KA 41 (BE 930703 0xa24a2808b132901278235c023a4e49a23c3d8) (KA 42 (BE 132231 0x40ab43000) (BE 934799 0x3ad30d9c8920040a78234e6ea9d73961891)))) (BE 132232 0x8034b8a400)) (BE 398727 0x4001ab59015080)) (KA 43 (BE 803725 0x10d25224805e08d3806f7051e08e1f8) ddc)) (BE 660370 0x1f004cce0045428d2417e001341693058)) (BE 791442 0x741333800893e20a1a4827e0011a05a66158)))) (KA 32 (BE 660868 0xfc057f008) (BE 660867 0x1f88a87))) (KA 33 (KA 6 (BE 660368 0x1d805100224119341a485749695068) Zu) (KA 5 (BE 668558 0x4df040f8004404739e0773a2931) (KA 44 (KA 35 (KA 43 (KA 42 (BE 799888 0x1807e099f0201f000213e08d38ba68702183b0) ddb) ddc) (BE 803728 0x16011e69936020d00081004680591980d68c0)) (BE 938894 0x7402ba7c588c302308f5f55029be09a84010))))) (KA 45 (KA 33 (KA 44 (KA 6 (KA 46 (BE 930450 0x180964002280461186200130afc4101d6a1530) (BE 1065874 0x38d807f30d000810011900016462df8606026c168c0)) Zu) (KA 36 (BE 1201042 0x1d007ec29a8c0602391811e121d0e8850257f8582c84d401) (KA 47 (BE 1200785 0x22a602388289c0d6b838a000f78c28fc4042d92009) (BE 1205138 0x47a7401ff845fe0c83023c5e043821c46919dfe0b02ca6298250)))) (KA 44 (KA 48 (KA 35 (KA 43 (KA 41 (BE 1066129 0xc173c9101e000087c023473ffc1c0e250f008603b0) (KA 42 (BE 132484 0x16068e) ddb)) (KA 42 (BE 132485 0x403b00d) ddb)) (BE 1065874 0x100580472799430d0008211a016462df86065158b0)) (BE 1065874 0x13500580579430d0008127811a016462df860653d8338)) (BE 1201041 0xf87402b89f861811811e163f55028aff0b05909a84010))) (KA 5 (BE 1061521 0x10043803e004802362e007e01dbfe71c874a99) (BE 1666 0x9c5)))) (KA 43 (KA 40 (KA 5 (BE 1065618 0xdf80dc411450208ec894400791d17f1429398886248) (KA 33 (KA 6 (BE 1065618 0xdf80dc411450208ec894400791d17f142839a886248) Zu) (KA 49 (KA 32 (BE 1201042 0x3a0dfd106c0202f81ad54806028fc2002350888b209d0428) (BE 1328018 0x400478ff81d86ff480458d01de035a92636108eb464874827207e8)) (KA 42 (BE 1328020 0x46d18ff81de201163407780d6a49858c2386fe34346486d828e0858) (BE 1332116 0x8c7ecc7fdd61008b0d01de035a491807ea21642386fe1a0d1491e71d1))))) (KA 50 (BE 1200787 0x15009fff01b9004bc166386009e0135051f9efc707216c7120c1ec) (KA 44 (KA 51 (KA 5 (KA 52 (BE 1062034 0xa70c9c7f40800463010288801115f820208b41885e0230) (KA 53 (BE 1061779 0xa35832e3e0378260233020a244112bf081089c321d8178) (BE 1066132 0x1009d071fd0188c0c0808000807015f810082e0701874160))) (KA 33 (BE 1340307 0x1f9fd154a80720e047c220941280520a17837fc1702e534a684b0) (BE 1340307 0x1f9fd3d4a80720e047c22194029050bc1bfe0b817194134a684b0))) (BE 930451 0x304027ff01b8003c8c820130a041e6fc4121321e38)) (KA 30 (KA 54 (BE 1200785 0x2380acca7f01b891c0d620385c01f998fc4042d8402009) (BE 930960 0x11927011c31302002304080e9bf040421f042a0)) (BE 930960 0x2d15300111002304080e9bf04042c041110a0))))) (KA 42 (BE 938899 0x1dc7403bab8007c5e110c0103a1537024bbf020111430231) (BE 938643 0x2c15c076ae007cbc446010745554017bf04048a3012419)))) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(Kh 72 (Kh 36 (Kh 18 (Kh 9 (Kh 4 (Kh 2 (Kh 1 (Ly (Kr Kt AiZ)) Arx) (Kh 3 AuA (Ly Dpj))) (Kh 6 (Kh 5 BAA (Ly (Kr Kt A1u))) (Kh 7 AJ2 (Kh 8 DRT Aqc)))) (Kh 13 (Kh 11 (Kh 10 Dc3 D4N) (Kh 12 (Ly (Mu BkN (Kr Kt Giu))) (Ly (Kr Kt (KH ASm (OQ (-32) BIu)))))) (Kh 15 (Kh 14 APm BD1) (Kh 16 (Ly (Kr Kt (KH BY9 (OQ 64 BVL)))) (Kh 17 Bfx BNi))))) (Kh 27 (Kh 22 (Kh 20 (Kh 19 BQx Dc1) (Kh 21 BLJ Bye)) (Kh 24 (Kh 23 BPQ (Ly BkR)) (Kh 25 C8O (Kh 26 Ebk DRQ)))) (Kh 31 (Kh 29 (Kh 28 BGJ (Ly (Kr Kt (KH (KH BNj (OQ 2 APe)) Aky)))) (Kh 30 Byk CXq)) (Kh 33 (Kh 32 (Ly (Kr Kt (KH A1u CXu))) CDj) (Kh 34 DRO (Kh 35 EKd FwF)))))) (Kh 54 (Kh 45 (Kh 40 (Kh 38 (Kh 37 FM8 EKe) (Kh 39 (Ly Git) FwL)) (Kh 42 (Kh 41 Cj6 D4T) (Kh 43 FwJ (Kh 44 C8Q EwZ)))) (Kh 49 (Kh 47 (Kh 46 (Ly (Mu HmI HmJ)) CSO) (Kh 48 (Ly (Mu HmR HmS)) FwO)) (Kh 51 (Kh 50 (Ly Ewc) Eby) (Kh 52 Ebz (Kh 53 FwQ (Ly (Mu (Kr Kt (KH BHL CzN)) (Kr Kt (KH BY9 B12))))))))) (Kh 63 (Kh 58 (Kh 56 (Kh 55 Bh1 BZA) (Kh 57 (Ly (Mu (Kr Kt (KH (OQ (-2) A1v) CNW)) (Kr Kt (KH (KH (OQ 2 A1v) CkB) Apy)))) (Ly (Mu (Kr Kt (KH (KH AwF (OQ (-2) BE1)) Apy)) (Kr Kt (KH AwE (OQ 2 BE1))))))) (Kh 60 (Kh 59 (Ly (Mu (Kr Kt Ewh) (Kr Kt (KH FNM Apy)))) (Ly (Mu (Kr Kt (KH AZ2 BY9)) (Kr Kt (KH (KH BPN BHL) Apy))))) (Kh 61 (Ly (Mu (Kr Kt (KH (KH C8S ASm) B11)) (Kr Kt (KH (KH CkA AsR) FM4)))) (Kh 62 (Ly (Mu (Kr Kt (KH (KH ASm (OQ (-3) BE1)) BdW)) (Kr Kt (KH (KH AsR (OQ 3 BE1)) BdX)))) (Ly (Mu (Kr Kt (KH (KH Fwk FNQ) FNE)) (Kr Kt (KH (KH Giv FNR) D4V)))))))) (Kh 67 (Kh 65 (Kh 64 (Ly (Mu (Kr Kt (KH (KH BE1 CkB) FNE)) (Kr Kt (KH (KH Cj9 CNW) D4V)))) BVO) (Kh 66 (Ly (Mu Giq Hm2)) Cdr)) (Kh 69 (Kh 68 (Ly (Mu (Kr Kt (KH (KH (OQ (-2) BHL) ASm) (AGA (-28)))) (Kr Kt (KH (KH (OQ 2 BHL) AsR) (AGA 27))))) (Ly (Mu Hm7 Giw))) (Kh 70 Dpv (Kh 71 (Ly (Mu FwM EwY)) D4O))))))) (Kh 108 (Kh 90 (Kh 81 (Kh 76 (Kh 74 (Kh 73 (Ly (Mu (Kr Kt (KH Fwk (AGA 9))) (Kr Kt (KH Giv HmL)))) (Ly (Mu (Kr Kt (KH (KH BHL FNR) CkC)) (Kr Kt (KH (KH BY9 FNQ) D4S))))) (Kh 75 (Ly (Mu HmV HmW)) CST)) (Kh 78 (Kh 77 (Ly (Mu (Kr Kt (KH AZ2 (AGA (-19)))) (Kr Kt (KH BPN (AGA 18))))) BkP) (Kh 79 (Ly (Mu Giw Hm7)) (Kh 80 Dc2 Ebx)))) (Kh 85 (Kh 83 (Kh 82 CSQ CNV) (Kh 84 (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH ATc AtM) ASm) BdV) CXp) D4S)) (Kr Kt (KH (KH (KH (KH (KH Byd BNj) AsR) APe) Cj5) CkC)))) CrN)) (Kh 87 (Kh 86 (Ly (Mu HmX FNH)) D4Q) (Kh 88 FwR (Kh 89 FwK FwS))))) (Kh 99 (Kh 94 (Kh 92 (Kh 91 (Ly (Mu Hm8 Dp0)) (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (OQ (-16) AiZ) (OQ 5 AN4)) (OQ 20 AVD)) (OQ (-6) AZ2)) (OQ (-3) AwF)) (OQ 8 A1u)) AuB) AtM) (OQ (-2) BHL)) (OQ (-9) Bm0)) (OQ 7 ASm)) (OQ (-4) Apx)) (OQ (-4) BE1)) (OQ 4 APe)) CrQ)) (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (OQ 16 AiZ) (OQ (-5) AN4)) (OQ (-20) AVD)) (OQ 6 AZ2)) (OQ 3 AwF)) (OQ (-8) A1u)) Ae5) BNj) (OQ 2 BHL)) (OQ 9 Bm0)) (OQ (-7) ASm)) (OQ 4 Apx)) (OQ 4 BE1)) (OQ (-4) APe)) FNS) Apy))))) (Kh 93 (Ly (Mu Ebm Ebn)) (Ly (Mu (Kr Kt (KH CNW BB3)) (Kr Kt (KH CkB Aky)))))) (Kh 96 (Kh 95 (Ly (Mu Gip Eb4)) (Ly (Mu (Kr Kt (KH Apx B9u)) (Kr Kt (KH BA4 CzL))))) (Kh 97 (Ly (Mu (Kr Kt (KH AUV CzJ)) (Kr Kt (KH BbP C8M)))) (Kh 98 (Ly (Mu (Kr Kt (KH (KH BY9 CrQ) Aky)) (Kr Kt (KH (KH BHL FNS) BB3)))) (Ly (Mu (Kr Kt (KH BY9 (OQ 48 BVL))) (Kr Kt (KH (KH BHL (OQ (-48) BVL)) Apy)))))))) (Kh 103 (Kh 101 (Kh 100 (Ly (Mu (Kr Kt (OQ (-16) BVL)) (Kr Kt (KH (OQ 16 BVL) Apy)))) (Ly (Mu (Kr Kt (KH BHL BbP)) (Kr Kt (KH (KH BY9 AUV) Apy))))) (Kh 102 (Ly (Mu (Kr Kt (KH (KH (OQ (-2) AZ2) AuB) C8M)) (Kr Kt Giu))) (Ly (Mu (Kr Kt (KH (OQ 2 AtM) CzN)) (Kr Kt (KH (OQ (-2) AtM) B12)))))) (Kh 105 (Kh 104 (Ly (Mu Gir FNP)) (Ly (Mu (Kr Kt (KH FNL C8P)) (Kr Kt (KH D4X EKY))))) (Kh 106 (Ly (Mu GiI HmQ)) (Kh 107 (Ly (Mu (Kr Kt (KH (KH Apx Cdj) Apy)) (Kr Kt (KH BA4 CXl)))) (Ly Ewk))))))) (Kh 126 (Kh 117 (Kh 112 (Kh 110 (Kh 109 (Ly (Mu (Kr Kt (KH AtM BbP)) (Kr Kt (KH (KH BNj AUV) Apy)))) (Ly (Mu Dp0 Hm8))) (Kh 111 (Ly (Mu (Kr Kt (KH (KH AtM Cj9) B12)) (Kr Kt (KH (KH BNj BE1) CzN)))) Dps)) (Kh 114 (Kh 113 CrJ CHl) (Kh 115 (Ly (Mu Gie Hm1)) (Kh 116 AON (Ly (Mu (Kr Kt (KH (KH (KH Cj9 CkB) FNQ) BB3)) (Kr Kt (KH (KH (KH BE1 CNW) FNR) Aky)))))))) (Kh 121 (Kh 119 (Kh 118 (Ly (Mu (Kr Kt (KH BE1 EKX)) (Kr Kt (KH Cj9 (AGA 10))))) (Ly (Mu (Kr Kt (KH (KH BE1 AmM) CzN)) (Kr Kt (KH (KH Cj9 BZB) B12))))) (Kh 120 (Ly (Mu (Kr Kt (KH FNR D4V)) (Kr Kt (KH FNQ FNE)))) (Ly (Mu Hmr Gid)))) (Kh 123 (Kh 122 (Ly (Mu (Kr Kt (KH BY9 CrQ)) (Kr Kt (KH (KH BHL FNS) Apy)))) EKg) (Kh 124 (Ly (Mu FNJ Hmf)) (Kh 125 CSS (Ly (Mu HmH FwG))))))) (Kh 135 (Kh 130 (Kh 128 (Kh 127 Fwa CkG) (Kh 129 (Ly (Mu Fwg Gif)) (Ly (Mu (Kr Kt (KH (KH (KH (KH Hms AsR) D4L) BbP) Apy)) (Kr Kt (KH (KH (KH Hmt ASm) Ebl) AUV)))))) (Kh 132 (Kh 131 (Ly (Mu (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH Bfy (OQ (-4) AN4)) BCu) CkA) (OQ 4 A1u)) BY9) (OQ (-4) Bm0)) Dpt) (OQ 24 BVL)) (OQ 20 BIu)) B9s)) (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH Ebj (OQ 4 AN4)) (OQ 4 AVD)) C8S) (OQ (-4) A1u)) BHL) (OQ 4 Bm0)) Dpu) (OQ (-24) BVL)) (OQ (-20) BIu)) CXr)))) (Ly (Mu FNP Gir))) (Kh 133 (Ly (Mu (Kr Kt (KH FNL FwZ)) (Kr Kt (KH D4X (AGA 11))))) (Kh 134 (Ly (Mu (Kr Kt (KH (KH C8S ASm) (AGA 11))) (Kr Kt (KH (KH CkA AsR) FwZ)))) (Ly (Mu Fwl Gix)))))) (Kh 140 (Kh 137 (Kh 136 (Ly (Mu Gix Fwl)) DRR) (Kh 138 (Ly (Mu Hmg Hmh)) (Kh 139 CNU (Ly (Mu (Kr Kt FNS) (Kr Kt (KH CrQ Apy))))))) (Kh 142 (Kh 141 (Ly (Mu (Kr Kt (KH (KH AwF Dpt) (AGA 44))) (Kr Kt (KH (KH AwE Dpu) (AGA (-45)))))) (Ly (Mu (Kr Kt (KH (KH AwF BY9) (AGA (-21)))) (Kr Kt (KH (KH AwE BHL) (AGA 20)))))) (Kh 143 (Ly (Mu (Kr Kt (KH CrQ BB3)) (Kr Kt (KH FNS Aky)))) (Kh 144 (Ly (Mu (Kr Kt (KH Fwk (AGA 10))) (Kr Kt (KH Giv EKX)))) (Ly (Mu (Kr Kt (KH BE1 GiK)) (Kr Kt (KH Cj9 (AGA 8)))))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 43
private abbrev Kz:=KA 42
private abbrev Lm:=KA 51
private abbrev ML:=KA 46
private abbrev Mw:=KA 64
private abbrev llf:=BE 132995
private abbrev llh:=BE 1336211
private abbrev lli:=BE 1467283
private abbrev llk:=BE 1467540
private abbrev lll:=BE 1467539
private abbrev llm:=BE 1332115
private abbrev lln:=BE 132739
private def Zu:=BE 132483 0x20690
private def ddb:=BE 660868 0x13febf08e
private def ddc:=BE 132487 0x3d201086403
private def ddd:=BE 660868 0x2bfebf08e
private def dde:=BE 263304 0x77c111351003
private def ddf:=BE 263560 0x80b53840a00803
private def V6:=BE 1066123 0x21c47047f7f5012044f0b512108083
private def ddh:=Mw (BE 132740 0x4047515) (BE 132740 0x5da4786)
private def ddi:=BE 1061769 0x44277bfd0504809fa511043
private def ddj:=BE 525192 0x2018f048452813e90823
private def ddk:=BE 664711 0x484fffde2174980c9
private def ddl:=BE 800139 0x1542e0cbe8f11c20280c1c8848b20b03
private def ddm:=BE 525960 0x26e31009014095341503
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 9 (KA 39 (KA 40 (KA 41 (Kz (KM (KA 44 (KA 45 (KA 47 (KA 48 (BE 1205139 0xbb4615886020042983e519264492a97f92c0b3cc1753c630) (llh 0xff8fc55fb6c870242619cc73a9cbf6542ff95c1733c245a87c0)) (llh 0x3f157edb21c090986701fe873a9cbf6542ff95c1733c245a87c0)) (llm 0xbf17fd5c3e2300820661f20bea64f27914d68f0d2b04268)) Zu) (BE 1463187 0x4df817f02111f00000b84e4e221fca64b00bf220053609f92220)) (BE 1201044 0x6fc60057027811b82e5c070b88255268c7e500839861482218)) (KA 49 (KA 50 (Lm (KA 52 (Kz (KA 53 (KM (KA 44 (KA 45 (KA 48 (KA 54 (KA 55 (KA 56 (llh 0x27c66d7804f1c062843f05448fa9d851246ff95c173156345684628) (llh 0x57ce6b7804f1c1621063f0d448fa106bf6542ff95c1731d6245a84588)) (BE 132488 0x82c201086403)) (KA 57 (KA 58 (KA 59 (BE 1197200 0x9018c2750fe44382f108f5e2ffc7c1e46108b0380) (KA 60 (BE 398219 0x1200477c40820100b71cb) (KA 62 (KA 63 (BE 1065874 0x2c023c807f1181403223a4244a2bf95054b2113071b0) (BE 799631 0x1f87ea8334e03f91857d47a7c05f3ecea250548)) (lln 0x10570d)))) (BE 1065874 0x41cad804f1340f01123a4244a2bf950531d8b571168)) (BE 1066130 0x10525b488602805111c90fe2bf8a81496210981c2c0))) (KA 54 (BE 1336210 0x6d7f27c2ffd0c082841f054447a849f6048b4b4165406a0) (llh 0x2751fe95fe1c44494c3f223e932fd950bfe5705d2421c4678a84508))) (BE 1602450 0x23f11ffa2c0082616617c835e9d92f30e07c089a35a043c930d40)) Zu) (BE 1467282 0x2009f4fe04fd09f8009011c001448438c95224e938800520440)) (KA 65 (KM ddb (BE 1467282 0x2015f4fe04fd09f8009011c001448438c95224e938800520440)) (KA 67 (KA 68 (KA 70 (KA 71 (lli 0x242601be27e84fc004808e48b464811214fe690a4e300080220480) ddc) (KM (BE 660868 0x31febf08e) (BE 660868 0x845ffe8d))) (KM ddd (BE 660868 0x805ffe8d))) (KA 71 (KA 73 (BE 1069970 0x14e52aa102de7ea7e00501380062c475024994d9140150290) (lln 0x115b0c)) ddc)))) (BE 1062033 0x3a0911f30360e0011194131801004606a08b82270)) (BE 664721 0x36100f9c20c903c20c608492c4855328e8c1)) (KA 52 (Kz (lli 0x9802389fa13f0012023800289087192a44853f9a42938800520440) (BE 1061779 0x13809f3f60d070022300613322132bf281191405089188)) (BE 533642 0x2080fbc883304046881))) (KM (BE 1061769 0x8ebfd0504809fa909043) (KA 52 (Kz (lli 0x6b3f02fe85bc004988e000a2421d24c116017e420bce6624430) (BE 529543 0xcff712a287)) (BE 398219 0x1100475c152a2029c03d21)))) (BE 930707 0xbf015c1e0e0048c08984d1851bf2811a0110500e0))) (KA 74 (KA 75 (KA 76 (Kz (KA 53 (KM (KA 44 (BE 799635 0x7f68c8182839235098912408afe5014a3c9832) Zu) (lli 0x50029c2009f7fe05fc85983c0024c47244844b0580084b3bce72acc92)) (KM ddb (lli 0x82801ef7fe05fc85983c0024c47244844b0580084b3bce72acc92))) (BE 1069970 0x1c02020f1f24b203181ca244218c84014040047d80862662)) (BE 664463 0xb8811047c3c0f00c689598080575e2251)) (KA 77 (KA 76 (llm 0xe0585020043c23878008e2728911222c3bfe6e17309ea0782) (BE 934802 0xa03b04bc0f01c0048c149423313bf2404852248cc46b)) (BE 1196947 0x3180a021e258f002117208d2204a5830aff36167e0a211e))) (Kz (KM (BE 1062281 0x47d7f280a0253a24090103) (BE 1467284 0xb3f02fe4701670012623922421d0018b001096017e420bce7208c92)) (BE 664714 0x481fffde2174a4042806881)))) (Kz (Mw (KM (BE 1201042 0x15fb17c08000f1705c86b4e2b803f8fca04271220bc163a0) (KA 79 (KA 80 (KA 66 (KA 81 (KA 82 (KA 83 (KA 84 (BE 1196948 0xa1204febf06fa3000329070b108ea1118817e4834c37d22138) (BE 934804 0x11829001404dcbd2f80032290e4477c60e06fc9011a7e9170)) (BE 132741 0x42581c491)) (BE 263816 0x80505f0405001003)) (KA 85 (BE 1332114 0xa1d416049e9fc011c4e0018894c661317e4417309b923a0) (BE 1205139 0x119c8c2f00cf239bc06784121282170324ea09e9506ae91f920083499d2))) (BE 1606547 0x1ac23c0339f8c780a7adfc0801020c0470721a120c547435f91a0713f465911198)) (llk 0x2c046e64053f2fc1c7cc001a210038290a22106204c1f000bf1081aa410122)) (KA 54 (KA 86 (BE 1196946 0x6055fbf0bfb00424070a108d211b5817e4802361ce91d0) (llh 0x1c79f7818e45c05f8fec207085485c3c1d4261152889e8c11f920083e99d2)) (BE 1602706 0x2f80c7bb549fc11fe6140281004bc5acabcd1c047f1220b673612607615e0)))) (KM (BE 1066124 0x8c0a7dfcc8e20244c0612a4403050083) (KA 87 (KA 54 (KA 77 (KA 40 (BE 1201043 0x22043fbf0bf9388008440383862442190cd605f91044f0db2) dde) (ML (BE 1606803 0x16405bc9cf962ddf835fca3c010030120011c0d41a1120091ccd6035f88d02247f89) (KA 41 (KA 55 (KA 88 (KA 89 (KA 66 (BE 263559 0x8789208846a6) (BE 1328273 0x100e02bf2a75d3f02fe1020019a196017e24005e613da42e0)) (BE 525961 0x22291d0410c02408415051b)) (BE 656780 0x8de2949c880088088ca12090143cc6)) (BE 132485 0x209d2194)) (BE 263560 0xd29c22a4411094)))) (lli 0x58041ed00af67e05fd804988e000a22898660916017e420bce66245a0)) (BE 1061778 0x1d82cf7f604626070022310613462170bf281004f3c809a)))) (llh 0x25fa13e043b82700c45981125829d65177e4e03930054402006d0))) (KA 54 (KA 10 (KA 40 (KA 39 (Kz (KA 55 (Mw (KA 65 (KA 53 (KM (KA 44 (BE 1070227 0x2e93a6fea20105205c1809aca4258964bf8a005158312ac25f0) Zu) (BE 1467282 0x2009f4fe04fd09f8009011c001448438c95224e928840520440)) (KM ddb (BE 1467282 0x2015f4fe04fd09f8009011c001448438c95224e928840520440))) (KM ddd (lli 0x26fc09fa13f0012023800289087192a44805f9082928840520440))) (KM (KA 44 (BE 1070227 0x328c00e9bfa88041481711aca4258585bf8a005117c625586c0) Zu) (BE 1467027 0x4053b3f05fe167004991d2284003e8001611602fd085ea7007c9210))) ddf) (KA 55 (BE 1201043 0x2a019dbf427811b82e0211ac385c41568c7e5008280e1482248) ddf)) (Kz (KA 82 (KA 84 (KA 79 (KA 86 (KA 90 (KA 78 (KM (BE 1471634 0x1ea83f311f01000c04616808e214326828e76bf13410a36a22c2461900) (BE 1332370 0x758808be3f817f300082200e0706222086218d6388b0748620)) (KM (BE 661124 0x22fdafc10e) (BE 1201043 0x702efdf85fd8008440383862442190cd605f91044b000fd2310))) (KM (BE 1066125 0x11823f955fcc8e2024320a030952b050083) (BE 1196947 0x15be02afdf85fd80212039046908c692c0bf24011a13c03f9120))) (KM (BE 1066123 0x200abefe6471012044f0b512108083) (KA 91 (KA 92 (BE 263048 0x1b1419f2140010e3) (BE 1602452 0x4c0434748e047e7be0d7f07910046130681075466d406be4885c2cc00fd60df0)) (BE 132232 0x41a780275a480)))) (KA 93 (KA 78 (KA 94 (KA 95 (KA 65 (KM (BE 1471634 0x8f818f1ea83f41000c04616808e214326828e76bf13410a36a22c2461900) (BE 1336209 0x3e3780df38057c7f8200c4c04e0908b34c10e015d12f05d54c7f0)) (KM ddd (BE 1332113 0x18087101178fe0bfb00108807050c48843659c4b800fd22d0))) (KA 96 (KM (BE 1066380 0x83c8f892afe5009011110282d4720103) (BE 1332114 0x7011e2022f1fc17f60021100e0e189108643359c4b000fd2310)) (KM (BE 1066124 0x46043c8e08fefea0244c0612a2413050083) (BE 1332114 0x2a2e00fe2022f1fc17f60021100e512210c548b38904f00fd2220)))) (KM V6 (BE 1737874 0x47806805fc9d513f81afe610030120011c0d41a1120091ccd638917e1d642e20))) (KA 94 (KA 97 (KA 96 (KA 98 (llm 0x1dc9c0d797f60021100e0e18910864335847f21f444b000fd2310) (llf 0x80510f)) (KA 99 (llm 0x1dd545c067cbfb0010880728910862a45847f2208904f00fd2220) (llf 0x81520e))) (lln 0x149f0f)) (KA 69 (KM V6 (BE 1737874 0x8f48d389d513f81afe610030120011c0d41a1120091ccd638917e1d642e20)) (KA 66 (KM (BE 1066124 0x4388f9202df7f501204488285a9c8083) (BE 1606803 0x23d84e02dfbbf06bf98400c0480047035068448024733580d7e23408917e1d642e20)) (KA 85 (KA 100 (BE 263815 0x4e05c96c010f06) (KA 101 (BE 1062288 0x814544048ae7f200405030320d817f0d029303) (Lm (KA 102 (KA 103 (KA 104 (BE 525453 0x29aaaf5e0f2e80812181911011f43) (BE 803985 0x5e16070880a7db25c8c01f81c02146ac2054b790bb0)) (BE 530053 0xa087957d811)) (KA 105 (KM V6 (lll 0x1320eeb004bc97147bff017f30049847008144a18831963bc511c90c00)) (BE 132994 0x8266))) (lll 0x6053d98bac40bf98024c238000a214c6398b05ff8de0bc531c90b80)))) (KA 100 (KA 106 (KA 77 (KA 107 (BE 394888 0x5a3400441221590103) (BE 1057938 0x2f0cb386a01561cd202ff7f307801e0044658b305d89ae4d2)) (BE 1070226 0x12289da028c9016feaefe6001c5301c010c45310c2e22cc4ba)) (BE 1070226 0x44a5b029ed792af7577f3000e2980e05862298bc121166d9d22)) (KA 108 (KA 109 (KA 106 (ML (llm 0x1886ae035ed32fec0042201c14312210d9611fcc4225c007e92) (BE 1205140 0x1819c053d814012f48eff6081c5101e51912438be8b82fe4501489f00fd32)) (BE 799627 0xc8825c0d78e0a782830aa1148047c3)) (BE 1205652 0x320225ac4935eff18201c14401e04e0c628e10e1ae02fe11401429c74c1500)) (KA 110 (BE 1336724 0xc161856d9e7bc57efe310010e23be0cb6031e116602da465a242a3ec077e138038733e2c42) (KA 58 (BE 525962 0x534a320fd000841411c524503) (BE 1205651 0x3c17d6d1ab032ad77f8c10c40510630b414f0d7017f08a00a17a3a609260)))))))))) (BE 1340307 0xfe04dd9805f57ec38162820fc1a891f5049fb150bfe4b8172ea291550d80))) (KM (BE 1066124 0x8c147dfcc8e20244c0612a2413050083) (BE 1196947 0x159e026fdf85fd80212039046908c692c0bf24011a13c03f9120))) (KA 69 (KA 44 (BE 1332113 0x4027c7f811c08020b1785c835a795104885891896360) (BE 791939 0xc7fe0f)) (KA 111 (KA 66 (KM (BE 1066380 0x83e56bf8c8e1009011110282d4720103) (KA 88 (KA 112 (KA 85 (BE 1602194 0x980be3d4852409ba7f82ff00781000a240ca3009d122e02fe851654b007c9a) (BE 1336722 0x5d65c2227222f78fe30807021521f01d4098115298c047e1200202e87742)) (BE 132996 0xd4061300)) (BE 669068 0x232a2f4f8028046021506048cd0103))) (KA 85 (KA 113 (Lm (KA 103 (KA 114 (ML (BE 1332626 0x18eb4687d02ca7c1c011c1380006209c318f7fc3702e104d3a42) (BE 800394 0x14043c46341a3820140243915083)) (BE 1070481 0xbe21b259918dc222fe3005304e000188330c632c6269d20f00)) (KA 115 ddh (BE 795788 0x20a98053e027fbe45c412112f1a6893))) (BE 1467795 0x366c4b13ac205fc600498238000288298618c5817fe1bc0bc2987241700)) (KM (BE 1066123 0x2009befe6471012044f0b512108083) (BE 1467795 0x26086cd8912b59f805fc600498238000288a18c58017e1080bc2987241700))) (KA 88 (Lm (KA 103 (KA 79 (KA 61 (KA 116 (BE 525708 0xbdd8a0b789800902244729c8083) (BE 132740 0xec6c98d)) (KA 58 (KA 77 (BE 1209743 0x11c7d68a1a7525e5c6aa11a304007c2ae0c80543157423d3bfa2) (BE 1074575 0x171e346c1dd3c7095238d88830202609561508750957098a)) (KA 117 (KA 118 (BE 796048 0x3e61e72f14b2472e68c03c101462c01ef9a7261720) (llf 0x805b19)) (BE 1471631 0x143aaf02cf764f623062288ff30a0244561d6c8e61877761e80)))) (BE 1607056 0x77393c526b8abbf82738874c09013003a045ae1a306cc0153845ae22bbd58c2)) (KA 115 ddh (BE 796043 0x8b919ecbbe40241124498d123))) (KA 103 (KA 75 (KA 61 (KM (BE 1061769 0x4414fbfd0504809fa511043) (BE 664964 0x4d08ffd0d)) (KA 58 (BE 1336465 0x173c6053e38845988f2518101c1641f03a8b2577f1740e8ba3ba2) (KA 117 (KA 118 (BE 796048 0x3e61e72f14a988472f303c101462c01ef9a7261720) (llf 0x805b19)) (BE 1471631 0xa1d57811f9143b27b11800ff8ff30a0244561d6c8e61877761e80)))) (KA 58 (BE 1467793 0x2e3c672e63880458c23de100e05903e03a859152fe1940942e87742) (KA 105 (BE 1467794 0x5c54905ccd08747a0f47f1841241040ea64607bf87d03d083a4ee8215a0) (BE 1738130 0x238a30823993c42cae6bf8c20028086015a0684c6b02e7f0dc81721043275906240)))) (BE 1066126 0x10061e225447d0440132026017f1502a14123))) (BE 1336467 0x3eea38c0df917b8fe6101c10a9044e1e07504c1152444da3023f120040ba3ba2)))) (Mw (BE 132740 0x5da8785) (Lm (KA 89 (ML (KA 114 (BE 799627 0x2911071c980ef1c828252111027d043) (KA 119 (BE 1336210 0x65c0ef440979c820df7f6202c4704e1908b34c12664976632d12900ff12) (llf 0x84650c))) (KA 80 (KA 120 (BE 398731 0x2fac3a5cf26f0828d0a0d6) (BE 935313 0x52823f17bdcc52fbc020005207848e29092c265cf9c9c2ca0)) (BE 796045 0x1e8fc9c7123be22e1024642814491))) (BE 1066130 0x6b045e772245fc5c200a11141c035111808c48a46231d9b0f22)) (KA 66 (BE 1204884 0xb81678964057bfe59c041ca207848c6a25a1300135c2fe8a055e003e9a) (KA 121 (ML (llm 0xe82578997f27100108807070c48843219ac23f90822258007e92) (KA 72 (BE 1471380 0x616d9113b02bf5fd1a3810088420c72143a232670842d60d7e4d01a22cf00fec8c70) (BE 660622 0x40c3cd71e537258f1089624a197f180d))) (llf 0xc5230f)))))))) (llh 0x15805f97e84f810ee09c0311660449b8a75945df9380e4c0802006d0))) dde) (BE 132483 0x3a40a)) (KA 40 (KA 122 (KA 75 (KA 123 (Kz (KM (KA 44 (KA 47 (KA 124 (KA 125 (BE 1606547 0x47e11bf7807f1700906814f0bf21afd5f45f11108ff94704734f08622b2681960) (BE 1336212 0x9f81fe11789f01bdf11c5414c57123f3f33c6f0246ff95c1734c345684488)) (llf 0xcc141a)) (BE 1332113 0xeb44a3fd1004162f00a6835da209108f0891896360)) Zu) (lll 0x2c02ef08053f155ff80bf88e10049847008144298c310632c77a2209210870)) (BE 1066130 0xe02ff2014f95c7c5c20330381022353118a1060218b4582630)) (KA 11 (Lm (KA 41 (Kz (BE 529800 0x14004ffff0201940d081) (BE 799634 0x8087c9a4011ff881c41b0e466b264db8b0ea44b8)) (KA 126 (KA 127 (BE 935057 0xd7347089e7650ad090ec05e1216b6e0b03d46e08e8862a1) (BE 664720 0x3f03c9706421fa65301e38d4fec0b9013c5020)) (Mw (BE 664721 0xb8220e7cf94ca603c07946b8b5e05c8913c5020) (BE 132744 0x86e6b078414096)))) (BE 1196945 0xe043f250019c0845c00423a66277f9b0b1e25531e0)) (BE 935057 0x17c11c177d80a7a7e9f898fc07e04e31ebe2f4e07c08aa817b0))) (BE 1196947 0xe02ef0029f4037b88108b82084644cc8d2ff36168a742621f8)) (KA 11 (KA 69 (Kz (KM ddi (KA 87 (BE 1467538 0x58023e13ad55ff80bf98024c238000a2144618c11163bc332090b40) ddj)) (BE 930961 0x4e13bbf303c0e001230a46460a641c011501c0)) (Kz (KA 117 (KA 128 (KA 79 (KA 39 (lll 0x1e075f638958bf90a380024c4005120e1a0498080960bff1bc178664122) (Mw (KA 129 (KM ddi (BE 1467541 0xa00f8187851f048c863d61f817f98229c9186711e33c6b805fc4506c7442081309c0)) (BE 132232 0x42e7854158c80)) (KA 130 (KA 77 (BE 1467541 0x5817c0cbc4fc0b7863d97f89e07c008a711211af19c4780710e35c110e3900540600e33) (KA 115 (ML (BE 1737876 0x11ec66025f593cf3a7cf88335fc63c21000a02c80889421221238d1c6d60b9fc6e4172d) (Lm (KA 131 (BE 795788 0x2042f16047c49df22e2094c1891d106) (KA 132 (BE 529547 0x1610fd733a5ae208c1944a03fc6) (BE 803986 0x2f0b17b040f3e444a1037001f8d1a38184099e3e690b70))) (BE 1737876 0x23d944079eb229e41afe31e10801408607424471a38dac173f8dc82e4216788c196425c0))) (KA 133 (BE 525704 0x445426fc45219114e4b23) (BE 1074325 0x2c21ec9c0cbd4738aefe587000499110a621c1806821605f88400833a090b60)))) (BE 803725 0x1c079e407f8818e8987701dd384193d49e7ba)))) (BE 1737876 0x23c0c3c23f96e72cacd7f30800901642083a1223811ccd6089fc62411230419709642840)) (llf 0x8a5a1a)) (KA 89 (Mw (KA 88 (KM ddi (lll 0x5001c05fcf4e2ab3f017f300498880a214cc38cb005f8840bc2f2090c80)) (KA 84 (KA 134 (lln 0x1b5f19) (ML (llk 0x2c20eeb1d89e018bf98024c238040a214c618831960bff1bc178624122) (KM (BE 1061769 0x4425f457fa0a09013f4a293) (llk 0x78167e0045f8aacfc05fcc012613c000510a611c2398b005f8840bc332090b80)))) (KA 135 (BE 263816 0xed04724641010f06) (lln 0x1b9f19)))) (KA 77 (KM ddi (llk 0x2c5c002df8aacfc05fc4708024c238040a214c6188319600bf108178624542)) (ML (llk 0x2c5927b1d89ea18bf88e10049847008144298c310632c17fe3782f0c4b) (Lm (KA 114 (BE 668811 0x8ca818fc6047e200a02384451c82c6) (BE 1070482 0x908bf831e02498c4222fe300530621441986804022c527a120ec0)) (BE 1467796 0x96f16012710ac205fc60049828848829864020085817fe1bc0bc19c82416c0))))) (KA 75 (KA 136 (KM (BE 1061769 0x4416fbfd0504809fa511043) (BE 661379 0x173f3a0d)) (KA 87 (BE 1070225 0x17c187966c4029e5bbbf9805309c000c43118c6112ca4d848740) ddj)) (KA 87 (lll 0x2c5d8029f6ac5fcc012611c000510a230c6088b05ff8de0bc332090b40) ddj)))) (BE 1340308 0x9e087ce805fc7e4b88238805c070b50f482c85931147e440083880a92108c1))) (KA 137 (KA 39 (Kz (KA 138 (KM (BE 791944 0x4bc284efff3012b08204) (llk 0x4807052fc5567e02fe2186028e00093162144299280e032c017e2102f512109b0)) (KA 69 (KM ddi (BE 1467537 0x13007043f09c4aaffc05fc851c00126200289a8126020258ef5122)) (BE 1467538 0x9803821fd8e2562fe428e00093100144d409301012c17fe3782f5122))) ddk) (Kz (Mw (KM ddi (BE 1737875 0x8e091f1e99f54f7e06bf98400280b20222508488c8e36b00d7e2340b93b309642d40)) (KA 115 (ML (BE 1069971 0x1e0a5e600fd6b6a13008a0482c123d21292fe4a05158913c332) (Lm (KA 138 (BE 1070226 0x1bc0e091e5b948848bf93dc001b8463897c1b116718aa348460) (KA 103 (KA 114 (BE 800394 0xac51a30347040282488244c80b06) (BE 1209488 0x2cf08e02bfc81c55ac0c3ec88d291f110020218350e23ac61ac854d0)) (BE 795788 0x2026f16047c49df22e2094c1891d106))) (KA 139 (BE 1737875 0x9ec51c057d980f3e7d66bf8c7842001405901112842446471b582e7f11a05ca9642d40) (llf 0xd7240e)))) (KA 75 (KA 136 ddl (BE 1471632 0x23805cc1e79a014fb2bd7f3100140b204441439440021d6b3c2b218a0)) (BE 1737874 0x11c0f7e78053d6566bf98400280b2022250a48800216b05cfe3720b938f096428a0)))) ddk)) (KA 39 (llf 0x618521) (KA 84 (KA 75 (KM ddi (Kz (lll 0x17410029f3ab5fc11fcc20080740205716a1106588b1c63d4ec09d0b80) ddk)) (Kz (llk 0xba2c014f9d68fe6100403a0102b8b508832c458e306bf8ea0d4ec09d0b80) ddk)) (Kz (KA 88 (Mw (KM ddi (BE 1737875 0x8e02ff1e99f54f7e06bf98400280b20222508488c8e36b00d7e2340b93b309642d40)) (KA 115 (ML (Lm (KA 140 (KA 44 (BE 1196946 0x102af9007e5a9bfdf888c0a0784888e909c9d94ad843213a) (BE 791939 0x37fe0f)) (KA 141 (KM ddi (BE 792453 0x5803ff3b0d)) (KA 70 (BE 394121 0x50822fa083850902de4423) (KA 142 (KA 44 (BE 1061778 0x1007e4b37f6402e00d161c0888d32c4191560d909a) (BE 661378 0xc3fac)) (llf 0xc7360f))))) (KA 139 (BE 1738131 0x9eeeccd23810fe7c76a0cd7f0c7821000500b201109420910c8e1b58173f84680b929642) (llf 0xd7240e))) (KA 138 (BE 1205396 0xc7093e49ca6bbfc9670043604401e28cba06422e05fc4500a310510d30940) (KA 143 (BE 1070227 0x16509e05bc8079e63bbf89c2014c271443318c431ac0bf11004a48760) (BE 525706 0xa13beb1435840489209310406)))) (KA 75 (KA 136 ddl (KA 87 (BE 1074576 0x2f5266870282c25292efe30024c29c14413c70c22ce241fc0) ddm)) (KA 87 (BE 1467794 0x266870282ec5292c5fc600498538288278e1845817fe1bc0bca241fc0) ddm)))) (ML (Mw (Lm (KA 79 (lln 0x236a1) (BE 1340562 0x1cb486e063d888723bf9840190290c702715929351e447678e27213e1622)) (KA 144 (BE 2008211 0xef04ff77d2c58a11257632cff307402300c4005e266c30d842f31de359c135fe335826b52562) (BE 1606548 0x707077cb8e077e3805feffb130580b61e30423a167d2119171cef077f93b03b3e32ab1431c72))) (BE 669068 0x23bc7a0140231d1110a2c816060103)) (KA 79 (lln 0x236a1) (BE 799882 0x2348e083e200a12908891c82c6)))) (BE 668555 0x13053ff53c49520c32c05146))))))) (BE 263559 0x1c508a0484003)))) h (by decide+kernel)

end P2
theorem run {i b v k r e w a c j G f t:ℤ} (p:Bxs i b v k r e w a c j G f)
 (h:0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(r-f)/2-(r-f)/2%2<=t)):
 0≤38*i-10*b-40*v+12*k+9*r-17*e-8*w+3*c+18*j-8*G+8*f+8*t-10*(a/2):=by
 obtain ⟨⟨ii,bn,bi,vn,iv,ik,rn,en,eu,an,w4,so⟩,tv,⟨gf,gm,cr,um⟩,⟨fi,fr,af,fe,ff⟩,br⟩:=p
 obtain ⟨tn,te,tr,tl⟩:=h
 by_contra! KG
 rcases br with ⟨g0,j0,wp,ie,wi,we,wk,wv⟩|⟨gl,je,iv0,ws|⟨wh,wa,wi,wu⟩⟩
 ·have x0:0≤(i):=OC ii
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x3:0≤(r):=OC rn
  have x4:0≤(-1)*(e)+1:=OC eu
  have x5:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x6:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x7:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x8:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have x9:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have KW:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LH:0≤(r)+(-1)*(f):=OC fr
  have LS:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have LU:0≤(t):=OC tn
  have Kp:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have KN:0≤(a)+(-2)*((a/2)):=OC ii
  have La:0≤(-1)*(G):=OC g0
  have Ku:0≤(j):=OC j0
  have KV:0≤2*(i)+(-2)*(w)+(a):=OC wp
  have KL:(0≤(-1)*(e)∨0≤(r)+(-1)*(w)+(-1)):=OC we
  have MI:(0≤(-1)*(v)∨0≤(-1)*(e)):=OC wv
  have MU:(0≤(-1)*(v)∨0≤(r)+(-2)):=OC wv
  have MJ:0≤(-38)*(i)+10*(b)+40*(v)+(-12)*(k)+(-9)*(r)+17*(e)+8*(w)+(-3)*(c)+(-18)*(j)+8*(G)+(-8)*(f)+(-8)*(t)+10*((a/2))+(-1):=OC KG
  have MD:(0≤(c)∨0≤(-1)*(c)+(-1)):=OC ii
  have Mq:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have NJ:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have Ms:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have Lr:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have NP:(0≤(w)+(-2)∨0≤(-1)*(w)+1):=OC ii
  have Nb:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have Nk:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have OV:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have PK:(0≤(G)∨0≤(-1)*(G)+(-1)):=OC ii
  have O9:(0≤(t)+(-1)∨0≤(-1)*(t)):=OC ii
  have RG:(0≤(i)+(f)+(-1)*((a/2))∨0≤(-1)*(i)+(-1)*(f)+((a/2))+(-1)):=OC ii
  have Ri:(0≤(k)+(-3)∨0≤(-1)*(k)+2):=OC ii
  have TU:(0≤(k)+(-1)*(r)+(-1)∨0≤(-1)*(k)+(r)):=OC ii
  have TG:(0≤8*(((k-r+w)/16))+(-2)∨0≤(-8)*(((k-r+w)/16))+1):=OC ii
  have VE:(0≤(k)+(-1)*(a)+1∨0≤(-1)*(k)+(a)+(-2)):=OC ii
  have VX:(0≤(-2)*(k)+(a)+1∨0≤2*(k)+(-1)*(a)+(-2)):=OC ii
  have Xa:(0≤(k)+(-1)*(w)+(-1)∨0≤(-1)*(k)+(w)):=OC ii
  have Xd:(0≤(f)∨0≤(-1)*(f)+(-1)):=OC ii
  have Xk:(0≤(w)∨0≤(-1)*(w)+(-1)):=OC ii
  have pQ:(0≤((a/2))∨0≤(-1)*((a/2))+(-1)):=OC ii
  have sN:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have sO:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have x46:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have x47:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have yM:(0≤(((k-r+w)/16))∨0≤(-1)*(((k-r+w)/16))+(-1)):=OC ii
  have x49:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have x50:(0≤3*(i)+(-1)*(b)+(-2)*(v)+(k)+(-1)∨0≤(-3)*(i)+(b)+2*(v)+(-1)*(k)):=OC ii
  have x51:(0≤(b)∨0≤(-1)*(b)+(-1)):=OC ii
  have x52:(0≤(a)+(-3)∨0≤(-1)*(a)+2):=OC ii
  have x53:(0≤(-1)*(k)+2*(r)+(-1)*(f)+8*(((k-r+w)/16))+(-2)∨0≤(k)+(-2)*(r)+(f)+(-8)*(((k-r+w)/16))+1):=OC ii
  have x54:(0≤((G/64))∨0≤(-1)*((G/64))+(-1)):=OC ii
  exact P0.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨⟨x9,KW⟩,⟨LH,LS⟩⟩⟩⟩,⟨⟨⟨LU,⟨Kp,KN⟩⟩,⟨⟨La,Ku⟩,⟨KV,KL⟩⟩⟩,⟨⟨MI,⟨MU,MJ⟩⟩,⟨⟨MD,Mq⟩,⟨NJ,Ms⟩⟩⟩⟩⟩,⟨⟨⟨⟨Lr,⟨NP,Nb⟩⟩,⟨⟨Nk,OV⟩,⟨PK,O9⟩⟩⟩,⟨⟨RG,⟨Ri,TU⟩⟩,⟨⟨TG,VE⟩,⟨VX,Xa⟩⟩⟩⟩,⟨⟨⟨Xd,⟨Xk,pQ⟩⟩,⟨⟨sN,sO⟩,⟨x46,x47⟩⟩⟩,⟨⟨yM,⟨x49,x50⟩⟩,⟨⟨x51,x52⟩,⟨x53,x54⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(b):=OC bn
  have x1:0≤(i)+(-1)*(b):=OC bi
  have x2:0≤(-1)*(e)+1:=OC eu
  have x3:0≤(a):=OC an
  have x4:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x5:(0≤(-1)*(v)∨0≤(a)+(-1)):=OC tv
  have x6:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have x7:0≤(-1)*(G)+32*((G/32)):=OC gm
  have x8:0≤(c)+(-64)*((G/64)):=OD gm cr
  have x9:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have KW:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have LH:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have LS:0≤(i)+(f):=OC fi
  have LU:0≤(r)+(-1)*(f):=OC fr
  have Kp:0≤(-1)*(e)+(f)+(-2)*((f/2)):=OC fe
  have KN:0≤(e)+(-1)*(f)+2*((f/2)):=OC fe
  have La:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have Ku:0≤(t)+(-2)*((t/2)):=OC te
  have KV:0≤(-1)*(t)+2*((t/2)):=OC te
  have KL:0≤(w)+(-1)*(a)+(-1)*(G)+(f)+(t)+1:=OC tr
  have MI:0≤(a)+(-2)*((a/2)):=OC ii
  have MU:0≤(G)+(-32):=OC gl
  have MJ:0≤(-1)*(e)+(j):=OC je
  have MD:0≤(-1)*(i)+(-1)*(v)+(e):=OC iv0
  have Mq:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have NJ:0≤(i)+(r)+(-1)*(w):=OC ws
  have Ms:0≤(-38)*(i)+10*(b)+40*(v)+(-12)*(k)+(-9)*(r)+17*(e)+8*(w)+(-3)*(c)+(-18)*(j)+8*(G)+(-8)*(f)+(-8)*(t)+10*((a/2))+(-1):=OC KG
  have Lr:(0≤((t/2))+(-16)∨0≤(-1)*((t/2))+15):=OC ii
  have NP:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have Nb:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have Nk:(0≤(v)∨0≤(-1)*(v)+(-1)):=OC ii
  have OV:(0≤(c)+(-3)∨0≤(-1)*(c)+2):=OC ii
  have PK:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have O9:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have RG:(0≤(j)+(-1)∨0≤(-1)*(j)):=OC ii
  have Ri:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have TU:(0≤(w)+(-1)∨0≤(-1)*(w)):=OC ii
  have TG:(0≤(k)+(-3)∨0≤(-1)*(k)+2):=OC ii
  have VE:(0≤(i)+2*(r)+(-1)*(f)+8*(((k-r+w)/16))+(-3)∨0≤(-1)*(i)+(-2)*(r)+(f)+(-8)*(((k-r+w)/16))+2):=OC ii
  have VX:(0≤(w)+(-2)∨0≤(-1)*(w)+1):=OC ii
  have Xa:(0≤(((k-r+w)/16))+(-1)∨0≤(-1)*(((k-r+w)/16))):=OC ii
  have Xd:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have Xk:(0≤((f/2))∨0≤(-1)*((f/2))+(-1)):=OC ii
  have pQ:(0≤(r)+(-1)∨0≤(-1)*(r)):=OC ii
  have sN:(0≤(k)+(-1)∨0≤(-1)*(k)):=OC ii
  have sO:(0≤(a)+(-1)∨0≤(-1)*(a)):=OC ii
  have x46:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have x47:(0≤((t/2))+(-17)∨0≤(-1)*((t/2))+16):=OC ii
  have yM:(0≤(e)+(-1)∨0≤(-1)*(e)):=OC ii
  have x49:(0≤(c)+(-2)∨0≤(-1)*(c)+1):=OC ii
  have x50:(0≤((f/2))+(-2)∨0≤(-1)*((f/2))+1):=OC ii
  have x51:(0≤((t/2))+(-14)∨0≤(-1)*((t/2))+13):=OC ii
  have x52:(0≤((t/2))+(-15)∨0≤(-1)*((t/2))+14):=OC ii
  have x53:(0≤((f/2))+(-1)∨0≤(-1)*((f/2))):=OC ii
  have x54:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  exact P1.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨⟨x9,KW⟩,⟨LH,LS⟩⟩⟩⟩,⟨⟨⟨LU,⟨Kp,KN⟩⟩,⟨⟨La,Ku⟩,⟨KV,KL⟩⟩⟩,⟨⟨MI,⟨MU,MJ⟩⟩,⟨⟨MD,Mq⟩,⟨NJ,Ms⟩⟩⟩⟩⟩,⟨⟨⟨⟨Lr,⟨NP,Nb⟩⟩,⟨⟨Nk,OV⟩,⟨PK,O9⟩⟩⟩,⟨⟨RG,⟨Ri,TU⟩⟩,⟨⟨TG,VE⟩,⟨VX,Xa⟩⟩⟩⟩,⟨⟨⟨Xd,⟨Xk,pQ⟩⟩,⟨⟨sN,sO⟩,⟨x46,x47⟩⟩⟩,⟨⟨yM,⟨x49,x50⟩⟩,⟨⟨x51,x52⟩,⟨x53,x54⟩⟩⟩⟩⟩⟩
 ·have x0:0≤(i):=OC ii
  have x1:0≤(b):=OC bn
  have x2:0≤(i)+(-1)*(b):=OC bi
  have x3:0≤(v):=OC vn
  have x4:0≤(-1)*(i)+(-1)*(v)+1:=OC iv
  have x5:0≤(e):=OC en
  have x6:0≤(-1)*(e)+1:=OC eu
  have x7:0≤(a):=OC an
  have x8:0≤3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w):=OC so
  have x9:(0≤(-1)*(v)∨0≤(a)+(-1)):=OC tv
  have KW:(0≤(-1)*(v)∨0≤(-1)*(a)+1):=OC tv
  have LH:(0≤(-1)*(v)∨0≤2*(k)+(-1)*(w)+(-4)):=OC tv
  have LS:0≤(G)+(-32)*((G/32)):=OC gm
  have LU:0≤(-1)*(G)+32*((G/32)):=OC gm
  have Kp:0≤(c)+(-64)*((G/64)):=OD gm cr
  have KN:0≤(-1)*(c)+64*((G/64)):=OD gm cr
  have La:0≤2*((G/64))+(-1)*((G/32))+1:=OC gm
  have Ku:0≤(k)+(-1)*(r)+(w)+(-16)*(((k-r+w)/16)):=OC um
  have KV:0≤(-1)*(k)+(r)+(-1)*(w)+16*(((k-r+w)/16)):=OC um
  have KL:0≤(i)+(f):=OC fi
  have MI:0≤(i)+(-1)*(a)+2*(f)+1:=OC af
  have MU:0≤(-1)*(e)+(f)+(-2)*((f/2)):=OC fe
  have MJ:0≤(e)+(-1)*(f)+2*((f/2)):=OC fe
  have MD:0≤(r)+(-1)*(f)+(-4)*(((r-f)/4)):=OC ff
  have Mq:0≤(-1)*(r)+(f)+4*(((r-f)/4))+2:=OC ff
  have NJ:0≤(t)+(-2)*((t/2)):=OC te
  have Ms:0≤(-1)*(t)+2*((t/2)):=OC te
  have Lr:0≤(a)+(-2)*((a/2)):=OC ii
  have NP:0≤(-1)*(a)+2*((a/2))+1:=OC ii
  have Nb:0≤(G)+(-32):=OC gl
  have Nk:0≤(-1)*(e)+(j):=OC je
  have OV:0≤(e)+(-1)*(j):=OC je
  have PK:0≤(-1)*(i)+(-1)*(v)+(e):=OC iv0
  have O9:0≤(t)+(-2)*(((r-f)/4)):=OE tl gl ff
  have RG:0≤(r)+(w)+(-1)*(a)+(-2)*(G):=OC wa
  have Ri:0≤(-1)*(r)+(-1)*(w)+(a)+2*(G):=OC wa
  have TU:0≤(i)+(-4)*(v)+2*(r)+(-1)*(w):=OC wi
  have TG:0≤5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+4*(G)+2:=OC wu
  have VE:0≤(-38)*(i)+10*(b)+40*(v)+(-12)*(k)+(-9)*(r)+17*(e)+8*(w)+(-3)*(c)+(-18)*(j)+8*(G)+(-8)*(f)+(-8)*(t)+10*((a/2))+(-1):=OC KG
  have VX:(0≤(((r-f)/4))+(-6)∨0≤(-1)*(((r-f)/4))+5):=OC ii
  have Xa:(0≤((f/2))∨0≤(-1)*((f/2))+(-1)):=OC ii
  have Xd:(0≤(j)+(-1)∨0≤(-1)*(j)):=OC ii
  have Xk:(0≤(((k-r+w)/16))+(-3)∨0≤(-1)*(((k-r+w)/16))+2):=OC ii
  have pQ:(0≤((G/32))+(-2)∨0≤(-1)*((G/32))+1):=OC ii
  have sN:(0≤((G/64))+(-1)∨0≤(-1)*((G/64))):=OC ii
  have sO:(0≤(((k-r+w)/16))+(-8)∨0≤(-1)*(((k-r+w)/16))+7):=OC ii
  have x46:(0≤(i)+(-1)∨0≤(-1)*(i)):=OC ii
  have x47:(0≤(t)+(-31)∨0≤(-1)*(t)+30):=OC ii
  have yM:(0≤(((r-f)/4))+(-16)∨0≤(-1)*(((r-f)/4))+15):=OC ii
  have x49:(0≤(((k-r+w)/16))+(-2)∨0≤(-1)*(((k-r+w)/16))+1):=OC ii
  have x50:(0≤(r)+(-26)∨0≤(-1)*(r)+25):=OC ii
  have x51:(0≤(c)+(-2)∨0≤(-1)*(c)+1):=OC ii
  have x52:(0≤(k)+(-20)∨0≤(-1)*(k)+19):=OC ii
  have x53:(0≤(c)+(-6)∨0≤(-1)*(c)+5):=OC ii
  have x54:(0≤((a/2))+(-1)∨0≤(-1)*((a/2))):=OC ii
  have x55:(0≤(f)+(-1)∨0≤(-1)*(f)):=OC ii
  have x56:(0≤(-2)*(((k-r+w)/16))+(((r-f)/4))∨0≤2*(((k-r+w)/16))+(-1)*(((r-f)/4))+(-1)):=OC ii
  have x57:(0≤(r)+(-2)*(t)+(-1)∨0≤(-1)*(r)+2*(t)):=OC ii
  have x58:(0≤(-2)*(r)+(w)∨0≤2*(r)+(-1)*(w)+(-1)):=OC ii
  have x59:(0≤(k)+(-1)*(c)∨0≤(-1)*(k)+(c)+(-1)):=OC ii
  have x60:(0≤(-2)*(r)+(G)+32∨0≤2*(r)+(-1)*(G)+(-33)):=OC ii
  have x61:(0≤(G)+(-3)*(t)+(-3)∨0≤(-1)*(G)+3*(t)+2):=OC ii
  have x62:(0≤(r)+(-1)*(G)+16*((G/32))+(-17)∨0≤(-1)*(r)+(G)+(-16)*((G/32))+16):=OC ii
  have x63:(0≤(t)+(-1)*(((r-f)/4))+(-17)∨0≤(-1)*(t)+(((r-f)/4))+16):=OC ii
  have x64:(0≤((f/2))+(-1)∨0≤(-1)*((f/2))):=OC ii
  have x65:(0≤(c)+(-5)∨0≤(-1)*(c)+4):=OC ii
  have x66:(0≤((a/2))+(-2)∨0≤(-1)*((a/2))+1):=OC ii
  have x67:(0≤(-2)*(c)+(G)+(-28)∨0≤2*(c)+(-1)*(G)+27):=OC ii
  have x68:(0≤(-1)*(c)+3∨0≤(c)+(-4)):=OC ii
  have x69:(0≤(c)+(-3)∨0≤(-1)*(c)+2):=OC ii
  have x70:(0≤(-1)*(c)+2∨0≤(c)+(-3)):=OC ii
  have x71:(0≤(f)+(-1)*((a/2))∨0≤(-1)*(f)+((a/2))+(-1)):=OC ii
  have x72:(0≤(r)+(-1)*(G)+9∨0≤(-1)*(r)+(G)+(-10)):=OC ii
  have x73:(0≤(c)+(-16)*((G/32))+13∨0≤(-1)*(c)+16*((G/32))+(-14)):=OC ii
  have x74:(0≤(r)+(-25)∨0≤(-1)*(r)+24):=OC ii
  have x75:(0≤(c)+(-1)∨0≤(-1)*(c)):=OC ii
  have x76:(0≤(k)+(-19)∨0≤(-1)*(k)+18):=OC ii
  have x77:(0≤(b)+(-1)∨0≤(-1)*(b)):=OC ii
  have x78:(0≤(c)+(-4)∨0≤(-1)*(c)+3):=OC ii
  have x79:(0≤(((r-f)/4))+(-5)∨0≤(-1)*(((r-f)/4))+4):=OC ii
  have x80:(0≤(k)+(-27)∨0≤(-1)*(k)+26):=OC ii
  have x81:(0≤((a/2))+(-3)∨0≤(-1)*((a/2))+2):=OC ii
  have x82:(0≤(f)+(-3)∨0≤(-1)*(f)+2):=OC ii
  have x83:(0≤(k)+(-1)*(r)+(a)+(G)+(-1)*((a/2))+(-8)*(((k-r+w)/16))+(-14)∨0≤(-1)*(k)+(r)+(-1)*(a)+(-1)*(G)+((a/2))+8*(((k-r+w)/16))+13):=OC ii
  have x84:(0≤((f/2))+(-2)∨0≤(-1)*((f/2))+1):=OC ii
  have x85:(0≤(r)+(-24)∨0≤(-1)*(r)+23):=OC ii
  have x86:(0≤(f)+(-5)∨0≤(-1)*(f)+4):=OC ii
  have x87:(0≤(r)+(-22)∨0≤(-1)*(r)+21):=OC ii
  have x88:(0≤(t)+(-10)∨0≤(-1)*(t)+9):=OC ii
  have x89:(0≤(r)+(-23)∨0≤(-1)*(r)+22):=OC ii
  have x90:(0≤((f/2))+(-3)∨0≤(-1)*((f/2))+2):=OC ii
  have x91:(0≤(-16)*(i)+5*(b)+20*(v)+(-6)*(k)+(-3)*(r)+8*(e)+(w)+(a)+(-2)*(c)+(-9)*(j)+7*(G)+(-4)*(f)+(-4)*(t)+4*((a/2))+32*((G/64))∨0≤16*(i)+(-5)*(b)+(-20)*(v)+6*(k)+3*(r)+(-8)*(e)+(-1)*(w)+(-1)*(a)+2*(c)+9*(j)+(-7)*(G)+4*(f)+4*(t)+(-4)*((a/2))+(-32)*((G/64))+(-1)):=OC ii
  have x92:(0≤((a/2))+(-5)∨0≤(-1)*((a/2))+4):=OC ii
  have x93:(0≤(((r-f)/4))+(-2)∨0≤(-1)*(((r-f)/4))+1):=OC ii
  have x94:(0≤(f)+(-7)∨0≤(-1)*(f)+6):=OC ii
  have x95:(0≤(f)+(-16)∨0≤(-1)*(f)+15):=OC ii
  have x96:(0≤((f/2))+(-4)∨0≤(-1)*((f/2))+3):=OC ii
  have x97:(0≤(-1)*(c)+32*((G/64))+1∨0≤(c)+(-32)*((G/64))+(-2)):=OC ii
  have x98:(0≤(-1)*(c)+48*((G/64))∨0≤(c)+(-48)*((G/64))+(-1)):=OC ii
  have x99:(0≤(-16)*((G/64))∨0≤16*((G/64))+(-1)):=OC ii
  have BWC:(0≤(c)+(-1)*((f/2))∨0≤(-1)*(c)+((f/2))+(-1)):=OC ii
  have BWD:(0≤(-2)*(k)+(w)+3∨0≤2*(k)+(-1)*(w)+(-4)):=OC ii
  have BZ0:(0≤2*(a)+(-6)∨0≤(-2)*(a)+5):=OC ii
  have BZ1:(0≤(k)+(-26)∨0≤(-1)*(k)+25):=OC ii
  have BeO:(0≤(w)+(-1)*(G)+(-13)∨0≤(-1)*(w)+(G)+12):=OC ii
  have BeP:(0≤(-1)*(a)+2∨0≤(a)+(-3)):=OC ii
  have BeQ:(0≤(f)+(-2)*((f/2))+(-1)∨0≤(-1)*(f)+2*((f/2))):=OC ii
  have BeR:(0≤(-2)*(r)+(w)+(-1)∨0≤2*(r)+(-1)*(w)):=OC ii
  have BeS:(0≤(a)+(-1)*((f/2))∨0≤(-1)*(a)+((f/2))+(-1)):=OC ii
  have BeT:(0≤(-1)*((f/2))+2∨0≤((f/2))+(-3)):=OC ii
  have BeU:(0≤(a)+(-1)*(t)+5∨0≤(-1)*(a)+(t)+(-6)):=OC ii
  have BeV:(0≤(f)+(-2)∨0≤(-1)*(f)+1):=OC ii
  have Biz:(0≤(i)+(f)+(-1)*((a/2))∨0≤(-1)*(i)+(-1)*(f)+((a/2))+(-1)):=OC ii
  have Bnv:(0≤(a)+(-3)∨0≤(-1)*(a)+2):=OC ii
  have Bnw:(0≤(G)+(-34)∨0≤(-1)*(G)+33):=OC ii
  have Bnx:(0≤(e)+(-1)∨0≤(-1)*(e)):=OC ii
  have Bny:(0≤(-1)*(t)+(-1)*(((r-f)/4))+16*((G/32))+(-2)∨0≤(t)+(((r-f)/4))+(-16)*((G/32))+1):=OC ii
  have Bnz:(0≤(t)+(-11)∨0≤(-1)*(t)+10):=OC ii
  have Bn0:(0≤(t)+(-1)*((t/2))+(-6)∨0≤(-1)*(t)+((t/2))+5):=OC ii
  have Bn1:(0≤(-16)*((G/32))+16∨0≤16*((G/32))+(-17)):=OC ii
  have Bn2:(0≤(-2)*(r)+(w)+1∨0≤2*(r)+(-1)*(w)+(-2)):=OC ii
  have Bn3:(0≤(-1)*(c)+32*((G/64))∨0≤(c)+(-32)*((G/64))+(-1)):=OC ii
  have Bn4:(0≤(r)+(-27)∨0≤(-1)*(r)+26):=OC ii
  have Bn5:(0≤(k)+(-22)∨0≤(-1)*(k)+21):=OC ii
  have Bn6:(0≤((t/2))+(-16)∨0≤(-1)*((t/2))+15):=OC ii
  have Bn7:(0≤(((k-r+w)/16))+(-9)∨0≤(-1)*(((k-r+w)/16))+8):=OC ii
  have Bn8:(0≤(t)+(-13)∨0≤(-1)*(t)+12):=OC ii
  have BtQ:(0≤(((r-f)/4))+(-7)∨0≤(-1)*(((r-f)/4))+6):=OC ii
  have BtR:(0≤((t/2))+(-6)∨0≤(-1)*((t/2))+5):=OC ii
  have BtS:(0≤(i)+(-2)*(v)+2*(r)+(-1)*(G)+(-2)*(((r-f)/4))+(-1)*((f/2))+(-1)∨0≤(-1)*(i)+2*(v)+(-2)*(r)+(G)+2*(((r-f)/4))+((f/2))):=OC ii
  have BtT:(0≤2*(i)+(-4)*(b)+(-4)*(v)+2*(r)+4*(e)+(-1)*(c)+(-4)*(j)+(-2)*(G)+24*((G/64))+20*((G/32))+4∨0≤(-2)*(i)+4*(b)+4*(v)+(-2)*(r)+(-4)*(e)+(c)+4*(j)+2*(G)+(-24)*((G/64))+(-20)*((G/32))+(-5)):=OC ii
  have BtU:(0≤(-1)*(k)+25∨0≤(k)+(-26)):=OC ii
  have BtV:(0≤(w)+(-1)*(G)+(-12)∨0≤(-1)*(w)+(G)+11):=OC ii
  have BtW:(0≤(-2)*(r)+(G)+11∨0≤2*(r)+(-1)*(G)+(-12)):=OC ii
  have BtX:(0≤((t/2))+(-5)∨0≤(-1)*((t/2))+4):=OC ii
  have B7L:(0≤(-1)*((t/2))+4∨0≤((t/2))+(-5)):=OC ii
  have B7M:(0≤(G)+(-33)∨0≤(-1)*(G)+32):=OC ii
  have B7N:(0≤(t)+(-12)∨0≤(-1)*(t)+11):=OC ii
  have B7O:(0≤(v)+(-1)∨0≤(-1)*(v)):=OC ii
  have B7P:(0≤(-32)*((G/64))∨0≤32*((G/64))+(-1)):=OC ii
  have B7Q:(0≤(r)+(-2)*(G)+44∨0≤(-1)*(r)+2*(G)+(-45)):=OC ii
  have CFQ:(0≤(r)+(-1)*(c)+(-21)∨0≤(-1)*(r)+(c)+20):=OC ii
  have CFR:(0≤32*((G/64))+(-2)∨0≤(-32)*((G/64))+1):=OC ii
  have CFS:(0≤(r)+(-1)*(G)+10∨0≤(-1)*(r)+(G)+(-11)):=OC ii
  have CFT:(0≤(t)+(-9)∨0≤(-1)*(t)+8):=OC ii
  exact P2.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (a)) (.branch 9 (.leaf (c)) (.leaf (j)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (G)) (.leaf (f))) (.branch 13 (.leaf (t)) (.branch 14 (.leaf ((a/2))) (.leaf ((G/64)))))) (.branch 17 (.branch 16 (.leaf (((k-r+w)/16))) (.leaf (((r-f)/4)))) (.branch 18 (.leaf ((f/2))) (.branch 19 (.leaf ((t/2))) (.leaf ((G/32)))))))) ⟨⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,LS⟩⟩,⟨⟨LU,Kp⟩,⟨KN,⟨La,Ku⟩⟩⟩⟩⟩,⟨⟨⟨⟨KV,KL⟩,⟨MI,MU⟩⟩,⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩⟩,⟨⟨⟨Lr,NP⟩,⟨Nb,Nk⟩⟩,⟨⟨OV,PK⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨TU,TG⟩,⟨VE,VX⟩⟩,⟨⟨Xa,Xd⟩,⟨Xk,⟨pQ,sN⟩⟩⟩⟩,⟨⟨⟨sO,x46⟩,⟨x47,yM⟩⟩,⟨⟨x49,x50⟩,⟨x51,⟨x52,x53⟩⟩⟩⟩⟩,⟨⟨⟨⟨x54,x55⟩,⟨x56,x57⟩⟩,⟨⟨x58,x59⟩,⟨x60,⟨x61,x62⟩⟩⟩⟩,⟨⟨⟨x63,x64⟩,⟨x65,x66⟩⟩,⟨⟨x67,x68⟩,⟨x69,⟨x70,x71⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨x72,x73⟩,⟨x74,x75⟩⟩,⟨⟨x76,x77⟩,⟨x78,⟨x79,x80⟩⟩⟩⟩,⟨⟨⟨x81,x82⟩,⟨x83,x84⟩⟩,⟨⟨x85,x86⟩,⟨x87,⟨x88,x89⟩⟩⟩⟩⟩,⟨⟨⟨⟨x90,x91⟩,⟨x92,x93⟩⟩,⟨⟨x94,x95⟩,⟨x96,⟨x97,x98⟩⟩⟩⟩,⟨⟨⟨x99,BWC⟩,⟨BWD,BZ0⟩⟩,⟨⟨BZ1,BeO⟩,⟨BeP,⟨BeQ,BeR⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨BeS,BeT⟩,⟨BeU,BeV⟩⟩,⟨⟨Biz,Bnv⟩,⟨Bnw,⟨Bnx,Bny⟩⟩⟩⟩,⟨⟨⟨Bnz,Bn0⟩,⟨Bn1,Bn2⟩⟩,⟨⟨Bn3,Bn4⟩,⟨Bn5,⟨Bn6,Bn7⟩⟩⟩⟩⟩,⟨⟨⟨⟨Bn8,BtQ⟩,⟨BtR,BtS⟩⟩,⟨⟨BtT,BtU⟩,⟨BtV,⟨BtW,BtX⟩⟩⟩⟩,⟨⟨⟨B7L,B7M⟩,⟨B7N,⟨B7O,B7P⟩⟩⟩,⟨⟨B7Q,CFQ⟩,⟨CFR,⟨CFS,CFT⟩⟩⟩⟩⟩⟩⟩⟩
end EP78x894
set_option maxHeartbeats 2300000
def A8M.eligible (d:A8M) (flat:Bool):Prop:=
 if flat then d=⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ else
  0<=d.t/\ (
  d=⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ \/
  d=⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ \/
  d=⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ \/
  d=⟨-48680213,-51524029,28583737,16544327,-5464633,-20516770,6511679,0,-10506138,10572848,10572848,-11700076⟩ \/
  d=⟨-49922026,-65455925,30137944,17252157,-8740360,-22102794,6493428,0,-9592586,9649489,9649489,-11859514⟩ \/
  d=⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩ \/
  d=⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ \/
  d=⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ \/
  d=⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ \/
  d=⟨-32742928,-67255744,20409021,13218851,-32742928,-12333907,5199046,32742928,-14159104,33627872,14159104,-34512816⟩ \/
  d=⟨-23949576,-110294100,31092432,25210080,-52521000,-21848736,8193276,52521000,-20588232,20378148,20588232,-23739492⟩ \/
  d=⟨-27858940,-108796492,33210789,26539306,-59236904,-26099428,8870873,59236904,-16275486,12463210,16275486,-12903088⟩ \/
  d=⟨-26315780,-105263120,31578936,23684202,-44736826,-21052624,7894734,47368404,-21052624,21052624,21052624,-26315780⟩)
private theorem K3 {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:Ibf i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=50*i-48*b+11*k+13*r-13*w+2*c-24*t:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr,UJ,yR,Zl,vX,YF,Vd,Qe,Wr,W3,Pb,
  YH,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,hvt,hbr⟩:=p
 have cn:0<=c:=by omega
 have an:0<=aa:=by omega
 have dn:0<=d:=by omega
 have tn:0<=tt:=by omega
 have gn:0<=gg:=by omega
 have zn:0<=z:=by omega
 have t0:0<=t:=by omega
 have t1:t<=1:=by omega
 rcases hbr with zz|ll|hh
 .obtain ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,_,_,_⟩:=zz
  have cz:c<=0:=by omega
  have ez:gg<=0:=by omega
  have gz:z<=0:=by omega
  rcases (le_or_gt q 0) with s0|s0
  .rcases (le_or_gt (r-w) (-1)) with s1|s1
   .linarith only[h3,h4,h6,Qr,Pb,cn,t1,s0,s1]
   .rcases (le_or_gt q (-1)) with s2|s2
    .linarith only[h2,h3,h4,h5,Pb,cn,t1,s2]
    .rcases (le_or_gt u 0) with s3|s3
     .rcases (le_or_gt (k+w) 0) with s4|s4
      .linarith only[h2,TD,W3,h31,h35,cn,an,s1,s2,s3,s4]
      .rcases (le_or_gt i 0) with s5|s5
       .rcases (le_or_gt (r-w) 0) with s6|s6
        .linarith only[h1,h3,Qr,Pb,s0,s4,s5,s6]
        .linarith only[h0,h2,W3,cn,t1,s2,s6]
       .rcases (le_or_gt aa 0) with s6|s6
        .rcases (le_or_gt u (-1)) with s7|s7
         .rcases (le_or_gt w 1) with s8|s8
          .linarith only[h2,W3,h31,h35,cn,an,s2,s5,s7,s8]
          .linarith only[h3,h4,Wr,a4,s6,s8]
         .linarith only[h2,Wr,Pb,h30,h35,cn,s0,s4,s5,s6,s7]
        .rcases (le_or_gt (k+w) 1) with s7|s7
         .linarith only[h2,W3,h31,h35,cn,s1,s2,s3,s5,s6,s7]
         .rcases (le_or_gt aa 1) with s8|s8
          .rcases (le_or_gt u (-1)) with s9|s9
           .rcases (le_or_gt w 2) with s10|s10
            .linarith only[h2,W3,h31,h35,cn,s2,s5,s6,s9,s10]
            .linarith only[h3,h4,Wr,a4,s8,s10]
           .linarith only[h2,Wr,Pb,h30,h35,cn,s0,s5,s7,s8,s9]
          .rcases (le_or_gt (r-w) 0) with s9|s9
           .linarith only[h3,h4,Qr,Pb,h31,h35,cn,s0,s3,s8,s9]
           .linarith only[h2,W3,cn,t1,s2,s5,s9]
     .rcases (le_or_gt aa 0) with s4|s4
      .linarith only[h0,h2,h6,W3,h30,h34,cn,t1,s2,s3,s4]
      .rcases (le_or_gt (k+w) 0) with s5|s5
       .linarith only[h2,h3,h4,Zl,W3,h28,h30,h35,cn,dn,s2,s3,s4,s5]
       .rcases (le_or_gt aa 1) with s6|s6
        .linarith only[h2,Zl,Pb,h28,h30,h34,cn,dn,t1,s0,s3,s5,s6]
        .rcases (le_or_gt ff 0) with s7|s7
         .linarith only[h8,Zl,Qe,h23,a5,s6,s7]
         .rcases (le_or_gt aa 2) with s8|s8
          .linarith only[h2,h7,Zl,W3,YH,h28,h30,h34,cn,dn,t1,s2,s3,s7,s8]
          .rcases (le_or_gt (r-w) 0) with s9|s9
           .linarith only[h3,h4,Qr,Zl,Pb,h28,h35,cn,dn,s0,s8,s9]
           .linarith only[h2,h3,Qr,yR,Zl,W3,h35,cn,t1,s2,s8,s9]
  .linarith only[h2,h3,h4,W3,cn,t1,a6,s0]
 .obtain ⟨a0,a1,a2,a3,a4⟩:=ll
  rcases (le_or_gt q 0) with s0|s0
  .rcases (le_or_gt (r-w) (-1)) with s1|s1
   .linarith only[h3,h4,h6,Qr,Vd,Pb,t1,a0,s0,s1]
   .rcases (le_or_gt q (-1)) with s2|s2
    .linarith only[h2,h3,h4,h5,Vd,Pb,t1,a0,s2]
    .rcases (le_or_gt ff (-1)) with s3|s3
     .linarith only[h2,h3,h4,h8,Zl,Vd,W3,h23,h35,an,a0,s1,s2,s3]
     .rcases (le_or_gt u 0) with s4|s4
      .rcases (le_or_gt (k+w) 0) with s5|s5
       .linarith only[h2,h3,Qr,Vd,W3,YH,h28,h31,h35,an,dn,a0,a3,s2,s3,s4,s5]
       .rcases (le_or_gt i 0) with s6|s6
        .rcases (le_or_gt (r-w) 0) with s7|s7
         .linarith only[h1,h3,Qr,Pb,s0,s5,s6,s7]
         .linarith only[h0,h2,Vd,W3,t1,a0,s2,s7]
        .rcases (le_or_gt u (-1)) with s7|s7
         .rcases (le_or_gt (k+w) 1) with s8|s8
          .linarith only[h2,Vd,W3,h31,h35,an,a0,s1,s2,s6,s7,s8]
          .rcases (le_or_gt ff 0) with s9|s9
           .rcases (le_or_gt tt 0) with s10|s10
            .linarith only[h8,Pb,h23,h33,s0,s8,s9,s10]
            .linarith only[h2,h3,h4,Qr,Vd,Pb,YH,h32,t1,a0,a3,s0,s3,s10]
           .rcases (le_or_gt (r-w) 0) with s10|s10
            .linarith only[h3,h4,Qr,Vd,Pb,YH,h28,dn,t1,a0,a3,s0,s9,s10]
            .linarith only[h2,Vd,W3,t1,a0,s2,s6,s10]
         .rcases (le_or_gt aa 0) with s8|s8
          .linarith only[h2,h3,Vd,Wr,W3,YH,h28,h30,h35,dn,a0,a3,s2,s3,s6,s7,s8]
          .rcases (le_or_gt tt 0) with s9|s9
           .rcases (le_or_gt ff 0) with s10|s10
            .linarith only[h2,h8,Vd,h23,h31,h33,h35,a0,s1,s4,s5,s6,s8,s9,s10]
            .rcases (le_or_gt (r-w) 0) with s11|s11
             .linarith only[h3,h4,Qr,Vd,Pb,YH,h28,dn,t1,a0,a3,s0,s10,s11]
             .linarith only[h2,Vd,W3,t1,a0,s2,s6,s11]
           .linarith only[h2,h3,h4,Zl,Vd,W3,h30,h32,t1,a0,s2,s7,s9]
      .rcases (le_or_gt aa 1) with s5|s5
       .rcases (le_or_gt (r-w) 0) with s6|s6
        .linarith only[h3,yR,Zl,Wr,YH,h30,a3,s3,s4,s5,s6]
        .linarith only[h2,Zl,Vd,W3,h28,h30,dn,t1,a0,s2,s4,s6]
       .rcases (le_or_gt ff 0) with s6|s6
        .linarith only[h2,h3,h4,h8,Zl,Vd,W3,h23,h28,h30,h35,dn,a0,s2,s4,s5,s6]
        .rcases (le_or_gt (r-w) 0) with s7|s7
         .linarith only[h3,h4,Qr,Vd,Pb,YH,h28,dn,t1,a0,a3,s0,s6,s7]
         .linarith only[h0,h2,Vd,W3,t1,a0,s2,s7]
  .linarith only[h2,h3,h4,Vd,W3,t1,a0,a4,s0]
 .obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩:=hh
  rcases (le_or_gt q 2) with s0|s0
  .linarith only[h2,h3,h4,Qr,Vd,Pb,h35,an,t1,a0,a5,s0]
  .rcases (le_or_gt gg 0) with s1|s1
   .rcases (le_or_gt (r-w) (-23)) with s2|s2
    .linarith only[h3,h4,Vd,h25,a3,a7,a8,s1,s2]
    .rcases (le_or_gt r 21) with s3|s3
     .linarith only[h2,h3,W3,h35,cn,an,a0,a5,a7,s0,s2,s3]
     .rcases (le_or_gt aa 0) with s4|s4
      .linarith only[h0,h2,Vd,W3,h25,h34,t1,a6,s0,s1,s3,s4]
      .rcases (le_or_gt r 22) with s5|s5
       .linarith only[h2,h3,W3,h35,cn,a0,a3,a5,a8,s0,s2,s4,s5]
       .rcases (le_or_gt aa 1) with s6|s6
        .linarith only[h0,h2,Vd,W3,h25,h34,t1,a6,s0,s1,s5,s6]
        .rcases (le_or_gt (r-w) (-22)) with s7|s7
         .linarith only[h2,h3,h8,Vd,W3,h25,h35,a3,a5,a8,s0,s1,s6,s7]
         .linarith only[h0,h2,W3,cn,t1,s0,s7]
   .rcases (le_or_gt q 8) with s2|s2
    .rcases (le_or_gt z 2) with s3|s3
     .linarith only[h2,h3,h4,Qr,h24,h27,h35,an,t1,a3,a5,a8,s1,s3]
     .rcases (le_or_gt (r-w) (-65)) with s4|s4
      .linarith only[h3,h4,Qr,Vd,Pb,h26,h35,an,a5,s2,s3,s4]
      .rcases (le_or_gt q 7) with s5|s5
       .linarith only[h2,h3,h4,Qr,Vd,Pb,h26,h35,an,t1,a5,s3,s5]
       .rcases (le_or_gt (k+w) 192) with s6|s6
        .linarith only[h2,h3,Qr,Vd,W3,h26,h35,an,a5,s3,s4,s5,s6]
        .rcases (le_or_gt i 0) with s7|s7
         .rcases (le_or_gt (r-w) (-64)) with s8|s8
          .linarith only[h1,h3,Qr,Pb,s2,s6,s7,s8]
          .linarith only[h0,h2,Vd,W3,h26,t1,s3,s5,s8]
         .rcases (le_or_gt aa 0) with s8|s8
          .rcases (le_or_gt gg 1) with s9|s9
           .linarith only[h2,Vd,Wr,Pb,h25,h35,a6,s2,s6,s7,s8,s9]
           .linarith only[h2,h3,h4,Qr,YF,Wr,Pb,h24,h35,an,a5,s2,s9]
          .rcases (le_or_gt (k+w) 193) with s9|s9
           .linarith only[h2,Vd,W3,h26,h35,a5,s3,s4,s5,s7,s8,s9]
           .rcases (le_or_gt aa 1) with s10|s10
            .rcases (le_or_gt gg 1) with s11|s11
             .linarith only[h2,Vd,Wr,Pb,h25,h35,a6,s2,s7,s9,s10,s11]
             .linarith only[h2,h3,h4,Qr,YF,Wr,Pb,h24,h35,a5,s2,s8,s11]
            .rcases (le_or_gt (r-w) (-64)) with s11|s11
             .linarith only[h3,h4,Qr,Vd,Pb,h26,h35,a5,s2,s3,s10,s11]
             .linarith only[h2,Vd,W3,h26,t1,s3,s5,s7,s11]
    .rcases (le_or_gt gg 1) with s3|s3
     .linarith only[h2,h3,h4,Vd,W3,h25,h35,an,t1,a3,a5,a8,s2,s3]
     .linarith only[h2,h3,h4,Qr,Vd,h24,h35,an,t1,a3,a5,a8,s3]
theorem A8M.jJ {i b v k AE9 e w a c j G f t:ℤ} (d:A8M) {flat:Bool}
 (ok:d.eligible flat) (p:Bxs i b v k AE9 e w a c j G f)
 (h0:flat=true ->(a-w-AE9)%2=0/\ (AE9-f)%4=0/\ t=a%2)
 (h1:flat=false ->0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(AE9-f)/2-(AE9-f)/2%2<=t)):
 0<=d.val i b v k AE9 e w c j G f t (a/2):=by
 unfold eligible at ok
 cases flat
 .rw[if_neg (by decide)] at ok
  rcases ok.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  .simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.Bdl (h1 rfl)
  .simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.CEC (h1 rfl)
  .simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.Ckg (h1 rfl)
  .simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut3 (h1 rfl)
  .simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut4 (h1 rfl)
  .simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut5 (h1 rfl)
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez0 (h1 rfl)]
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez1 (h1 rfl)]
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.fst.1]
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.base.1,EP78x615.run p (h1 rfl)]
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.base.1,EP78x625.run p (h1 rfl)]
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.base.1,EP78x893.run p (h1 rfl)]
  .simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.base.1,EP78x894.run p (h1 rfl)]
 rw[if_pos rfl] at ok
 subst d
 simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
 linarith only[K3 (p.uCN5 (h0 rfl))]
theorem O0h {H i b v k r e w a c j G f t:ℤ} (hH:H=64\/H=128) (p:GSK H i b v k r e w a c j G f)
 (h:0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(r-f)/2-(r-f)/2%2<=t)):
 0<=2*i+r-G+f+t-2*(a/2):=by
 obtain ⟨B,_,O,F,C⟩:=p
 have ev:G%2=0:=by rcases hH with rfl|rfl<;>omega
 clear O
 rcases C with C|⟨_,_,_,C|C⟩
 .omega
 .omega
 .omega
theorem O0y {H i b v k r e w a c j G f t:ℤ} (hH:H=64\/H=128) (p:GSK H i b v k r e w a c j G f)
 (h:(a-w-r)%2=0/\ (r-f)%4=0/\ t=a%2):
 0<=4*i-4*b+k+r-w+c-2*t:=by
 obtain ⟨B,V,O,F,C⟩:=p
 rcases hH with rfl|rfl<;>rcases C with C|⟨_,_,_,C|C⟩<;>omega
def A8M.eligible76 (d:A8M) (_H:ℤ) (flat:Bool):Prop:=
 (flat=false ->0<=d.t)/\
 (if flat then d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩
  else d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩)
theorem A8M.point76 {H i b v k AE9 e w a c j G f t:ℤ} (d:A8M) {flat:Bool}
 (level:H=64 \/H=128) (ok:d.eligible76 H flat) (p:GSK H i b v k AE9 e w a c j G f)
 (h0:flat=true ->(a-w-AE9)%2=0/\ (AE9-f)%4=0/\ t=a%2)
 (h1:flat=false ->0<=t/\ t%2=0/\ a+G-w-f<=t+1/\ (G=0 \/(AE9-f)/2-(AE9-f)/2%2<=t)):
 0<=d.val i b v k AE9 e w c j G f t (a/2):=by
 have hd:=ok.2
 cases flat
 .change d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ at hd
  subst d
  simp only [val,zero_mul,add_zero]
  linarith only [O0h level p (h1 rfl)]
 .change d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ at hd
  subst d
  simp only [val,zero_mul,add_zero]
  linarith only [O0y level p (h0 rfl)]
theorem A8M.finish {AIv z k AS7 U y low i b v a j c f t jO D86:ℤ} (d:A8M)
 (hk:2*k=AS7) (hi:i<=low) (ha:2*a=jO) (ht:d.t*(2*t)<=d.t*D86)
 (h:0<=d.val i b v k U y (524288+z-AIv) c j (524288+z) f t a):
 0<=d.total AIv z AS7 U y low b v jO j c f D86:=by
 have ok:0<=200000000*low+2*d.b*b+2*d.v*v+d.k*AS7+2*d.r*U+2*d.e*y+2*d.w*(524288+z-AIv)+
  2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*D86+d.h*jO:=by
  rw[<-hk,<-ha]
  unfold val at h
  linarith only[h,ht,hi]
 unfold total
 exact_mod_cast ok
def Msl (AIv z AS7 U y low b v a AF7 f BSM lN g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:A8M,d.eligible flat ->
  0<=d.total AIv z AS7 U y low b v a j c f (if flat then 2*AF7 else lN-g+2*BSM-2*z-2)
def O5E (P:ℤ) (db dt back δ AIv z AS7 U y low b v a AF7 f BSM lN g:ℚ):Prop:=
 P=32 ->∃ j c:ℚ,MY.ACL P z y j c 0/\
  Msl AIv z AS7 U y low b v a AF7 f BSM lN g j c/\
  ∀ d:MY.Ka,MY.TE .even P d ->
   0<=d.total P db dt back δ AIv z AS7 U y low b v a j c 0 0
def LqY (P:ℤ) (AIv z AS7 U y low b v a AF7 f BSM lN g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:A8M,d.eligible76 P flat ->
  0<=d.total AIv z AS7 U y low b v a j c f (if flat then 2*AF7 else lN-g+2*BSM-2*z-2)
def O5F (P:ℤ) (db dt back δ AIv z AS7 U y low b v a AF7 f BSM lN g:ℚ):Prop:=
 (P=64 \/P=128) ->∃ j c:ℚ,MY.ACL P z y j c 0/\
  LqY P AIv z AS7 U y low b v a AF7 f BSM lN g j c/\
  ∀ d:MY.Ka,MY.TE .even P d ->
   0<=d.total P db dt back δ AIv z AS7 U y low b v a j c 0 0
def FXB (P:ℤ) (db dt back δ AIv z AS7 U y low b v a AF7 f BSM lN g:ℚ):Prop:=
 O5E P db dt back δ AIv z AS7 U y low b v a AF7 f BSM lN g/\
 O5F P db dt back δ AIv z AS7 U y low b v a AF7 f BSM lN g
theorem O0s (data:A.AFC B r) (input:AaX A r) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
 (DE3:E1y data 5) (dr:Ou (rho data)=0)
 (ON:Finset L)
 (sg:AAa (ext (KT (A.WT B))) ⊆ ON)
 (sr:AAa (ext R) ⊆ ON)
 (sk:AAa (ext A.AY2) ⊆ ON)
 (sd:AAa (ext (A.AZE B)) ⊆ ON)
 (sy:AAa (ext (A.AHp B)) ⊆ ON)
 (sv:uil D ⊆ ON)
 (sb:ui8 D ⊆ ON)
 (sf:AAa (ext A.Ow.next) ⊆ ON)
 (st:AAa (ur9 A) ⊆ ON)
 (Ay7:(∑x∈ON,ord x (ext (KT (D.gj 2))))=((D.gj 2).natDegree:ℤ))
 (Ar7:(∑x∈ON,ord x (ext (KT (D.gj 2)))%2)=
   ((uby.Px (D.gj 2)).natDegree:ℤ)):
 let AF7:ℤ:=(uby.Px (D.gj 2)).natDegree
 let y₀:=ACN (C A.eta) B.num B.den
 Msl (Mb R) B.den.natDegree (Mb (udG p q r))
  (Mb A.P+Mb B.next+(y₀.natDegree:ℤ):ℤ) y₀.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-AF7:ℤ) AF7
  (Mb A.Ow.next) A.Ow.den.natDegree (Mb A.P) (Mb B.next)
  (ucG.AM7 (A.WT B) y₀ ON) (∑ x∈ON,uf0 5 J x:ℤ):=by
 intro AF7 y₀
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let dd:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let f:=ext A.Ow.next
 let ADK:=ext (KT (D.gj 2))
 let flat:Bool:=decide (ur9 A=0)
 let wt (x:L):ℤ:=if flat then ord x ADK%2 else ord x (ur9 A)
 let tt:ℤ:=if flat then 2*AF7 else Mb A.P-Mb B.next+
   2*(A.Ow.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine ⟨flat,?_⟩
 intro d ok
 have ha:2*(∑x∈ON,ord x ADK/2)=((D.gj 2).natDegree:ℤ)-AF7:=by
  unfold AF7 ADK
  rw[<-Ay7,<-Ar7,Finset.mul_sum,<-Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈ON,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  .simp only[eq,ite_true,ADK,Ar7,AF7,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  unfold A8M.eligible at ok
  rw[if_neg eq] at ok
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (M8W data input J e lB Zm ON st nz) ok.1
 have jJ (x:L) (_:x∈ON):
  0<=d.val (oM D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 5 J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x ADK/2):=by
  obtain ⟨kind,AGx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.Kw input.ADn x AGx
  have pl:=R9Q data input J e Jn en lB Zm DE3 x AGx pr
  have K2:=M8V data input.qn J e lB Zm dr x pr
  let n:=data.pointNumbers x m
  change AIk kind n at pr
  refine d.jJ (t:=wt x) ok pl ?_ ?_
  .intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact ⟨(K2.1 nz).1,(K2.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain ⟨pos,ev,lb,cb⟩:=K2.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine ⟨pos,ev,lb,?_⟩
  by_cases EIw:n.Np=0
  .exact .inl EIw
  have pg:0<n.Np:=lt_of_le_of_ne pr.Awx (Ne.symm EIw)
  have cf:(2*n.Xq+n.RE-n.AVK)/2=n.ABa:=by
   have sf:=pr.Zd
   have de:=pr.AmH
   omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.ABa at cf
  rw[cf]
  exact cb pg
 have total:=Finset.sum_nonneg jJ
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:Mb f=Mb A.Ow.next:=uec _ _ A.Ow.next_ne
 have low:=umP D ON
 have valid:=d.finish (AIv:=Mb R) (z:=(B.den.natDegree:ℤ))
  (U:=Mb A.P+Mb B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈ON,uf0 5 J x)
  (j:=ucG.AM7 (A.WT B) y₀ ON) (f:=Mb A.Ow.next)
  hk low ha ht (by
   simp only[A8M.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA g ON sg,yA rv ON sr,yA k ON sk,
    yA dd ON sd,yA y ON sy,uo9 D input.Kw ON sv,
    urE D ON sb,yA f ON sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid
theorem O0t (data:A.AFC B r) (input:AaX A r)
 (j:ℕ) (ZU:5<=j) (level:((2^j:ℕ):ℤ)=64 \/((2^j:ℕ):ℤ)=128) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
 (DE3:E1y data j) (dr:Ou (rho data)=0)
 (ON:Finset L)
 (sg:AAa (ext (KT (A.WT B))) ⊆ ON)
 (sr:AAa (ext R) ⊆ ON)
 (sk:AAa (ext A.AY2) ⊆ ON)
 (sd:AAa (ext (A.AZE B)) ⊆ ON)
 (sy:AAa (ext (A.AHp B)) ⊆ ON)
 (sv:uil D ⊆ ON)
 (sb:ui8 D ⊆ ON)
 (sf:AAa (ext A.Ow.next) ⊆ ON)
 (st:AAa (ur9 A) ⊆ ON)
 (Ay7:(∑x∈ON,ord x (ext (KT (D.gj 2))))=((D.gj 2).natDegree:ℤ))
 (Ar7:(∑x∈ON,ord x (ext (KT (D.gj 2)))%2)=
   ((uby.Px (D.gj 2)).natDegree:ℤ)):
 let AF7:ℤ:=(uby.Px (D.gj 2)).natDegree
 let y₀:=ACN (C A.eta) B.num B.den
 LqY ((2^j:ℕ):ℤ) (Mb R) B.den.natDegree (Mb (udG p q r))
  (Mb A.P+Mb B.next+(y₀.natDegree:ℤ):ℤ) y₀.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-AF7:ℤ) AF7
  (Mb A.Ow.next) A.Ow.den.natDegree (Mb A.P) (Mb B.next)
  (ucG.AM7 (A.WT B) y₀ ON) (∑ x∈ON,uf0 j J x:ℤ):=by
 intro AF7 y₀
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let dd:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let f:=ext A.Ow.next
 let ADK:=ext (KT (D.gj 2))
 let flat:Bool:=decide (ur9 A=0)
 let wt (x:L):ℤ:=if flat then ord x ADK%2 else ord x (ur9 A)
 let tt:ℤ:=if flat then 2*AF7 else Mb A.P-Mb B.next+
   2*(A.Ow.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine ⟨flat,?_⟩
 intro d ok
 have h32:∃ J₁ AdM:K[X],A.WT B=J₁^(2^5)/\ B.den=AdM^(2^5):=by
   have hj:j-5+5=j:=by omega
   refine ⟨J^(2^(j-5)),e^(2^(j-5)),?_⟩
   rw [lB,Zm,<-pow_mul,<-pow_mul,<-pow_add,hj]
   exact ⟨rfl,rfl⟩
 obtain ⟨J₁,AdM,gPow32,dPow32⟩:=h32
 have ha:2*(∑x∈ON,ord x ADK/2)=((D.gj 2).natDegree:ℤ)-AF7:=by
  unfold AF7 ADK
  rw[<-Ay7,<-Ar7,Finset.mul_sum,<-Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈ON,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  .simp only[eq,ite_true,ADK,Ar7,AF7,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (M8W data input J₁ AdM gPow32 dPow32 ON st nz) (ok.1 (by simpa using eq))
 have jJ (x:L) (_:x∈ON):
  0<=d.val (oM D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 j J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x ADK/2):=by
  obtain ⟨kind,AGx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.Kw input.ADn x AGx
  have pl:=O5P data input j ZU J e Jn en lB Zm DE3 x AGx pr
  have K2:=M8V data input.qn J₁ AdM gPow32 dPow32 dr x pr
  let n:=data.pointNumbers x m
  change AIk kind n at pr
  refine d.point76 (t:=wt x) level ok pl ?_ ?_
  .intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact ⟨(K2.1 nz).1,(K2.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain ⟨pos,ev,lb,cb⟩:=K2.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine ⟨pos,ev,lb,?_⟩
  by_cases EIw:n.Np=0
  .exact .inl EIw
  have pg:0<n.Np:=lt_of_le_of_ne pr.Awx (Ne.symm EIw)
  have cf:(2*n.Xq+n.RE-n.AVK)/2=n.ABa:=by
   have sf:=pr.Zd
   have de:=pr.AmH
   omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.ABa at cf
  rw[cf]
  exact cb pg
 have total:=Finset.sum_nonneg jJ
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:Mb f=Mb A.Ow.next:=uec _ _ A.Ow.next_ne
 have low:=umP D ON
 have valid:=d.finish (AIv:=Mb R) (z:=(B.den.natDegree:ℤ))
  (U:=Mb A.P+Mb B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈ON,uf0 j J x)
  (j:=ucG.AM7 (A.WT B) y₀ ON) (f:=Mb A.Ow.next)
  hk low ha ht (by
   simp only[A8M.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA g ON sg,yA rv ON sr,yA k ON sk,
    yA dd ON sd,yA y ON sy,uo9 D input.Kw ON sv,
    urE D ON sb,yA f ON sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
theorem Rh3 {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (Aa9:ucG.FGJ H z y j) (extra:H=32->y=2048->z=0->j<=1800\/c<=0) (zn:0<=z) (mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y) (xx:4*x<=8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -H\/ALz.even=.even)
  (MO:CXC .even z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Ka),ubJ P H ->TE .even P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  ACL (min H 2048) z y j c x/\ CXC .even z y (8*(z:ℚ)+2*K-4*U-4*R) S/\
  ∀ d:Ka,TE .even (min H 2048) d ->
   0<=d.total (min H 2048) db dt back δ R z K U y low b v a j c x S:=by
 refine ⟨Ikn Aa9 extra zn mn cc xx dz dy dc dx,MO,?_⟩
 have OA:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 intro d eligible
 refine Jog hk hi hp ?_ OA d eligible (sum _ d OA eligible)
 exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
end ProximityPrize.SubmissionBinaryLower.ube.MY
