import ProximityPrize.SubmissionBinaryLower.LongRates78
import ProximityPrize.SubmissionBinaryLower.P8Pay74x0
import ProximityPrize.SubmissionBinaryLower.P8Small74
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.F3PayNo73
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
import ProximityPrize.SubmissionBinaryLower.TLocalF2Nosingle73
import ProximityPrize.SubmissionBinaryLower.PureAt72
import ProximityPrize.SubmissionBinaryLower.MarkAt71
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TU3lo70
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZHLast70
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TZ5Log67
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TU3hi70
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OF" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower
private abbrev KR:=Int.Internal.Linear.Expr.add
private abbrev _pb:=Int.Internal.Linear.Expr.num
private abbrev _pc:=Int.Internal.Linear.Expr.var
private abbrev Uy:=Int.Internal.Linear.Expr.mulL
private abbrev MS:=ugQ.Lh.le
private abbrev PY:=ugQ.Lh.alt
private abbrev MF:=@Lean.RArray.branch ugQ.Lh
private abbrev Ni:=@Lean.RArray.leaf ugQ.Lh
private abbrev MR:=_pb 0
private abbrev _kb:=_pc 0
private abbrev _kc:=MS MR _kb
private abbrev _kd:=Ni _kc
private abbrev _ke:=_pc 1
private abbrev _kf:=Uy (-1) _ke
private abbrev _kg:=KR _kb _kf
private abbrev _kh:=MS MR _kg
private abbrev _ki:=Ni _kh
private abbrev _kj:=MF 1 _kd _ki
private abbrev _kk:=Uy (-1) _kb
private abbrev _kl:=_pc 2
private abbrev _km:=Uy (-1) _kl
private abbrev _kn:=KR _kk _km
private abbrev _ko:=_pb (1)
private abbrev _kp:=KR _kn _ko
private abbrev _kq:=MS MR _kp
private abbrev _kr:=Ni _kq
private abbrev _ks:=_pc 5
private abbrev _kt:=MS MR _ks
private abbrev _ku:=Ni _kt
private abbrev _kv:=_pc 4
private abbrev _kw:=Uy (-1) _kv
private abbrev _kx:=KR _kw _ks
private abbrev _ky:=_pc 10
private abbrev _kz:=MS MR (KR _kx (Uy (2) _ky))
private abbrev _kA:=Uy (-1) _ks
private abbrev _kB:=KR _kv _kA
private abbrev _kC:=MS MR (KR _kB (Uy (-2) _ky))
private abbrev _kD:=MS MR _kv
private abbrev _kE:=Ni _kD
private abbrev _kF:=_pc 3
private abbrev _kG:=KR _kb _kF
private abbrev _kH:=MS MR _kG
private abbrev _kI:=Ni _kH
private abbrev _kJ:=Uy (3) _kb
private abbrev _kK:=KR _kJ _kf
private abbrev _kL:=Uy (-4) _kl
private abbrev _kM:=KR _kK _kL
private abbrev _kN:=Uy (2) _kF
private abbrev _kO:=KR _kM _kN
private abbrev _kP:=_pc 6
private abbrev _kQ:=Uy (-1) _kP
private abbrev _kR:=KR _kO _kQ
private abbrev _kS:=MS MR _kR
private abbrev _kT:=Ni _kS
private abbrev _kU:=_pc 8
private abbrev _kV:=MS MR _kU
private abbrev _kW:=Ni _kV
private abbrev _kX:=_pc 7
private abbrev _kY:=Uy (-1) _kX
private abbrev _kZ:=_pc 11
private abbrev D4l:=_pb (4)
private abbrev B5t:=KR (KR _kY (Uy (8) _kZ)) D4l
private abbrev Arz:=_pc 9
private abbrev GjN:=MS MR (KR Arz _ko)
private abbrev Bdb:=Uy (-1) _kU
private abbrev Adm:=_pc 12
private abbrev CX2:=Uy (2) _kP
private abbrev CkN:=Uy (-2) _kX
private abbrev CSY:=KR (KR _kF CX2) CkN
private abbrev I47:=MS MR (KR CSY Bdb)
private abbrev A6f:=KR (KR _kN _kw) CX2
private abbrev GjO:=PY I47 (MS MR A6f)
private abbrev Fw0:=Ni (MS MR _kX)
private abbrev CDp:=MS MR _kY
private abbrev Czb:=Ni CDp
private abbrev DRZ:=KR _kb _kv
private abbrev BE5:=KR DRZ _kQ
private abbrev DRa:=MS MR BE5
private abbrev A8Y:=Ni DRa
private abbrev HnD:=MF 15 Fw0 (MF 16 Czb A8Y)
private abbrev Dp9:=MS MR _km
private abbrev A9M:=_pb (-2)
private abbrev A46:=KR _kv A9M
private abbrev BMU:=MS MR A46
private abbrev FOB:=PY Dp9 BMU
private abbrev FOC:=Ni FOB
private abbrev Ewx:=KR _kF _kw
private abbrev FN8:=KR Ewx _kP
private abbrev CX1:=KR FN8 Arz
private abbrev AmN:=Uy (-1) _kF
private abbrev DGz:=KR AmN _kv
private abbrev DG0:=KR DGz _kQ
private abbrev D4k:=PY (MS MR CX1) (MS MR (KR DG0 Arz))
private abbrev EKq:=Uy (-20) _kb
private abbrev Fwv:=Uy (12) _ke
private abbrev FN9:=KR EKq Fwv
private abbrev HnB:=Uy (9) _kl
private abbrev HnC:=KR FN9 HnB
private abbrev EKr:=Uy (-4) _kF
private abbrev Aa3:=KR HnC EKr
private abbrev Fww:=Uy (-3) _kv
private abbrev GjM:=KR Aa3 Fww
private abbrev Fwx:=Uy (4) _kX
private abbrev DG1:=Uy (-4) Arz
private abbrev EKs:=Uy (-2) Adm
private abbrev AOO:=_pb (-1)
private abbrev A5m:=Uy (-1) _kZ
private abbrev EcA:=MS MR (KR A5m AOO)
private abbrev Fwy:=PY EcA (MS MR _kZ)
private abbrev Cza:=Uy (-1) Adm
private abbrev FOA:=KR Cza AOO
private abbrev Fwz:=MS MR FOA
private abbrev Ay2:=MS MR Adm
private abbrev CNd:=Uy (-1) _ky
private abbrev DqB:=MS MR _ke
private abbrev EKu:=Ni DqB
private abbrev Fw2:=MS MR _kl
private abbrev EKv:=Ni Fw2
private abbrev I5A:=KR _kA _ko
private abbrev I5B:=MS MR I5A
private abbrev Ewz:=Ni I5B
private abbrev HnK:=MS MR (KR _kx (Uy (2) Adm))
private abbrev HnL:=Ni (MS MR (KR _kB EKs))
private abbrev I5C:=MS MR Arz
private abbrev D4n:=Ni I5C
private abbrev A0R:=_pc 14
private abbrev Ew0:=Uy (-4) A0R
private abbrev HnM:=Ni (MS MR (KR _kX Ew0))
private abbrev HnN:=MS MR (KR _kY (Uy (4) A0R))
private abbrev Cdx:=_pc 13
private abbrev HnO:=KR (KR _kY (Uy (8) Cdx)) D4l
private abbrev I5D:=KR CX1 CNd
private abbrev FOD:=MS MR I5D
private abbrev Fw3:=Uy (-1) Arz
private abbrev I5E:=KR DG0 Fw3
private abbrev I5F:=KR I5E _ky
private abbrev Fw4:=MS MR I5F
private abbrev I5G:=KR _kZ _ko
private abbrev AFN:=MS MR I5G
private abbrev HnE:=KR _ky _kZ
private abbrev Aw8:=_pc 15
private abbrev DdA:=Uy (-2) Aw8
private abbrev Ewy:=Ni (MS MR (KR HnE DdA))
private abbrev D4m:=KR (KR CNd (Uy (2) Aw8)) _ko
private abbrev B5u:=_pc 16
private abbrev B92:=Uy (-2) B5u
private abbrev HnF:=Ni (MS MR (KR _kU B92))
private abbrev AVq:=Uy (2) B5u
private abbrev HnG:=MS MR (KR (KR Bdb AVq) _ko)
private abbrev B93:=_pb (-4)
private abbrev I48:=KR _kX B93
private abbrev DRb:=MS MR I48
private abbrev BsK:=Ni DRb
private abbrev GjP:=MS MR Fw3
private abbrev EcB:=Ni GjP
private abbrev HnH:=KR _km _ks
private abbrev I49:=MS MR HnH
private abbrev DqA:=Ni I49
private abbrev EKt:=Ni (MS MR (KR _kv _kY))
private abbrev Fw1:=KR _kv _kP
private abbrev HnI:=KR Fw1 CkN
private abbrev HnJ:=PY (MS MR HnI) (MS MR (KR DRZ CkN))
private abbrev GjQ:=KR _kw _kQ
private abbrev DRc:=Uy (2) _kX
private abbrev HnT:=KR GjQ DRc
private abbrev BLM:=KR HnT _kU
private abbrev Fw6:=MS MR BLM
private abbrev GjT:=KR HnI Bdb
private abbrev Fw7:=MS MR GjT
private abbrev DqC:=Uy (-4) _ks
private abbrev HnU:=KR (KR GjM DqC) _kP
private abbrev I5M:=KR (KR HnU Fwx) (Uy (-4) _kZ)
private abbrev Cd0:=KR (KR I5M (Uy (-8) Cdx)) B92
private abbrev HnV:=Ni (MS MR (KR Cd0 AOO))
private abbrev GjU:=MS MR _kk
private abbrev Fw8:=KR _kb AOO
private abbrev DdB:=MS MR Fw8
private abbrev Ew1:=PY GjU DdB
private abbrev Cd1:=Ni Ew1
private abbrev A8Z:=_pb (2)
private abbrev BLN:=_pb (-3)
private abbrev I5N:=KR Adm BLN
private abbrev HnW:=MS MR I5N
private abbrev HnX:=PY (MS MR (KR Cza A8Z)) HnW
private abbrev DdC:=MS MR _kA
private abbrev Ew2:=KR _ks AOO
private abbrev Ew3:=MS MR Ew2
private abbrev Bdc:=PY DdC Ew3
private abbrev EcD:=Uy (-1) B5u
private abbrev I5O:=KR EcD AOO
private abbrev GjR:=MS MR I5O
private abbrev CkO:=MS MR B5u
private abbrev A7X:=Uy (-1) Aw8
private abbrev HnP:=MS MR (KR Aw8 AOO)
private abbrev HnQ:=Ni (PY (MS MR A7X) HnP)
private abbrev I5H:=KR AmN A8Z
private abbrev FOE:=MS MR I5H
private abbrev Cdy:=KR _kF BLN
private abbrev Cdz:=MS MR Cdy
private abbrev Ar0:=PY FOE Cdz
private abbrev AuG:=KR A7X _ko
private abbrev I5I:=MS MR AuG
private abbrev I5J:=KR Aw8 A9M
private abbrev HnR:=MS MR I5J
private abbrev EcC:=PY I5I HnR
private abbrev BXe:=MS MR EcD
private abbrev BZF:=KR B5u AOO
private abbrev HnS:=MS MR BZF
private abbrev DG2:=PY BXe HnS
private abbrev I5K:=MS MR (KR Cza _ko)
private abbrev I5L:=KR Adm A9M
private abbrev B94:=MS MR I5L
private abbrev CSZ:=Ni (PY I5K B94)
private abbrev BD3:=Uy (-1) A0R
private abbrev Fw5:=KR A0R A9M
private abbrev GjS:=MS MR Fw5
private abbrev DdE:=PY (MS MR (KR BD3 _ko)) GjS
private abbrev A4Q:=Uy (-1) Cdx
private abbrev Bf5:=MS MR (KR Cdx AOO)
private abbrev FxA:=PY (MS MR A4Q) Bf5
private abbrev FxB:=MF 1 _kd (MF 2 _ki EKv)
private abbrev GjZ:=Uy (2) Cdx
private abbrev I5T:=KR (KR Bdb GjZ) _ko
private abbrev EKw:=Ni (MS MR I5T)
private abbrev Gja:=MS MR (KR (KR DRZ _kY) Arz)
private abbrev I5U:=KR A4Q AOO
private abbrev DRd:=MS MR I5U
private abbrev Gjb:=MS MR Cdx
private abbrev D4q:=Ni (PY DRd Gjb)
private abbrev CkP:=KR _kF A9M
private abbrev Hne:=MS MR CkP
private abbrev FxC:=PY (MS MR (KR AmN _ko)) Hne
private abbrev I5V:=KR _kl AOO
private abbrev Czc:=MS MR I5V
private abbrev Gjc:=Ni (PY Dp9 Czc)
private abbrev Hnf:=MF 2 _ki EKu
private abbrev FxD:=MF 1 _kd Hnf
private abbrev Ew4:=MF 4 EKv (MF 5 _kr _ku)
private abbrev Gjd:=MF 10 _kT _kW
private abbrev Hng:=KR _kb _kL
private abbrev Gje:=KR (KR Hng (Uy (2) _kv)) _kQ
private abbrev Ew5:=KR (Uy (5) _kb) (Uy (4) _kv)
private abbrev D4o:=Uy (-2) _ks
private abbrev GjV:=Uy (-5) _kP
private abbrev I5P:=KR (KR (KR Ew5 D4o) GjV) Fwx
private abbrev HnY:=Ni (MS MR (KR I5P A8Z))
private abbrev FOF:=MF 28 (Ni (MS MR Gje)) HnY
private abbrev I5Q:=KR _kU AOO
private abbrev EcE:=MS MR I5Q
private abbrev HnZ:=PY Dp9 EcE
private abbrev BkW:=Ni HnZ
private abbrev Hna:=KR A0R BLN
private abbrev DG3:=MS MR Hna
private abbrev BbT:=_pb (-8)
private abbrev CSa:=_pb (-5)
private abbrev I5R:=MS MR (KR A4Q _ko)
private abbrev I5S:=KR Cdx A9M
private abbrev FOG:=MS MR I5S
private abbrev GjW:=Ni (PY I5R FOG)
private abbrev D4p:=_pb (-7)
private abbrev CSb:=_pb (-6)
private abbrev Hnb:=MS MR (KR _kx (Uy (2) _kZ))
private abbrev Fw9:=MS MR (KR _kB (Uy (-2) _kZ))
private abbrev Hnc:=KR (KR _kY (Uy (8) Adm)) D4l
private abbrev DdD:=Uy (-2) _kP
private abbrev GjX:=MS MR _kQ
private abbrev GjY:=MS MR _kw
private abbrev Hnd:=Ni (MS MR (KR _kb _ky))
private abbrev EKx:=KR AmN AOO
private abbrev Ew7:=MS MR EKx
private abbrev I5Z:=KR _kF AOO
private abbrev FOL:=MS MR I5Z
private abbrev DRf:=KR _kP AOO
private abbrev FxE:=MS MR DRf
private abbrev DqF:=KR _kQ AOO
private abbrev FxF:=MS MR DqF
private abbrev A9N:=Uy (-1188) _kb
private abbrev D4u:=Uy (363) _ke
private abbrev I5a:=KR A9N D4u
private abbrev I5b:=Uy (897) _kl
private abbrev EcG:=KR I5a I5b
private abbrev Gji:=Uy (-334) _kF
private abbrev EcH:=KR EcG Gji
private abbrev Hnk:=Uy (-264) _kv
private abbrev Hnl:=KR EcH Hnk
private abbrev Hnm:=Uy (346) _kP
private abbrev Ew8:=Uy (82) _kX
private abbrev EKy:=Ni (MS MR (KR _kx GjZ))
private abbrev FxG:=MS MR (KR _kB (Uy (-2) Cdx))
private abbrev Hnn:=MS MR (KR _kX (Uy (-4) Aw8))
private abbrev FOM:=MS MR (KR _kY (Uy (4) Aw8))
private abbrev FxH:=KR (KR _kY (Uy (8) A0R)) D4l
private abbrev Ew9:=Ni (MS MR (KR HnE B92))
private abbrev Gjj:=MS MR (KR (KR CNd AVq) _ko)
private abbrev DRe:=_pc 17
private abbrev Hnh:=KR (KR Bdb (Uy (2) DRe)) _ko
private abbrev I5W:=KR Bdb _ko
private abbrev Gjf:=MS MR I5W
private abbrev FOH:=Ni (MS MR (KR _kb Adm))
private abbrev Hni:=KR _kw A8Z
private abbrev DqD:=MS MR Hni
private abbrev I5X:=KR _kU A9M
private abbrev FOI:=MS MR I5X
private abbrev I5Y:=PY DdC (PY FOI (PY DdB B94))
private abbrev Gjg:=Ni (PY CDp (PY DqD I5Y))
private abbrev Bva:=PY DdC (PY EcE (PY DdB HnW))
private abbrev BMV:=Ni (PY CDp (PY DqD Bva))
private abbrev FOJ:=KR _kU BLN
private abbrev D4r:=MS MR FOJ
private abbrev CHt:=PY DdB (PY Gjf (PY D4r B94))
private abbrev D4s:=KR Hnl (Uy (32) _ks)
private abbrev DqE:=KR (KR D4s Hnm) Ew8
private abbrev BE6:=KR (KR DqE (Uy (-82) _kZ)) (Uy (-126) Adm)
private abbrev FOK:=KR BE6 (Uy (-1736) A0R)
private abbrev CSc:=KR FOK (Uy (-176) DRe)
private abbrev Ew6:=Ni (MS MR (KR CSc AOO))
private abbrev EcF:=Uy (-1) DRe
private abbrev Hnj:=KR EcF AOO
private abbrev Gjh:=MS MR Hnj
private abbrev D4t:=MS MR DRe
private abbrev Hnp:=MS MR (KR _kP CSa)
private abbrev FxL:=PY (MS MR (KR _kQ D4l)) Hnp
private abbrev Hnq:=MS MR (KR B5u A9M)
private abbrev DG5:=PY (MS MR (KR EcD _ko)) Hnq
private abbrev CX3:=KR Cdx BLN
private abbrev CX4:=MS MR CX3
private abbrev C8T:=PY (MS MR (KR A4Q A8Z)) CX4
private abbrev DG6:=MS MR (KR _kQ (_pb (5)))
private abbrev CkQ:=PY DG6 (MS MR (KR _kP CSb))
private abbrev CX5:=MS MR EcF
private abbrev B5v:=KR DRe AOO
private abbrev Byn:=MS MR B5v
private abbrev Hnr:=MS MR (KR AmN (_pb (3)))
private abbrev I5d:=KR _kF B93
private abbrev FxM:=MS MR I5d
private abbrev I5e:=MS MR (KR _kQ (_pb (7)))
private abbrev Hns:=PY I5e (MS MR (KR _kP BbT))
private abbrev EK2:=Uy (-2) DRe
private abbrev Hnt:=Ni (MS MR (KR _kU EK2))
private abbrev FxN:=MS MR Bdb
private abbrev Hnu:=MS MR BD3
private abbrev FxO:=KR A0R AOO
private abbrev Cze:=MS MR FxO
private abbrev FxP:=MS MR (KR Aw8 BLN)
private abbrev CkR:=MF 1 _ki EKu
private abbrev CDq:=Uy (-2) A0R
private abbrev Hno:=KR _kB CDq
private abbrev FxI:=MS MR Hno
private abbrev DdF:=Ni FxI
private abbrev BCw:=Uy 2 A0R
private abbrev BbU:=KR _kx BCw
private abbrev EKz:=MS MR BbU
private abbrev Czd:=Ni EKz
private abbrev DRg:=Uy 3 _kb
private abbrev ExA:=KR DRg _kf
private abbrev DqG:=KR ExA _kL
private abbrev CrS:=Uy 2 _kF
private abbrev D4v:=KR DqG CrS
private abbrev ExB:=KR D4v _kQ
private abbrev DqH:=MS MR ExB
private abbrev Bf6:=Ni DqH
private abbrev FON:=MF 7 Czd (MF 8 Bf6 _kW)
private abbrev BB5:=_pb 1
private abbrev FxJ:=MS MR (KR Adm BB5)
private abbrev Gjk:=Uy 2 B5u
private abbrev EK0:=KR _kY Gjk
private abbrev EK1:=KR EK0 BB5
private abbrev I5c:=MS MR EK1
private abbrev DRh:=Ni I5c
private abbrev DG4:=Uy 2 _kP
private abbrev BpZ:=Uy (-8) _kX
private abbrev FxK:=MS MR (KR (KR CrS _kw) DG4)
private abbrev Gjm:=Uy (-11) _kb
private abbrev FOO:=Uy 2 _ke
private abbrev Hny:=KR Gjm FOO
private abbrev EcL:=Uy 4 _kl
private abbrev I5j:=KR Hny EcL
private abbrev FOP:=Uy (-5) _kF
private abbrev I5k:=KR I5j FOP
private abbrev ExE:=Uy (-4) _kv
private abbrev Hnz:=KR I5k ExE
private abbrev Hn0:=Uy 20 _kX
private abbrev D4w:=Uy (-5) Adm
private abbrev D4x:=Uy (-8) B5u
private abbrev EcM:=Ni (PY CkO GjR)
private abbrev FOQ:=PY Czc Dp9
private abbrev DqJ:=Ni FOQ
private abbrev DRj:=PY Cze Hnu
private abbrev Czf:=Ni DRj
private abbrev Hn1:=KR DG0 DG1
private abbrev I5l:=KR Hn1 _ky
private abbrev Gjn:=MS MR I5l
private abbrev D4y:=Ni Gjn
private abbrev D4z:=Uy 4 Arz
private abbrev FxS:=KR FN8 D4z
private abbrev FxT:=KR FxS CNd
private abbrev ExF:=MS MR FxT
private abbrev DqK:=Ni ExF
private abbrev Hnv:=KR (KR _ky Adm) DdA
private abbrev FxQ:=Ni (MS MR Hnv)
private abbrev EK3:=Uy 2 Aw8
private abbrev EcI:=KR CNd EK3
private abbrev I5f:=KR EcI BB5
private abbrev EK4:=MS MR I5f
private abbrev I5g:=KR _kX AOO
private abbrev EcJ:=MS MR I5g
private abbrev Byo:=Ni EcJ
private abbrev CkS:=Uy (-4) _kX
private abbrev B2A:=KR _kv CkS
private abbrev DRi:=KR Fw1 BpZ
private abbrev DqI:=KR Hnz (Uy (-3) _ks)
private abbrev I5h:=KR (KR DqI _kP) Hn0
private abbrev Gjl:=KR (KR I5h D4w) D4x
private abbrev EK5:=MS MR (KR Gjl AOO)
private abbrev CDr:=_pb 3
private abbrev Hnw:=PY (MS MR (KR _kP B93)) (MS MR (KR _kQ CDr))
private abbrev ExC:=KR _kX A9M
private abbrev Hnx:=MS MR ExC
private abbrev I5i:=KR _kY BB5
private abbrev FxR:=MS MR I5i
private abbrev ExD:=PY Hnx FxR
private abbrev EcK:=Ni ExD
private abbrev Bh4:=_pb 4
private abbrev BZG:=_pb 2
private abbrev I5q:=KR AmN BZG
private abbrev I5r:=MS MR I5q
private abbrev FOS:=PY Cdz I5r
private abbrev CHu:=Ni FOS
private abbrev ExK:=PY Ay2 Fwz
private abbrev BPT:=PY (MS MR (KR _kv CSa)) (MS MR (KR _kw Bh4))
private abbrev I5s:=PY DdB GjU
private abbrev EK6:=Ni I5s
private abbrev Fxa:=KR _kn BB5
private abbrev I5t:=MS MR Fxa
private abbrev FOT:=Ni I5t
private abbrev Byp:=KR _kA BB5
private abbrev Hn8:=MS MR Byp
private abbrev D42:=Ni Hn8
private abbrev Fxb:=KR DRi Bdb
private abbrev Bvb:=Uy 8 _kX
private abbrev CNe:=KR GjQ Bvb
private abbrev Fxc:=MS MR (KR CNe _kU)
private abbrev CkT:=Uy 2 _kv
private abbrev I5u:=KR (KR Hng CkT) _kQ
private abbrev Fxd:=Ni (MS MR I5u)
private abbrev EK7:=Uy 4 _kv
private abbrev Hn9:=KR (Uy 5 _kb) EK7
private abbrev Bdd:=KR (KR Hn9 D4o) GjV
private abbrev Gjp:=Uy 16 _kX
private abbrev HoA:=MS MR (KR (KR Bdd Gjp) BZG)
private abbrev I5m:=MS MR (KR BD3 BB5)
private abbrev EcN:=Ni (PY GjS I5m)
private abbrev Hn2:=MS MR (KR AmN BB5)
private abbrev FxU:=Ni (PY Hne Hn2)
private abbrev ExG:=KR _kv BLN
private abbrev ExH:=MS MR ExG
private abbrev FxV:=KR _kw BZG
private abbrev ExI:=MS MR FxV
private abbrev Hn3:=PY FxP (MS MR (KR A7X BZG))
private abbrev FOR:=PY Ew3 DdC
private abbrev D40:=Ni FOR
private abbrev FxW:=Ni (PY HnS BXe)
private abbrev Hn4:=PY HnR (MS MR (KR A7X BB5))
private abbrev I5n:=KR AmN CDr
private abbrev Hn5:=MS MR I5n
private abbrev D41:=PY FxM Hn5
private abbrev FxX:=KR _kF A7X
private abbrev Hn6:=MS MR (KR FxX AOO)
private abbrev FxY:=KR AmN Aw8
private abbrev Gjo:=PY Hn6 (MS MR FxY)
private abbrev I5o:=KR Bdb BB5
private abbrev FxZ:=MS MR I5o
private abbrev Hn7:=MS MR (KR BD3 BZG)
private abbrev ExJ:=Ni (PY DG3 Hn7)
private abbrev DRk:=Uy 2 DRe
private abbrev I5p:=KR Bdb DRk
private abbrev Gjr:=KR I5p BB5
private abbrev Fxj:=MS MR Gjr
private abbrev I5w:=KR _kb Cdx
private abbrev I5x:=MS MR I5w
private abbrev DG8:=Ni I5x
private abbrev BB6:=PY FOL (PY FxF (PY FxE FOG))
private abbrev EK8:=PY DdB (PY DdC (PY ExH BB6))
private abbrev AhY:=_pc 18
private abbrev D44:=MS MR (KR AhY BZG)
private abbrev Fxk:=KR _ks CNd
private abbrev BbV:=_pc 19
private abbrev Gjs:=Uy (-4) BbV
private abbrev Gjt:=MS MR (KR (KR Fxk AhY) Gjs)
private abbrev CSd:=KR (KR _kA _ky) (Uy 4 BbV)
private abbrev HoH:=Ni (MS MR (KR CSd CDr))
private abbrev I5y:=Uy (-16) _kb
private abbrev HoI:=KR I5y (Uy 3 _ke)
private abbrev Fxl:=Uy 12 _kl
private abbrev EK9:=KR HoI Fxl
private abbrev FOV:=KR EK9 EKr
private abbrev ELA:=Uy (-5) _kv
private abbrev ExL:=KR FOV ELA
private abbrev FOW:=Uy 4 _kP
private abbrev ExM:=Uy (-16) B5u
private abbrev A7Y:=Uy (-2) AhY
private abbrev EcQ:=PY D4t Gjh
private abbrev HoB:=MS MR A0R
private abbrev HoC:=KR BD3 AOO
private abbrev Fxe:=MS MR HoC
private abbrev EcO:=PY HoB Fxe
private abbrev DRl:=PY (MS MR _kP) FxF
private abbrev FOU:=PY (MS MR (KR _kv AOO)) GjY
private abbrev BPU:=Uy (-1) AhY
private abbrev B5w:=PY (MS MR (KR AhY BB5)) (MS MR (KR BPU A9M))
private abbrev CNf:=Uy (-1) BbV
private abbrev Fxf:=PY (MS MR _kF) Ew7
private abbrev Fxg:=KR _km AOO
private abbrev Fxh:=MS MR Fxg
private abbrev D43:=PY Fw2 Fxh
private abbrev DqL:=Ni D43
private abbrev DG7:=PY FOL (MS MR AmN)
private abbrev Bde:=Ni (PY FxE GjX)
private abbrev Bvc:=KR _kF _kQ
private abbrev CrT:=KR AmN _kP
private abbrev HoD:=MS MR (KR Ewx AOO)
private abbrev Gjq:=PY HoD (MS MR DGz)
private abbrev EcP:=Uy 2 _kb
private abbrev Fxi:=KR (KR (KR EcP _kv) _kA) DdD
private abbrev I5v:=KR (Uy 10 _kb) (Uy 8 _kv)
private abbrev HoE:=KR (KR I5v DqC) (Uy (-10) _kP)
private abbrev HoF:=PY DdB (PY D4r (PY FxZ FOG))
private abbrev HoG:=PY ExI (PY FOI (PY DdB FOG))
private abbrev D47:=Uy 2 _ks
private abbrev I50:=KR (KR ExL D47) FOW
private abbrev I51:=KR (KR I50 Bvb) A4Q
private abbrev I52:=KR (KR I51 ExM) EK2
private abbrev I53:=KR (KR I52 A7Y) AOO
private abbrev Gjx:=Ni (MS MR I53)
private abbrev Gjy:=MS MR (KR _kF CSa)
private abbrev Gjz:=MS MR (KR AmN Bh4)
private abbrev HoN:=PY D4r (MS MR (KR Bdb BZG))
private abbrev FOZ:=PY ExI (PY EcE (PY DdB CX4))
private abbrev Gj0:=MS MR (KR _kX BLN)
private abbrev Gj1:=MS MR (KR _kY BZG)
private abbrev DqM:=_pb (-9)
private abbrev Gj2:=KR (KR (Uy (-8) _kb) FOO) (Uy 6 _kl)
private abbrev DRn:=Uy (-2) _kF
private abbrev DqN:=Uy 4 _kX
private abbrev I54:=KR (Uy 8 _kb) (Uy (-2) _ke)
private abbrev Fxn:=KR (KR I54 (Uy (-6) _kl)) CrS
private abbrev Fxo:=Uy (-2) _kb
private abbrev CrU:=Uy (-2) _kv
private abbrev Fxp:=Uy (-16) _kX
private abbrev ExR:=Uy 4 A0R
private abbrev HoO:=MS MR (KR AmN (_pb 7))
private abbrev DdG:=Uy (-2) _kl
private abbrev ELD:=KR _kb DdG
private abbrev ELE:=KR ELD _kv
private abbrev HoJ:=Uy 2 _kl
private abbrev EcR:=KR _kk HoJ
private abbrev ELB:=KR EcR _kw
private abbrev EcS:=KR EcP DdG
private abbrev D45:=KR EcS _kF
private abbrev Fxm:=KR Fxo HoJ
private abbrev FOX:=KR Fxm AmN
private abbrev DRm:=_pb 5
private abbrev ExN:=MS MR (KR (KR CrS _kQ) AOO)
private abbrev HoK:=PY (MS MR (KR DRn _kP)) ExN
private abbrev I5z:=MS MR (KR (KR _kP DdA) AOO)
private abbrev HoL:=PY I5z (MS MR (KR _kQ EK3))
private abbrev ExO:=Uy (-3) _kX
private abbrev Bf7:=Uy 3 _kX
private abbrev Bm8:=MF 1 _kd (MF 2 EKu FOT)
private abbrev Gju:=KR (KR DG0 (Uy (-8) Arz)) _ky
private abbrev Gjv:=KR (KR FN8 (Uy 8 Arz)) CNd
private abbrev FOY:=KR _kQ AhY
private abbrev D46:=_pc 22
private abbrev ELC:=MS MR (KR FOY (Uy (-2) D46))
private abbrev EcT:=KR (KR _kP A4Q) (Uy 2 D46)
private abbrev Gjw:=Ni (MS MR (KR EcT BB5))
private abbrev ExP:=Uy (-29) _kb
private abbrev ExQ:=Uy 27 _kl
private abbrev C8U:=KR ExP ExQ
private abbrev HoM:=Uy (-9) _kF
private abbrev C8V:=KR C8U HoM
private abbrev HoR:=Uy (-13) _kv
private abbrev I55:=KR C8V HoR
private abbrev HoS:=KR I55 (Uy 6 _ks)
private abbrev I56:=KR HoS (Uy 5 _kP)
private abbrev HoT:=Uy 72 _kX
private abbrev I57:=KR I56 HoT
private abbrev DqO:=Uy (-9) Adm
private abbrev I58:=KR I57 DqO
private abbrev I59:=KR I58 ExM
private abbrev I6A:=KR I59 BPU
private abbrev I6B:=KR I6A AOO
private abbrev EcU:=MS MR I6B
private abbrev Fxt:=Uy (-1) D46
private abbrev FOe:=PY (MS MR D46) (MS MR (KR Fxt AOO))
private abbrev HoU:=PY (MS MR (KR AhY AOO)) (MS MR BPU)
private abbrev ELH:=KR _kv BpZ
private abbrev HoV:=MS MR (KR (KR A4Q AhY) BB5)
private abbrev B5x:=_pc 23
private abbrev FOf:=MS MR (KR _kw DRm)
private abbrev EcV:=MS MR (KR _kP (_pb (-12)))
private abbrev Gj5:=MS MR (KR _kQ (_pb 11))
private abbrev Gj6:=MS MR (KR AmN (_pb 6))
private abbrev Fxu:=Uy 8 A0R
private abbrev Gj7:=KR (KR (KR EcP CrU) _kQ) Fxu
private abbrev Fxv:=Uy (-8) A0R
private abbrev Gj3:=KR (KR (KR Fxo CkT) _kP) Fxv
private abbrev HoP:=KR (Uy (-9) _kb) (Uy 9 _kl)
private abbrev D48:=Uy (-3) _kF
private abbrev Fxq:=Uy (-3) Adm
private abbrev HoQ:=KR (Uy 9 _kb) (Uy (-9) _kl)
private abbrev FOa:=Uy 3 _kF
private abbrev ELF:=Uy 3 Adm
private abbrev FOb:=KR _kP BPU
private abbrev Fxr:=Uy 3 A0R
private abbrev Fxs:=Uy (-3) A0R
private abbrev FOc:=Uy (-3) Aw8
private abbrev FOd:=Uy 3 Aw8
private abbrev CrV:=Uy (-1) B5x
private abbrev ELG:=KR (KR AmN BpZ) BCw
private abbrev Gj4:=KR (KR _kF Bvb) CDq
end
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def O5 (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0x2044508140f8c1e18346058409080f10141020a0310030804
private def kY:=0x804420426040203e103a683618349030402e4022401c101a100cc0021800
private def iZ:=0x1411a0221042207820e9c19202e4058808900e081a50208022c033802
private def oJ:=0x2090a1188213040207c20e8c1948301048808040f081a102820330014000
private def rZ:=0x80950121820103e1074a0db4194830405ca0a1011201c103420330014000
private def jY:=0x208480f041d0834206420c0416202010344040c045002
private def oK:=0x9044283e08382832302c2814480e380c
private def tY:=0x40522028681298080083c141a120c0405c282a1012080781038681a30080e028c0044000
private def yG:=0x81490252040107820c841808284044207040d10122020a02a8012000
private def yH:=0x1842c10083620c902c205180e2022806
private def qY:=0x1600e1b2036d900d0008321f80c03f02e25c0b02902a702098290221ac078d900c2d600887800
private def zI:=0xb0038d900680040c87a81807e02e2170581480a9b98130520222b403c00e048d9004167802
private def _hc:=0x30c0e858038d900d0008320fc0b82902a3120982902212e0783f012186030778081da00848800
private def yF:=0x58038d900d0008320fc0b8c302c0a40a84a0260a4088ad01e0fc048d90081ea01876802
private def _he:=0xdd8139b804c00a120500424ec100d9034c0e0b1bb026334089bb02087a071bb0169fc04939806432009d5800
private def _hf:=0x5204e5804c00848d48423f040a20380b034c48302902e5982c290242901e6c81c3f012768023d800
private def _hg:=0x8e4058ae80560050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d400255a000
private def _hh:=0xcec0580050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d400255a000
private def _hi:=0xb305e5805c008483f0461004284032c782c290226c81cad012f38060880242800
private def _hj:=0x520b8dc05a008241f811a0a084438367281852e0a887050520226c80e29c049880049f800
private def _hk:=0x5705e2c02e0021207e08cee04220c194820c085054290223640e0a00491b004c7800
private def _hl:=0xa920585df05e2d805c004848237046df2842020036fc483009882a0200281710223d081c2a481a66180288b800
private def _hm:=0x2b41694e0a108062004241d0118580843f040e041f10e0b058050290223640e2100416b0055d800
private def _hn:=0x358178a40a852058d90310021219208c3f0401601b0a40b858050290241480f1b207029034aa0126c80839e0181700409800
private def _ho:=0x34305e9aa0582d806200284821e04613b0408c283e0dc03604082a0dc0280cd02221e81c26a81a16c01038b80244e800
private def _hp:=0x7541797d8642901533b062058128010480521187e04010e0d85202e1600a052024148078d901c5a20499d81088401802802
private def _hq:=0x55056008482c0463f040598361a8304382c2c028290226c81c538122a8105800862002b5000
private def _hr:=0x5705e5805c008483f046ee03e41832328304282a290226c81c280128d802c7800
private def _hs:=0x5b050200625b84a008483f0402c036a00328b82c2c028290226c81c81012100104380634802
private def _ht:=0x8106029c14137062a4a128008480fc1002c0360520c88b8300b00a0290221b20709b8104d4020b5802
private def _hu:=0x15d0c1d884a00c242f41010806d7483235c1826e0a9080507b022a2c0e3ea049d801126002
private def _hv:=0x360056ff60583f40600670500018480bd04008403607802a08402807b02214581c3fd81a0c70121b000e225808159802
private def _hw:=0x2091050443f0213760d855068e50306e0161600a0a4044d901c2c00a29c049880050d800
private def _hx:=0x574178018482f4113a603c2100d9748321ae0c09b82a2100a07b0225160704c01275200b06800
private def _hy:=0xcec0bc0080481f80224a980f058006c6240320b7018026e0a858005029002236400e07f40492b6004fbb000
private def _hz:=0x105e10b90160828083410544068408080a
private def _hA:=0x1660c05805e840280021207e08c4382c148111b20715a024840103a0053ce0181100442800
private def _hB:=0x3430601b805e58a05804004a00284813b0467d88400ad0388c28300cd02221e81c16281a02000e38b8024ad800
private def _hC:=0x2d82a148162c00a05b84c004240fc0f8580682c02a148111b20702903481012580082800288700c34802
private def _hD:=0x9050284008382832302c480e380c28082806
private def _hE:=0x204188a7054148161600500021227e0460fc0f82c0342800c02c02a0a40886c81c052068b0010482020b5802
private def _hF:=0x306820d883240b0814603980c2022806
private def _hG:=0x7d4151c302c0220640030902f410ade02002903816c06c2100d04201507b02228b03838606934c04220802
private def _hH:=0xd901b20406e224130aa04a0021203f03e0b60d82c0340b00a829022204068538121540404500a10e01862002
private def _hI:=0x1e8401b1458037001204803fa08c20e410046e01f021e838080d06c08240c831801505c402214580342ef80486e40010b0b000
private def _hJ:=0x51601b80240901fd04641c82023700f843d07040683610481918c00a8b88044f4201c28b00c2ef8049b90004b0b000
private def _hK:=0x55383cd1b231a004ad87a18f6f6c4743fd53791677519b4243c792d87e2520d85af8791d6d06c051677521b8103a4480cd8
private def _hL:=0x47bf88a5df42dc95c9ef8581422c6cfbf88a5b734365f51b46cb56bad9f7f114b6ce0cb30436c4a3b6859f2504a70070d8d0d97da6c129c01c36d5383ce9b1588f692d8
private def _hM:=0x560508b1b094e00e2d916e4ae4f7c3fd0d97d46d1b2d5aeb6d1677589b0f7f114adad0d97e96c94e86cbed3715383ce9b1588f692d8
private def _hN:=0x12868490241c9114115c38b1a000
private def _hO:=0xaa7079d36269fb221b0c733770d81e863db6c0c68012b6090f1df5b5e863dabb222ceea4367d0c7b5715fd0c7b5751d0ff64dcf431ed5c9b2d5ac3644878ef9b23a44808d8
private def _hP:=0x22627cd38f87fcf33d6c3e0805eb6cff9e679b6d4dea3380d873673546c0ae0a9363e4ff9e679b15cff9e679b334fd8f8dcc1966086c2627cd2b7337f983db02bf53450f8
private def _hQ:=0x3ec23044db7fcf32d6c3f25380386c15890f1f536243c790db05ae2962d93fe79966c3f3fe79966d1ff3ccb36626d09e1b04a70070db2dc95c96cffcf333b6921e3c9db13fbf66cd8
private def _hR:=0x31677522da31a004b6c3f0b21615ce6cb9c029fb637b212095361a628c5764e2f2e0d81e863db6c9ff3ccf3691677531b0ffc4aacd8
private def _hS:=0xc2c2b9db71cd9cd51b01890f1de6da42c2b9d6f09028fdb610b0ae75b4858573ad854e0f426c460f0b6b606340095b231a004ad8365ab586c0f431edb7090f1df5b0bd01f0ed8
private def _hT:=0x89028fdb61fc7c4e5b225386c3afc7d978fb6c366399baeb6a5386c39b0fe5386c39b529c361cd81d9acb817c09d207cd3e1f65e3edb6989f34ad920af4ab47c48147eae58e66ee1b1ea89fa2d8
private def _hU:=0x6b946399b099def1ad931a004b6c8a2cbefb668b2fbd76191677522d9a2cbef5c57a2cbef5caa707a13628242ce1b66cb56b0d81e863db6d133bde33652ad0d11b109f169cd8
private def _hV:=0x154e0f3a6c63dee743610b0ad75b831a004ad972dcda86f0fd0c7bd70fc6eac825b68b3ba90d8f431ed5d7a18f6ae485856b9b23a44808d8
private def _hW:=0x3b2d5ac6d8af782396ca2ceea6b686340095b11677522de21615b36c00d96ad61b27eeccb0d994c88d56c921e3ca36090f1e51b28b3ba90def431ed5dabde08e364cdfe609b0a143b0ed8
private def _hX:=0x13d0c7bf6d7a18e8ae86340095b3e86398be0fa18f7ae1902355727a18f70d8ae8b3ba90d8f431ed5c890f1e036c85856b9b07d07366d8
private def _hY:=0x8f431feb6240a3f57631a004ad81e863df6f63400f2e0c5b63a0b82db1d05cfa18f7ae0b7257c9b07a18f70db365ab586c7a18f6af44878ef9b05e80f86d8
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(LF (_a (_s (_m 4 Xw) (_m 3 QN)) OX) (_s (_m 2 Qh) Os))
private abbrev _q1:=(LF (_s OK OB) (_m 2 AKP))
private abbrev _q2:=(LF (_m 2 AKP) (_s OK OB))
private abbrev _q3:=(LF QX (_a (_m 2 ADV) (_n 1)))
private abbrev _q4:=(LF SQ (_a (_m 8 lA) (_n 4)))
private abbrev _q5:=(OM (LF (_s (_a QX (_m 2 SQ)) (_m 2 Os)) Qh) (LF (_s OK (_m 2 Os)) (_m 2 Qh)))
private abbrev _q6:=(LF (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 QN)) (_m 30548997 OX)) (_m (-149454771) Xw)) (_m 72998221 Qh)) (_m 54000008 OK)) (_m 18998218 OB)) (_m (-16003566) Os)) (_m (-72998215) SQ)) (_m 13008915 (_m 2 ADV))) (_m 72998217 Xr)) (_m 16003566 (_m 8 lA))) (_m 45016047 OB)) (_n 0))
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
namespace FP2x940
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 11 (MF 5 (MF 2 _kj (MF 3 _kr (MF 4 _ku (Ni _kz)))) (MF 8 (MF 6 (Ni _kC) (MF 7 _kE _kI)) (MF 9 _kT (MF 10 _kW (Ni (MS MR B5t)))))) (MF 17 (MF 14 (MF 12 (Ni GjN) (MF 13 (Ni (MS MR (KR (KR Bdb (Uy (2) Adm)) _ko))) (Ni GjO))) HnD) (MF 20 (MF 18 FOC (MF 19 (Ni D4k) (Ni (MS MR (KR (KR (KR (KR (KR (KR (KR GjM _kA) _kP) Fwx) DG1) (Uy (-8) _kZ)) EKs) AOO))))) (MF 21 (Ni Fwy) (MF 22 (Ni (PY Fwz Ay2)) (Ni (PY (MS MR CNd) (MS MR (KR _ky AOO)))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 20 (.sum 15 3 0x100a040e0814) (.step 21 (.sum 13 3 0x40a9030812) (.step 18 (.step 17 (.sum 15 11 0x40aa014082640492089410201e2018201b0011800) (.sum 16 12 0x302ac028182610245822601e5016281018063804f802a800)) (.step 13 (.step 22 (.sum 18 13 0x802c200aa002810099002414070a81a2a04890100e03840089c008a800) (.sum 17 14 0x1e058502aa0140a099003c101a500b040489020780a5003120133004f800)) (.step 17 (.sum 16 12 0x302ac028182660243822601e381a2810200c1806f8027000) (.sum 16 12 0x302ac028182660242022601e381a281018063804f802a800))))))
  h (by decide+kernel)
end FP2x940
namespace FP2x941
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 20 (MF 10 (MF 5 (MF 2 _kj (MF 3 EKu (MF 4 EKv _ku))) (MF 7 (MF 6 Ewz (Ni HnK)) (MF 8 HnL (MF 9 _kT _kW)))) (MF 15 (MF 12 (MF 11 D4n HnM) (MF 13 (Ni HnN) (MF 14 (Ni (MS MR HnO)) (Ni FOD)))) (MF 17 (MF 16 (Ni Fw4) (Ni AFN)) (MF 18 Ewy (MF 19 (Ni (MS MR D4m)) HnF))))) (MF 30 (MF 25 (MF 22 (MF 21 (Ni HnG) (Ni GjO)) (MF 23 BsK (MF 24 EcB DqA))) (MF 27 (MF 26 EKt (Ni HnJ)) (MF 28 (Ni (PY DRa Fw6)) (MF 29 (Ni (PY DRa Fw7)) HnV)))) (MF 35 (MF 32 (MF 31 Cd1 (Ni HnX)) (MF 33 (Ni Bdc) (MF 34 (Ni (PY GjR CkO)) HnQ))) (MF 38 (MF 36 (Ni Ar0) (MF 37 (Ni EcC) (Ni DG2))) (MF 39 CSZ (MF 40 (Ni DdE) (Ni FxA)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 21 (.step 26 (.step 30 (.step 31 (.step 32 (.step 33 (.sum 13 3 0x4109050812) (.step 34 (.sum 15 13 oU) (.step 27 (.sum 16 15 kY) (.step 35 (.sum 15 15 iZ) (.step 36 (.sum 15 16 oJ) (.step 37 (.sum 15 16 rZ) (.sum 17 15 0x1012820902846101d1a0c90060082e041602088f040081c100d0a042b004b000))))))) (.step 38 (.sum 13 5 0x104c41920b101880a) (.step 39 (.sum 15 15 0x81390262840107420d041808284040206840c08122020403a8012000) (.sum 14 6 0x813903e20c8816203080a)))) (.step 39 (.sum 17 15 0x58139e07c283a2418040a85050a020140d16060702448103c07340233004b000) (.step 40 (.sum 15 4 0x80a0813840d0816) (.sum 15 12 0x80a020e841a1032106020a10100812202060228012000)))) (.step 33 (.sum 13 3 0x4109050812) (.sum 15 12 jY))) (.sum 17 13 0x283a3c1a120c13058102a1414280805034381224081602330043800)) (.step 26 (.step 30 (.step 33 (.sum 13 3 0x4109050812) (.step 31 (.step 32 (.step 34 (.sum 15 13 oU) (.step 28 (.sum 16 15 (KB kY 145 0x2001203f003e00000007)) (.step 27 (.sum 16 15 (KB kY 178 0x1000901f801f)) (.step 35 (.sum 15 15 iZ) (.step 36 (.sum 15 16 (KB oJ 167 0x200240fc01f)) (.step 37 (.sum 15 16 rZ) (.sum 15 13 0x204a107420e0819083010582099010081a202060228012000))))))) (.step 38 (.sum 13 5 0x104c41920b101880a) (.sum 15 13 0x104c4080410841d0834106420c1010081a2020203a8012000))) (.step 39 (.sum 15 14 0x1027203e208420e841a08304040206840c1010201ca0228012000) (.sum 15 13 0x204e208420e841a10321060808040d0816202060228012000)))) (.step 33 (.sum 13 3 0x4109050812) (.sum 15 12 jY))) (.sum 16 13 0x183a50343830582c082a18286020181a181228102808f8022000)))
  h (by decide+kernel)
end FP2x941
namespace FP2x942
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 12 (MF 6 (MF 3 FxB (MF 4 _ku (MF 5 (Ni _kz) (Ni _kC)))) (MF 9 (MF 7 _kT (MF 8 _kW (Ni (MS MR (KR _kX (Uy (-4) Adm)))))) (MF 10 (Ni (MS MR (KR _kY (Uy (4) Adm)))) (MF 11 (Ni (MS MR B5t)) (Ni GjN))))) (MF 18 (MF 15 (MF 13 EKw (MF 14 BsK DqA)) (MF 16 (Ni (MS MR DG0)) (MF 17 (Ni (MS MR FN8)) (Ni Gja)))) (MF 21 (MF 19 (Ni (MS MR (KR (KR (KR (KR (KR HnU Fwx) DG1) (Uy (-8) _kZ)) (Uy (-2) Cdx)) AOO))) (MF 20 D4q (Ni (PY (MS MR (KR CNd _ko)) (MS MR (KR _ky A9M)))))) (MF 23 (MF 22 Cd1 CSZ) (MF 24 (Ni FxC) Gjc)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 19 (.sum 13 3 0x409903080e) (.step 20 (.sum 16 13 0x10283026182460221020381c181a1814280c08082006f8021000) (.step 21 (.step 22 (.step 23 (.sum 17 13 0xf82e5015280a0204c082410111608010340814300614028e00d3804) (.step 24 (.sum 15 13 0x2830505c80b081308242044207900e10161028204b0013000) (.sum 16 12 0x28303026182458221020601c101a08161814280cf8021800))) (.sum 16 13 0x402c3026182458221020381c081618141010280c2806f8021800)) (.sum 16 12 0x182a3026182458221020381c101a08161814280c2806f802))))
  h (by decide+kernel)
end FP2x942
namespace FP2x943
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 26 (MF 13 (MF 6 (MF 3 FxD Ew4) (MF 9 (MF 7 Ewz (MF 8 (Ni HnK) HnL)) (MF 11 Gjd (MF 12 D4n HnM)))) (MF 19 (MF 16 (MF 14 (Ni HnN) (MF 15 (Ni (MS MR HnO)) (Ni FOD))) (MF 17 (Ni Fw4) (MF 18 (Ni AFN) Ewy))) (MF 22 (MF 20 (Ni (MS MR D4m)) (MF 21 HnF (Ni HnG))) (MF 24 (MF 23 BsK EcB) (MF 25 DqA (Ni Fw7)))))) (MF 39 (MF 32 (MF 29 (MF 27 (Ni Fw6) FOF) (MF 30 BkW (MF 31 HnV Cd1))) (MF 35 (MF 33 CSZ (MF 34 (Ni Bdc) (Ni (PY (MS MR Cza) (MS MR (KR Adm AOO)))))) (MF 37 (MF 36 (Ni Ar0) (Ni (PY GjR CkO))) (MF 38 (Ni DdE) (Ni HnX))))) (MF 45 (MF 42 (MF 40 HnQ (MF 41 (Ni EcC) (Ni DG2))) (MF 43 Gjc (MF 44 (Ni FxA) (Ni (PY (MS MR (KR BD3 A8Z)) DG3))))) (MF 48 (MF 46 (Ni (PY (MS MR (KR A7X (_pb (7)))) (MS MR (KR Aw8 BbT)))) (MF 47 (Ni (PY (MS MR (KR Cza D4l)) (MS MR (KR Adm CSa)))) (Ni (PY (MS MR (KR BD3 (_pb (3)))) (MS MR (KR A0R B93)))))) (MF 50 (MF 49 GjW (Ni (PY (MS MR (KR BD3 D4l)) (MS MR (KR A0R CSa))))) (MF 51 (Ni (PY (MS MR (KR Cza (_pb (6)))) (MS MR (KR Adm D4p)))) (Ni (PY (MS MR (KR BD3 (_pb (5)))) (MS MR (KR A0R CSb))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 31 (.step 32 (.step 33 (.sum 14 9 0x1842c10083e20d883240b0814603a006) (.step 34 (.sum 16 8 oK) (.step 35 (.sum 14 11 0x1046410183e20c902c2050812203880c8018804) (.step 36 (.sum 13 3 0x4121054814) (.step 29 (.step 37 (.sum 18 14 0x98128504828118b04442108283c5a0e8083828088281c260685810780091800) (.sum 16 9 (MH oK 114 0x30128001 50 0xd))) (.sum 16 8 0x9040283e283a08382832302c480e380c)))))) (.step 36 (.sum 13 3 0x4121054814) (.step 38 (.step 39 (.step 33 (.sum 15 14 0x1421204ea09860f8c19302c204c408080b18141024a0390030804) (.sum 17 17 0x98421027101206080203c1c19040b0204c8022081008070202c381424090604270047000)) (.step 37 (.step 35 (.sum 17 17 0xd0464027081216080503e081e060c8805c4024200f04070302868122c082602a200c5802) (.step 29 (.step 40 (.sum 15 17 0x2050608c8128824083c507420c901810264044408040e081a202c20530014000) (.step 41 (.sum 17 17 tY) (.sum 15 15 yG))) (.step 42 (.step 40 (.sum 15 17 0x405090a9011a0261048107860e8c19182c404c8089010081c402c803b0014000) (.step 41 (.sum 17 17 tY) (.sum 15 15 yG))) (.sum 15 15 0xa1510251048408020f041d08326060808840e081a202440428012000)))) (.sum 16 9 (MH oK 115 0x18094001 50 0xd)))) (.step 37 (.sum 15 15 (KB yG 76 0x60003300800000000000280a507c0018007)) (.step 43 (.sum 15 4 0x80ac812840e0818) (.step 44 (.sum 15 15 (KB yG 76 0x1802b00e000c30e80038001001800006018007)) (.step 45 (.step 46 (.step 33 (.sum 16 15 0x2842505c205ac058183e1832102610203018101618140812280e20060804) (.sum 17 17 0xa042202d38160a090283c2c190809940442020140e0e060402c581430090601b00048000)) (.step 47 (.sum 15 15 (KB yG 76 0x3000b300800000000000280a507c0018007)) (.sum 17 17 0xe05e202d14120507858321013280884040281c1c0c08058b028601250050601b00048000))) (.step 47 (.step 46 (.sum 15 16 0x60b9817a02d10481078a0d90172024403c2070c0d180e1015601b0011800) (.sum 17 18 0x200b9e05e202d060f0306858301017060a840484022100f06070f034201240082202a00048000)) (.step 48 (.sum 15 4 0x80c0817840e0818) (.step 49 (.sum 16 14 0x4062c0603048183c103628326022101a28143012600a2806f0025000) (.step 50 (.sum 18 14 0x58192006210120203c060e00836280c880220807080182805040122c0394002) (.step 51 (.sum 15 15 (KB yG 76 0xd0017300800000000000280a507c0018007)) (.sum 16 14 0x20663048183c103628326022181c081828143012600a2806f0025000))))))))))))) (.step 32 (.step 33 (.sum 14 9 yH) (.sum 16 13 0x6042503e183c10362832082c182a6022181c401430122806f002)) (.step 36 (.sum 13 3 0x4121054814) (.step 37 (.sum 15 15 0x81288242040407c20f041908304044207040d0814202440414055002) (.step 43 (.sum 15 4 0x80ac812840e0818) (.sum 16 13 0x40563048503e183c103628326022101c28143012600a2806f002))))))
  h (by decide+kernel)
end FP2x943
theorem OoO (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a) (sp:2*w<=r+2*i \/w+e<=r+g+i):
 0<=(20)*i+(-12)*b+(-9)*v+(4)*k+(3)*r+(1)*e+(-1)*w+(-4)*g+(4)*D+(1)*(g-g%8)+(3)*(if 0<g then e else 0)+(1)*(a-a%2):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,X4|Wu|high⟩
 .have mt:=mth g0
  have mz:¬(r=1/\ w=1):=fun p=>msm g0 p.1 p.2
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f4:0<=(-1)*i+(-1)*v+(1):=OC iv
  have f5:0<=e:=OC en
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have f9:0<=r:=OC rn
  have MX:0<=i+k:=OC ki
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have RF:0<=D+(1):=OC lo
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Z9:(0<=k+(2)*w+(-2)*g+(-1)*a \/0<=(2)*k+(-1)*r+(2)*w):=OC sh
  have Rm:0<=g:=OC g0
  have yQ:0<=(-1)*g:=OC g0
  have XJ:0<=i+r+(-1)*w:=OC wi
  have Xc:(0<=(-1)*v \/0<=r+(-2)):=OF z3 vn ii iv
  have kG:(0<=k+(-1)*r+w+D \/0<=(-1)*k+r+(-1)*w+D):=OC zl
  have qG : 0 <= (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-1)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - KG g0;simp only [g0,lt_self_iff_false,if_false] at KG;omega
  have XW:(0<=(-1)*(g/8)+(-1) \/0<=(g/8)):=OC ii
  have f44:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have Sc:(0<=(-1)*((r-e)/2) \/0<=((r-e)/2)+(-1)):=OC ii
  exact FP2x940.cert (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf D) (.leaf ((r-e)/2))) (.branch 12 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f4,⟨f5,f7⟩⟩⟩,⟨⟨f8,⟨f9,MX⟩⟩,⟨Pt,⟨ZO,OO⟩⟩⟩⟩,⟨⟨⟨RF,⟨Vu,Z9⟩⟩,⟨Rm,⟨yQ,XJ⟩⟩⟩,⟨⟨Xc,⟨kG,qG⟩⟩,⟨XW,⟨f44,Sc⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f2:0<=b:=OC bn
  have f3:0<=v:=OC vn
  have f5:0<=e:=OC en
  have f6:0<=(-1)*e+(1):=OC eu
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have Mv:0<=z:=OC zn
  have Qf:0<=g+(-4)*(g/4):=OC gd
  have Rc:0<=(-1)*g+(4)*(g/4):=OC gd
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have Ko:0<=k+(-1)*r+w+z+(-1)*u:=OC ord
  have Om:0<=(-1)*k+r+(-1)*w+(-1)*z+u:=OC ord
  have RF:0<=D+(1):=OC lo
  have Uw:0<=u+D+(-2)*(u/2):=OC lo
  have Xt:0<=(-1)*u+(2)*(u/2)+(1):=OC ii
  have PA:0<=a+(-2)*(a/2):=OC an
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Z9:(0<=k+(2)*w+(-2)*g+(-1)*a \/0<=(2)*k+(-1)*r+(2)*w):=OC sh
  have Rm:0<=g+(-4):=OC ge
  have XJ:0<=(-1)*z:=OC zz
  have Zc:0<=(-1)*v+e:=OF ve iv ii en
  have Xc:0<=r+(-1)*g:=OC X4
  have WH:(0<=r+w+(-2)*g \/0<=i+r+(-2)*g):=OC X4
  have kG:(0<=i+r+(-1)*w \/0<=(-1)*r+(-1)*w+(2)*g+a):=OC X4
  have tH:(0<=i+r+(-1)*w \/0<=r+w+(-2)*g+(-1)*a):=OC X4
  have f41 : 0 <= (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  have qG:(0<=(-1)*i \/0<=i+(-1)):=OC ii
  have XW:(0<=(-1)*((r-e)/2)+(2) \/0<=((r-e)/2)+(-3)):=OC ii
  have f44:(0<=(-1)*e \/0<=e+(-1)):=OC ii
  have Sc:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have f46:(0<=(-1)*(u/2) \/0<=(u/2)+(-1)):=OC ii
  have Oy:(0<=(-1)*k+(2) \/0<=k+(-3)):=OC ii
  have ZE:(0<=(-1)*(u/2)+(1) \/0<=(u/2)+(-2)):=OC ii
  have Sp:(0<=(-1)*(a/2) \/0<=(a/2)+(-1)):=OC ii
  have f50:(0<=(-1)*((r-e)/2)+(1) \/0<=((r-e)/2)+(-2)):=OC ii
  have f51:(0<=(-1)*(g/4)+(1) \/0<=(g/4)+(-2)):=OC ii
  have f52:(0<=(-1)*(g/8) \/0<=(g/8)+(-1)):=OC ii
  exact FP2x941.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.branch 16 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f5⟩⟩⟩,⟨⟨f6,f7⟩,⟨f8,⟨Pt,ZO⟩⟩⟩⟩,⟨⟨⟨Mv,Qf⟩,⟨Rc,⟨OO,Ko⟩⟩⟩,⟨⟨Om,RF⟩,⟨Uw,⟨Xt,PA⟩⟩⟩⟩⟩,⟨⟨⟨⟨Vu,Z9⟩,⟨Rm,⟨XJ,Zc⟩⟩⟩,⟨⟨Xc,WH⟩,⟨kG,⟨tH,f41⟩⟩⟩⟩,⟨⟨⟨qG,XW⟩,⟨f44,⟨Sc,f46⟩⟩⟩,⟨⟨Oy,⟨ZE,Sp⟩⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f3:0<=v:=OC vn
  have f5:0<=e:=OC en
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have Qf:0<=g+(-4)*(g/4):=OC gd
  have Rc:0<=(-1)*g+(4)*(g/4):=OC gd
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have RF:0<=D+(1):=OC lo
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Rm:0<=g+(-4):=OC ge
  have Zc:0<=(-1)*v+e:=OF ve iv ii en
  have Xc:0<=(-1)*k+r+(-1)*w:=OC Wu
  have WH:0<=k+(-1)*r+w:=OC Wu
  have ZC:0<=i+r+(-1)*g+D:=OC Wu
  have XW : 0 <= (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  have f44:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have Sc:(0<=(-1)*((r-e)/2)+(1) \/0<=((r-e)/2)+(-2)):=OC ii
  have f46:(0<=(-1)*i \/0<=i+(-1)):=OC ii
  have Oy:(0<=(-1)*(g/4)+(1) \/0<=(g/4)+(-2)):=OC ii
  have ZE:(0<=(-1)*k+(1) \/0<=k+(-2)):=OC ii
  have Sp:(0<=(-1)*v \/0<=v+(-1)):=OC ii
  exact FP2x942.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f3⟩⟩,⟨f5,⟨f7,f8⟩⟩⟩,⟨⟨Pt,⟨ZO,Qf⟩⟩,⟨Rc,⟨OO,RF⟩⟩⟩⟩,⟨⟨⟨Vu,⟨Rm,Zc⟩⟩,⟨Xc,⟨WH,ZC⟩⟩⟩,⟨⟨XW,⟨f44,Sc⟩⟩,⟨⟨f46,Oy⟩,⟨ZE,Sp⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f2:0<=b:=OC bn
  have f3:0<=v:=OC vn
  have f4:0<=(-1)*i+(-1)*v+(1):=OC iv
  have f5:0<=e:=OC en
  have f6:0<=(-1)*e+(1):=OC eu
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have Mv:0<=z:=OC zn
  have Qf:0<=g+(-4)*(g/4):=OC gd
  have Rc:0<=(-1)*g+(4)*(g/4):=OC gd
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have Ko:0<=k+(-1)*r+w+z+(-1)*u:=OC ord
  have Om:0<=(-1)*k+r+(-1)*w+(-1)*z+u:=OC ord
  have RF:0<=D+(1):=OC lo
  have Uw:0<=u+D+(-2)*(u/2):=OC lo
  have Xt:0<=(-1)*u+(2)*(u/2)+(1):=OC ii
  have PA:0<=a+(-2)*(a/2):=OC an
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Rm:0<=g+(-4):=OC ge
  have XJ:0<=(-1)*z:=OC zz
  have Zc:0<=(-1)*v+e:=OF ve iv ii en
  have Xc:0<=r+w+(-2)*g+(-1)*a:=OC high
  have WH:0<=(-1)*r+(-1)*w+(2)*g+a:=OC high
  have ZC:0<=i+(-4)*v+(2)*r+(-1)*w:=OC high
  have kG:0<=(5)*i+(4)*r+(-2)*e+(-5)*w+(4)*g+(2):=OC high
  have tH:(0<=(-1)*v \/0<=a+(-1)):=OE high ii iv
  have f41 : 0 <= (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  have qG:(0<=(-1)*i \/0<=i+(-1)):=OC ii
  have XW:(0<=(-1)*((r-e)/2)+(1) \/0<=((r-e)/2)+(-2)):=OC ii
  have f44:(0<=(-1)*e \/0<=e+(-1)):=OC ii
  have Sc:(0<=(-1)*((r-e)/2) \/0<=((r-e)/2)+(-1)):=OC ii
  have f46:(0<=(-1)*k+(2) \/0<=k+(-3)):=OC ii
  have Oy:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have ZE:(0<=(-1)*(g/4)+(1) \/0<=(g/4)+(-2)):=OC ii
  have Sp:(0<=(-1)*((r-e)/2)+(2) \/0<=((r-e)/2)+(-3)):=OC ii
  have f50:(0<=(-1)*(u/2) \/0<=(u/2)+(-1)):=OC ii
  have f51:(0<=(-1)*(u/2)+(1) \/0<=(u/2)+(-2)):=OC ii
  have f52:(0<=(-1)*(a/2) \/0<=(a/2)+(-1)):=OC ii
  have f53:(0<=(-1)*v \/0<=v+(-1)):=OC ii
  have f54:(0<=(-1)*(g/8) \/0<=(g/8)+(-1)):=OC ii
  have f55:(0<=(-1)*(g/4)+(2) \/0<=(g/4)+(-3)):=OC ii
  have f56:(0<=(-1)*(u/2)+(7) \/0<=(u/2)+(-8)):=OC ii
  have f57:(0<=(-1)*((r-e)/2)+(4) \/0<=((r-e)/2)+(-5)):=OC ii
  have f58:(0<=(-1)*(g/4)+(3) \/0<=(g/4)+(-4)):=OC ii
  have f59:(0<=(-1)*(g/8)+(1) \/0<=(g/8)+(-2)):=OC ii
  have f60:(0<=(-1)*(g/4)+(4) \/0<=(g/4)+(-5)):=OC ii
  have f61:(0<=(-1)*((r-e)/2)+(6) \/0<=((r-e)/2)+(-7)):=OC ii
  have f62:(0<=(-1)*(g/4)+(5) \/0<=(g/4)+(-6)):=OC ii
  exact FP2x943.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.branch 16 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨Pt,ZO⟩,⟨Mv,Qf⟩⟩⟩⟩,⟨⟨⟨Rc,⟨OO,Ko⟩⟩,⟨Om,⟨RF,Uw⟩⟩⟩,⟨⟨Xt,⟨PA,Vu⟩⟩,⟨⟨Rm,XJ⟩,⟨Zc,Xc⟩⟩⟩⟩⟩,⟨⟨⟨⟨WH,⟨ZC,kG⟩⟩,⟨tH,⟨f41,qG⟩⟩⟩,⟨⟨XW,⟨f44,Sc⟩⟩,⟨⟨f46,Oy⟩,⟨ZE,Sp⟩⟩⟩⟩,⟨⟨⟨f50,⟨f51,f52⟩⟩,⟨f53,⟨f54,f55⟩⟩⟩,⟨⟨f56,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,f62⟩⟩⟩⟩⟩⟩
namespace FP2x930
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 15 (MF 7 (MF 3 FxB (MF 5 (MF 4 _kr Ewz) (MF 6 (Ni Hnb) (Ni Fw9)))) (MF 11 (MF 9 (MF 8 _kE _kI) Gjd) (MF 13 (MF 12 (Ni (MS MR Hnc)) (Ni GjN)) (MF 14 EKw (Ni GjO))))) (MF 22 (MF 18 (MF 16 (Ni (PY (MS MR (KR (KR (Uy (2) _kb) _kv) DdD)) (MS MR (KR (KR (KR DRZ _kA) _kQ) _kX)))) (MF 17 Fw0 Czb)) (MF 20 (MF 19 A8Y FOC) (MF 21 (Ni (PY Dp9 GjX)) (Ni D4k)))) (MF 26 (MF 24 (MF 23 (Ni (PY GjY (PY BMU (PY GjX (MS MR (KR _kP A9M)))))) Hnd) (MF 25 (Ni (PY Ew7 (PY FOL (PY GjY (PY BMU (PY FxE (PY FxF (PY DdB (MS MR (KR _ky A9M)))))))))) (Ni (MS MR (KR (KR (KR (KR (KR (KR (KR (KR Hnl (Uy (434) _ks)) Hnm) Ew8) (Uy (-82) Arz)) (Uy (-126) _ky)) (Uy (-1736) Adm)) (Uy (-176) Cdx)) AOO))))) (MF 28 (MF 27 (Ni (PY Fwz Ay2)) (Ni Fwy)) (MF 29 D4q (Ni (PY (MS MR A5m) (MS MR (KR _kZ AOO)))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 26 (.sum 15 3 0x100d04100816) (.step 27 (.sum 13 4 0x81b2039014808) (.step 28 (.sum 13 3 0x40e1034814) (.step 21 (.step 15 (.step 19 (.step 24 (.sum 23 14 0x5801c273036d900680040c8ed01807e02e0a40541480881040f16b0122730181e20202e003287004) (.step 24 (.step 22 (.sum 22 14 qY) (.step 22 (.sum 22 13 (KB (KB (KB qY 265 0xb0070f5007) 166 0xd5) 46 0x1)) (.step 22 (.sum 22 14 (KB (KB (KB qY 279 0x1d) 166 0x41) 13 0x18c0247a802000000ed)) (.sum 23 13 zI)))) (.step 24 (.sum 22 14 (KB qY 12 0x26000000002f8018ed80c7a60106283c1500300000030c000cf)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 _hc)) (.step 24 (.step 22 (.sum 23 14 0x5801c364036d900680040c84881807e02e26f0581480a8c48130520221bf03c1f8048d90060ed002) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 _hc)) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 yF)))) (.step 24 (.sum 22 14 (MH qY 279 0x1d 15 0x540000000005f0033d3018f4c020ae064630091ea008000000b)) (.step 24 (.step 22 (.sum 22 14 (KB qY 1 0x6d000000001c100000000208000000000410007300f0d901c78801)) (.step 22 (.sum 22 13 (KB yF 23 0x3bc0f1f8004244030c601876c021080783a4061cc03451c07)) (.step 22 (.sum 22 14 (KB (KB (KB qY 279 0x1d) 209 0x143) 1 0x208000000000a80183a00013301478801)) (.sum 22 13 yF)))) (.sum 22 14 (KB (KB (KB _hc 265 0x1360044d807) 199 0xf) 12 0xcf))))))))) (.step 29 (.sum 13 4 0x81d2099014808) (.step 20 (.sum 22 14 (KB _hc 155 0x7)) (.sum 22 14 (MH _hc 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9))))) (.step 19 (.step 14 (.step 24 (.sum 22 14 (MH qY 276 0xab 2 0x93000000000be006182021e00382720c0e78123d40109b80471001)) (.step 24 (.sum 22 13 (KB yF 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (.step 24 (.sum 25 14 0x3700710f403400141903700c027605c0cd02a26f413100808887a03c08401c04200a03e40485250040a4800) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 (MH _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 24 (.step 22 (.sum 22 13 (KB yF 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 (MH _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 (MH yF 122 0x3540000000023a000ff 1 0x7a80001800822001))))) (.step 24 (.sum 22 15 0x580385680db640340020c9d20300fc0b82902a702098d30201f80707e0142b40302c0082d60095d800) (.step 24 (.sum 22 14 (MH qY 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 25 14 0x3700710f403400141904ec0c019a05442e8261eb0110d8407805803802c01409280903700204cd004263800)))))))) (.step 24 (.sum 22 14 0x1600e0c1036d900d0008325140c03f02e0a40a8a18221e20782c01c2d60486080c2180199b804) (.step 24 (.sum 22 13 (KB yF 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (.step 24 (.sum 22 14 (MH qY 277 0x9b 12 0x148000000002f8018ed80c402010be03c1500309b00030c000cf)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 (MH _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 24 (.step 22 (.sum 22 13 (KB yF 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 (MH _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 (MH yF 122 0x3540000000023a000ff 1 0x7a80001800822001))))) (.step 24 (.sum 22 14 (KB qY 13 0x2540000000017c00cf4c063d30080b01f0f002000000000000ed)) (.step 24 (.sum 22 14 (MH qY 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 22 13 (KB yF 1 0x3c750031b301855802122078530010160007c0001f600805001)))))))))) (.step 29 (.sum 13 4 0x81d2099014808) (.step 20 (.sum 22 14 (MH _hc 298 0xef 55 0x71d20006e4000000003bc000b7)) (.sum 22 14 (MH _hc 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9)))))) (.step 14 (.step 24 (.sum 23 15 0x2c00e10801b6c80340020646420c03f0170410220110381480600440a16b0122100182a80200d803246004) (.step 24 (.step 19 (.step 22 (.sum 22 14 (KB (KB (KB qY 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (.step 22 (.step 15 (.sum 22 13 (KB yF 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (.sum 22 13 (KB yF 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (.step 22 (.sum 22 14 (KB (KB (KB qY 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (MH zI 221 0x29 14 0x720000000000f60000a400000000069)) (.sum 22 13 (KB yF 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (.step 20 (.sum 22 13 (KB yF 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))) (.step 20 (.sum 22 13 (KB yF 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))))) (.step 24 (.step 19 (.sum 22 14 (KB qY 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (.sum 12 2 0x830826)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.step 15 (.step 20 (.sum 22 14 (MH _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))) (.step 20 (.sum 22 14 (MH _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))))) (.step 24 (.step 22 (.sum 22 14 (KB qY 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.step 15 (.step 20 (.sum 22 14 (MH _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 12 2 0x830828)) (.step 20 (.sum 22 14 (MH _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 12 2 0x830828)))) (.step 22 (.sum 12 2 0x83082c) (.step 15 (.sum 22 13 (KB yF 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.step 20 (.sum 22 13 (KB yF 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (.sum 12 2 0x82c828)))))) (.step 24 (.step 19 (.sum 22 15 0x580382d80db640340020ca240300fc0b82902a70209977020340070d001416c0307e0082d60095d800) (.sum 22 14 (O5 yF 22 13 0xe200f1f8004568062de00c4701f10800c4c003000000dd0001860018f))) (.step 24 (.step 22 (.sum 22 14 (KB qY 1 0x1d80000000001a000000003b9004000000060180000012a00865001)) (.step 22 (.sum 22 13 (KB yF 12 0x2b4078fc0020580186300c0d40188403c15c000000001680003b)) (.step 22 (.sum 22 15 0x580384200db640340020cb1e0300fc0b9fb02c494080a701c0a4060a701421003055008702018b5802) (.step 15 (.sum 22 13 (KB yF 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.sum 22 13 (KB yF 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (.step 22 (.sum 22 14 (KB qY 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (.step 22 (.sum 22 13 (KB yF 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (.step 22 (.step 19 (.sum 22 14 (MH qY 278 0x41 12 0x104000230022f80180980c7a6010410300c0048a70043e00004b)) (.sum 22 13 (KB yF 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (.sum 22 13 (KB yF 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))) (.step 24 (.sum 23 14 0x5801c1cf036d900680040c8cc81807e02e0a405414808818c0e16b0121cf01832a0200d803246004) (.step 24 (.step 19 (.step 22 (.sum 22 14 (KB (KB (KB qY 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (.step 22 (.step 15 (.sum 22 13 (KB yF 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (.sum 22 13 (KB yF 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (.step 22 (.sum 22 14 (KB (KB (KB qY 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (MH zI 221 0x29 14 0x720000000000f60000a400000000069)) (.sum 22 13 (KB yF 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (.step 20 (.sum 22 13 (KB yF 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))) (.step 20 (.sum 22 13 (KB yF 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))))) (.step 24 (.step 19 (.sum 22 14 (KB qY 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (.sum 12 2 0x830826)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.step 15 (.step 20 (.sum 22 14 (MH _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))) (.step 20 (.sum 22 14 (MH _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 22 14 (MH _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))))) (.step 24 (.step 22 (.sum 22 14 (KB qY 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.step 15 (.step 20 (.sum 22 14 (MH _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 12 2 0x830828)) (.step 20 (.sum 22 14 (MH _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 12 2 0x830828)))) (.step 22 (.sum 12 2 0x83082c) (.step 15 (.sum 22 13 (KB yF 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.step 20 (.sum 22 13 (KB yF 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (.sum 12 2 0x82c828)))))) (.step 24 (.step 19 (.sum 22 14 (MH qY 278 0xd 13 0x2540000000017c00cf4c063d30082081f15002467802000000ed)) (.sum 22 13 (KB yF 1 0x2d603c7e00100000044800000000628011cc0348cc0719e009b4401))) (.step 24 (.step 15 (.step 22 (.sum 22 14 (KB qY 1 0x1d800000000036000000003d30081381e0060180000012a00865001)) (.step 22 (.sum 22 13 (KB yF 12 0x2b4078fc0021900186300c000000a300015c000000001680003b)) (.step 22 (.sum 22 14 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (.sum 22 13 (KB yF 12 0x59000000000630041c80f0c500c398068f180e1ca0083b))))) (.step 22 (.sum 22 14 (MH qY 279 0x19 1 0x1d8000000001d20000000030b0081a81e0060183200012a00865001)) (.step 22 (.sum 22 13 (KB yF 12 0x2b4078fc0020580186300c1b0000b100015c000640001680003b)) (.step 22 (.sum 22 14 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (.sum 22 13 (KB yF 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (.step 22 (.sum 22 14 (KB qY 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (.step 22 (.sum 22 13 (KB yF 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (.step 22 (.step 19 (.sum 22 14 (MH qY 278 0xd 12 0x1040016b0022f8019e980c7a60104103e2a0048cf0040000011b)) (.sum 22 13 (KB yF 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (.sum 22 13 (KB yF 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))))))))
  h (by decide+kernel)
end FP2x930
namespace FP2x931
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 26 (MF 13 (MF 6 (MF 3 FxD Ew4) (MF 9 (MF 7 Ewz (MF 8 EKy (Ni FxG))) (MF 11 Gjd (MF 12 D4n (Ni Hnn))))) (MF 19 (MF 16 (MF 14 (Ni FOM) (MF 15 (Ni (MS MR FxH)) (Ni FOD))) (MF 17 (Ni Fw4) (MF 18 (Ni AFN) Ew9))) (MF 22 (MF 20 (Ni Gjj) (MF 21 (Ni (MS MR Hnh)) (Ni (PY DRa (PY (MS MR (KR (KR (KR (KR (Uy (2) _kb) _kv) _kA) DdD) DRc)) (MS MR (KR (KR (KR (KR (KR (Uy (10) _kb) (Uy (8) _kv)) DqC) (Uy (-10) _kP)) (Uy (8) _kX)) D4l))))))) (MF 24 (MF 23 BsK EcB) (MF 25 DqA EKt))))) (MF 39 (MF 32 (MF 29 (MF 27 (Ni HnJ) (MF 28 (Ni (PY DRa Fw6)) (Ni (PY DRa Fw7)))) (MF 30 (Ni (MS MR (KR (KR _kb (Uy (2) _kv)) _kQ))) (MF 31 BkW (Ni (PY Dp9 Gjf))))) (MF 35 (MF 33 FOH (MF 34 Gjg BMV)) (MF 37 (MF 36 (Ni (PY Ew3 CHt)) Ew6) (MF 38 Cd1 (Ni (PY Gjh D4t)))))) (MF 45 (MF 42 (MF 40 (Ni DG2) (MF 41 (Ni Ar0) (Ni FxL))) (MF 43 (Ni DG5) (MF 44 (Ni C8T) (Ni EcC)))) (MF 48 (MF 46 (Ni CkQ) (MF 47 (Ni (PY CX5 Byn)) (Ni (PY Hnr FxM)))) (MF 50 (MF 49 (Ni Hns) GjW) (MF 51 (Ni Bdc) Gjc))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 26 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 12 3 0x84283282c) (.step 33 (.step 37 (.step 38 (.sum 13 3 0x4131050814) (.step 39 (.sum 22 16 _he) (.step 28 (.sum 20 16 _hf) (.step 27 (.sum 20 16 (KB _hf 201 0x7)) (.step 40 (.sum 21 16 0x97028148138b00986f04a004240401087e080ad032148173c20b0520482901e3640e35804b2f00c20804) (.step 41 (.sum 21 13 0xad0525382816013001091d08421f8202100cb81060c782c148111b20716b0055d800) (.step 42 (.sum 22 17 0x2970540d414a998500a413001048e841087e04010e0db8103010e0a14b8261480894b8203640714b8165ac00abb000) (.step 35 (.sum 12 2 0x846842) (.step 35 (.sum 12 2 0x84a846) (.step 35 (.sum 21 17 0x520543f0280021215408dd08421f8203580db06065c08301481706a0b058050290241480f1b20716b0055d800) (.step 35 (.step 43 (.step 21 (.sum 14 8 0x815884a211904220e102c20a900e) (.step 21 (.sum 14 8 0xc15904a411904240e102c20a980e) (.sum 17 8 0x902b14128a08c7042281c180b01054900e))) (.step 44 (.step 21 (.sum 21 18 0x2cc0aca405400824052119ec0847e04021c1b6240c0a405cea82a2c014148090a403cd901c3f0092cc041da004d4800) (.step 21 (.sum 22 16 0x840162650560041207e0401600d8e50300b60a858028148088d901c210068a70124ca0405b00a31000912000) (.sum 24 16 _hg))) (.step 21 (.sum 22 15 0x370058004120828464141087e0400aa0e0e50303760a858028148088d901c370060a70123100088f800) (.step 21 (.sum 22 15 0x2ba058004120d78421f8100580364ca0c8e50300b60a858028148088d901c2ba060a701231000912000) (.sum 24 15 _hh))))) (.step 45 (.sum 21 17 0xaa05a2902a1f8140010903f046e84210b00d9b2065c0830148173120b058050290241480f1b20716b0059c800) (.step 46 (.sum 21 17 0x18905c2cc2d148150010903f0466a4213c20db3b064c4830148173c20a0520482901e3640e0fc048ed0051e800) (.step 47 (.sum 20 13 _hi) (.step 21 (.sum 21 14 _hj) (.step 21 (.sum 21 13 _hk) (.step 44 (.sum 24 15 _hl) (.sum 24 15 (MH _hh 265 0x30a80230a801 13 0x145))))))))))))))))))) (.step 27 (.sum 20 14 0x5d04a00848828423f040598362a832728306e02c2c028290226c81c2c0145381262002) (.step 40 (.sum 20 14 0x5b0505b84a00848100423f0402c036b00329b82c2c028290226c81c810124380634802) (.step 48 (.sum 21 14 0x1020c0a7050aec25002123a10843f0401601b2c00cb810609b82c160140a4088d9038b5802) (.step 21 (.sum 20 14 0x6e0601b04a00848828423f0402c03614832728309b82a2c028290226c81c5381262002) (.step 21 (.sum 21 14 0x15d0c0ec84a00c243b01097a08084036ba41955e0c137054840283d811516071f502526002) (.step 44 (.step 43 (.sum 17 9 0x8056802c141804084082a200d10038a0105006) (.sum 24 16 (KB (O5 _hh 24 242 0x181003a3840404e40209cc020f381d933001) 1 0x810010000003500092258051ea001))) (.sum 24 15 0xcec05855a04a0050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d4002)))))))) (.step 33 (.step 37 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 35 (.step 27 (.step 31 (.sum 19 15 0x15418804241a84658084fc103941f5983687058b00a148116c81ca7024aa04310015d000) (.sum 12 2 0x84283e)) (.step 44 (.step 40 (.sum 21 15 0x2cc142100c4008483a0230b01087e0804382c160140a4088d9038ad012420083ce0181100403800) (.step 31 (.step 45 (.sum 21 15 _hm) (.step 42 (.sum 23 18 0x2c002a27c85a3b60a0520160010240fc04016006c2c00a1600130a40225800406c80702900d2c00163810241000308ac011f5000) (.step 47 (.sum 21 19 _hn) (.step 21 (.sum 22 17 0xfc05e2901503505a004120148421f81038103e10e0d85202e6760a8580281480905201e3640702000c5ac0091d800) (.step 21 (.sum 22 16 0x29c17a5605837c188008482801183f0407020f82c0361020a82c0280a40886c81c2560686f8102d6008dc800) (.sum 24 16 _ho)))))) (.sum 12 2 0x84283e))) (.step 21 (.sum 22 15 0x370058004120580421f81002a8343760a858028148088d901c370060a7012080030e500831000974800) (.step 21 (.sum 22 15 0x2ba0580041207e0401600d9328320360c02d82a1600a052022364070ae81829c048d7808310009e9800) (.sum 24 15 (KB _hh 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))) (.step 35 (.sum 12 2 0x84a846) (.step 35 (.sum 12 2 0x846842) (.step 35 (.step 28 (.step 31 (.sum 20 15 0x4006201048580467e040e503ecd8381a834bc02c5802852022d901ca701220010c40029f800) (.sum 12 2 0x84683e)) (.step 21 (.step 31 (.sum 20 14 0x1048828467e040e503e2a838dc02cdd82a5802852022d901ca70122000cc40028f800) (.sum 12 2 0x84683e)) (.step 21 (.step 43 (.step 42 (.sum 22 17 (KB (O5 _he 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (.step 31 (.sum 21 18 0xa40a9140562a4250021219208c3f0406241f2740e05205c4982c4d0150b00a0520482901e3640e0fc0491401c76802) (.sum 12 2 0x84683e))) (.step 31 (.sum 20 15 0xd905601048840467e0402903e2c038bc0306f82a5802852022d901ca70126c810c40028e000) (.sum 12 2 0x84683e))) (.step 43 (.step 42 (.sum 22 17 (KB (O5 _he 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (.step 50 (.sum 17 8 0x383248158a0945046281c180b01054900e) (.step 27 (.sum 14 8 0x815884a211883820d902c403900c) (.step 44 (.step 47 (.sum 22 18 _hp) (.step 31 (.sum 24 16 (KB _ho 265 0x6300316d41510e407)) (.sum 12 2 0x84683e))) (.sum 14 6 0x816105620c8818203880c))))) (.step 27 (.sum 20 15 _hq) (.step 44 (.sum 24 16 _hg) (.sum 24 15 (KB _hh 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))))) (.step 46 (.sum 13 3 0x4171084828) (.step 27 (.sum 20 14 (MH _hq 142 0x15415962051e4090fe0219a1c10c018c4071be01 12 0x40000029)) (.step 47 (.sum 20 14 (KB _hi 61 0x5982f758013c01f00000000003203819c0f7740722c1f60c075e801)) (.step 31 (.step 21 (.sum 21 14 0x14e0bc2f05c004240fc11b8107c148360d4162620a829050290223640e0400316b00504000) (.step 21 (.sum 20 13 _hr) (.step 44 (.sum 24 15 (KB _hl 179 0xf8000001c2d)) (.sum 24 15 (KB (KB (KB _hh 265 0x30a80230a83f) 204 0x46f) 13 0x145))))) (.sum 12 2 0x84283e)))))))))) (.step 28 (.sum 20 14 (KB (Qt _hq 20 151 0x1350380000000008000000001c600045b) 31 0x7503855)) (.step 27 (.sum 21 14 0x2e909401048414211f810055070dd8366e0161600a0a4044d901c53809080031ca010c4002) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 40 (.sum 20 15 _hs) (.step 48 (.sum 22 15 _ht) (.step 21 (.sum 21 14 0x1b80c10684a00824052108fc08043836a5c151600a0a4044d901c53809080031ca010c4002) (.step 21 (.sum 21 14 _hu) (.step 44 (.step 43 (.sum 24 16 _hv) (.sum 24 16 0xae80568e405855a04a0050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (.sum 24 15 (KB (KB (KB _hh 289 0x4dc001233005) 204 0x46f) 1 0x3db805347001))))))))))) (.step 33 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 27 (.sum 20 15 0x2006200848cf8423f040598361a8325e02c2c028290226c81c2c01453812100107280862002) (.step 40 (.sum 20 15 (KB _hs 221 0x2d8012d805)) (.step 48 (.sum 22 15 (KB _ht 221 0x52400549005)) (.step 21 (.sum 20 14 0x6e060008488d8423f0402c036148329b82a2c028290226c81c538121000c7280862002) (.step 21 (.sum 21 14 (KB _hu 232 0x1d9002ec805)) (.step 44 (.step 43 (.sum 24 16 _hv) (.sum 24 16 0xae80568e405800504855a0422760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (.sum 24 15 (KB (KB (KB _hh 301 0x6ef) 204 0x46f) 1 0x3db805347001))))))))) (.step 34 (.sum 12 2 0x84482c) (.step 34 (.sum 12 3 0x84483282c) (.step 34 (.step 27 (.sum 21 14 _hw) (.step 40 (.sum 20 14 0x5b05000848100443f0422c036b00329b82c2c028290226c81c8101243806348029a800) (.step 45 (.sum 21 14 0x1020b4a7050004247421107e0842c036580197020c1370582c028148111b20716b0059c800) (.step 46 (.sum 21 14 0x26e0b86e05a0042420a1107e084c7836a5c191ca0c18f050290223640e14e048c4004f5800) (.step 47 (.sum 20 13 (KB _hi 172 0x2f0022f)) (.step 21 (.sum 21 14 (KB _hj 201 0x2f60057b)) (.step 21 (.sum 21 13 (KB _hk 180 0x1a2004d1)) (.step 44 (.sum 24 15 (KB _hl 227 0x1f8b005f8b)) (.sum 24 15 (MH _hh 265 0x3000001 13 0x145)))))))))) (.step 34 (.step 28 (.step 49 (.sum 13 5 0x106241920b101c80c) (.sum 20 15 (MH _hq 201 0x1a00000000010000100007 12 0x41))) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 27 (.sum 20 15 (MH _hq 195 0x6800000000040000400000d 12 0x40000029)) (.step 40 (.sum 21 15 0x394140400c400848228220fc108320705b032684160b00a0520446c81c63009040042af00c10804) (.step 51 (.step 45 (.sum 21 15 0x20416b810cca7050100310021207e0842c0365001922e0b058050290223640e0400416b0059c800) (.step 46 (.sum 21 15 0x45c170bc0b472866100310021207e084b783695c192de0a0520446c81c29c09040040c4004f5800) (.step 47 (.sum 20 14 (KB _hi 61 0x5982f758013c01f00000000023203819c0f7740722c1f60c075e801)) (.step 21 (.sum 21 14 (KB _hj 43 0xe402e3f8075ec00000001ae81a840010460291607c7e00e4380f)) (.step 21 (.sum 20 13 (KB _hr 162 0x3ba0b8fe03b441f)) (.step 44 (.sum 24 15 (KB _hl 179 0x1bec05c46701df8b000000001c2d)) (.sum 24 15 (KB (KB (KB _hh 265 0x233017233005000001) 204 0x46f) 13 0x145)))))))) (.step 44 (.step 31 (.sum 12 2 0x86683e) (.sum 21 16 0xdf02c16c19b760c4008481f8210b60f8b306ccd830160140a4088d90386f81a29c09376040c4004f5800)) (.step 21 (.sum 22 15 0x370058004120828441f81082a8383760a858028148088d901c370060a7012080030e5008310009f2800) (.step 21 (.sum 22 15 0x2ba0580041207e0421600d9328320360c02d82a1600a052022364070ae81829c048d780831000a67800) (.sum 24 15 0xcec0580050482760421b803657403201603002d82a1b802819a02243d01c33b0183430124630083d4002c33000))))))))) (.step 34 (.step 27 (.sum 21 14 0x10910e8441f8211660d8550646e02c160140a4088d90382c01429c09040030e501062002) (.sum 21 14 0x10913a8441f8210b60e85806c55032204160b00a0520446c81c29c09040030e501062002)) (.step 27 (.step 30 (.sum 21 14 (KB _hw 43 0x2f60009b07e0000000000072038840040500522c0f902010ff0064380f)) (.sum 21 14 (MH _hw 232 0x17b0001303f 43 0xff006d100f))) (.step 30 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 47 (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (.step 21 (.sum 21 15 0x29c178400c4008481f8227020f03906c0a82c484150b00a0520446c81c07c0a0400416b0050c000) (.step 21 (.sum 22 14 _hx) (.sum 25 14 _hy))))) (.step 51 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 47 (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (.step 21 (.sum 21 15 0x29c178400c5c0866004240fc1101f0781c836054162420a858050290223640e0400416b0050c000) (.step 21 (.sum 22 14 (KB _hx 223 0x74f05c5e4066360f)) (.sum 25 14 (KB _hy 253 0x9570170fe00322ac0f)))))) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 31 (.sum 12 2 0x86683e) (.sum 21 15 0x370188010903f04416c1f1660d8df0645e030160140a4088d90385381237008052020c40050a000)))))))))))))))) (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 5 0x84241a40b1010806) (.step 33 (.step 27 (.sum 20 14 0x848828423f040598362a834728309882c2c028290226c81c2c014538126200232800) (.sum 20 14 0x848828423f0402d83a2c03655034728309582c2c028290226c81c538126200234000)) (.step 33 (.step 27 (.sum 20 14 0x8482c0423f040598362a8349882c2c028290226c81c538121000c7280862002a5000) (.step 21 (.sum 20 14 0x8483f0402c0368283472830f082c2d82a2c028290226c81c538128280c6200206800) (.step 21 (.sum 21 14 (MH _hw 148 0x17b0041303a7bc0084e0090401c78c03 11 0xff0063840d00000375)) (.sum 24 14 0x50482760401b80365740340160308af02c02d82a1b802819a02243d01c3430124630083d4002449000)))) (.step 33 (.step 27 (.sum 20 14 0x848a50423f040598362a8349882c2c028290226c81c2c014538121000c7280862002) (.sum 20 14 0x848a68423f0402d83a2c036550349582c2c028290226c81c538121000c7280862002)) (.step 27 (.sum 20 14 0x8483f042598362a834728309882c2c028290226c81c2c014538128280c6200271800) (.sum 20 14 0x8483f0422d83a2c03655034728309582c2c028290226c81c538128280c6200273000))))))))
  h (by decide+kernel)
end FP2x931
namespace FP2x932
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 9 (MF 4 (MF 2 _kj (MF 3 Ewz (Ni Hnb))) (MF 6 (MF 5 (Ni Fw9) _kE) (MF 7 _kI (MF 8 _kT _kW)))) (MF 13 (MF 11 (MF 10 (Ni (MS MR Hnc)) EKw) (MF 12 BsK (Ni (MS MR DG0)))) (MF 15 (MF 14 (Ni Gja) Hnd) (MF 16 (Ni (MS MR (KR (KR (KR (KR (KR DqE (Uy (-82) Arz)) (Uy (-126) _ky)) (Uy (-1736) Adm)) (Uy (-176) Cdx)) AOO))) (MF 17 (Ni Fwy) D4q)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 16 (.sum 13 4 0x810202900c804) (.step 17 (.sum 13 3 0x4089028810) (.sum 21 14 0x2c0044800200100f3f007148034f3818d900b6c804b8101c0e80c1c4051000222b00542800)))
  h (by decide+kernel)
end FP2x932
namespace FP2x933
open ugQ
private def Xo:Lean.RArray ugQ.Lh:=(MF 29 (MF 14 (MF 7 (MF 3 FxD (MF 5 (MF 4 EKv _kr) (MF 6 _ku Ewz))) (MF 10 (MF 8 EKy (MF 9 (Ni FxG) _kT)) (MF 12 (MF 11 _kW D4n) (MF 13 (Ni Hnn) (Ni FOM))))) (MF 21 (MF 17 (MF 15 (Ni (MS MR FxH)) (MF 16 (Ni FOD) (Ni Fw4))) (MF 19 (MF 18 (Ni AFN) Ew9) (MF 20 (Ni Gjj) Hnt))) (MF 25 (MF 23 (MF 22 (Ni (MS MR Hnh)) BsK) (MF 24 EcB DqA)) (MF 27 (MF 26 (Ni Fw7) (Ni Fw6)) FOF)))) (MF 43 (MF 36 (MF 32 (MF 30 BkW (MF 31 (Ni (PY Dp9 Gjf)) FOH)) (MF 34 (MF 33 Gjg (Ni (PY CDp (PY DqD (PY DdC (PY FOI (PY FxN B94))))))) (MF 35 BMV (Ni (PY Ew3 CHt))))) (MF 39 (MF 37 Ew6 (MF 38 (Ni C8T) Cd1)) (MF 41 (MF 40 (Ni (PY Gjh D4t)) GjW) (MF 42 (Ni DG2) (Ni Ar0))))) (MF 50 (MF 46 (MF 44 (Ni FxL) (MF 45 (Ni EcC) (Ni DG5))) (MF 48 (MF 47 (Ni CkQ) (Ni (PY CX5 Byn))) (MF 49 (Ni (PY Hnr FxM)) (Ni Hns)))) (MF 54 (MF 52 (MF 51 (Ni Bdc) (Ni (PY (MS MR _kf) (MS MR (KR _ke AOO))))) (MF 53 (Ni FxA) (Ni FxC))) (MF 56 (MF 55 (Ni (PY Hnu Cze)) (Ni (PY (MS MR (KR A7X A8Z)) FxP))) (MF 57 (Ni (PY (MS MR (KR A4Q D4l)) (MS MR (KR Cdx CSa)))) (Ni (PY (MS MR (KR EcD (_pb (7)))) (MS MR (KR B5u BbT))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo
  (.step 37 (.step 32 (.sum 12 2 0x84082c) (.step 32 (.sum 14 7 0x184020d883240b08142022806) (.step 32 (.step 38 (.step 39 (.sum 13 3 0x4139054814) (.step 40 (.sum 14 9 0x3050213184020d883240b0814603a006) (.step 41 (.sum 22 18 0xb68148b004eeac128010487d61007e03e5c20cb6802c5b4098520225b4080d901c5b405970814576049d580e7d40180d802) (.step 42 (.sum 21 17 0x12e05429029568140b009c6f04c004240fc0f85205c4382c148120a4078d9038d60125680827402b2f00c20804) (.step 43 (.sum 21 14 (KB _hm 107 0x5682d02801b5e06d08818160040b202ae7001ff800c180e1be01)) (.step 44 (.step 45 (.sum 13 9 0x105a42b2152094840413208102c80e) (.step 35 (.sum 12 2 0x846840) (.step 35 (.sum 12 2 0x84c846) (.step 35 (.sum 23 19 0x14816ad102c07e05460c0a00021205502304d84007e07c3580d0e041802902e0580540a40901480f06c81c2d103460c0405ac0115d800) (.step 35 (.sum 16 8 0x284c904a2846384008382832302c480e) (.step 46 (.sum 22 18 0x5a2170a405a3f01533b0500a4138010481f811a0384010e0d3810301480b84382a1480905201e3640719d8105ac00b39000) (.step 47 (.sum 15 9 _hz) (.step 48 (.sum 21 14 _hA) (.sum 24 15 _hB))))))))) (.sum 15 10 0x202c084c6094610041b083220302050c072006))))))) (.step 40 (.sum 14 9 (KB yH 109 0x14095)) (.step 44 (.step 42 (.sum 21 16 _hC) (.step 49 (.sum 21 16 0x4083129c150a40b160050aec26002122410803f03e1601a7020c058054290223640e05206960020b5802) (.sum 16 9 0x28628058404a10400838201a200e28082806))) (.sum 15 10 0x202c304a308020d84191018102860384042806)))) (.step 32 (.step 40 (.sum 16 9 _hD) (.step 35 (.step 44 (.step 42 (.sum 22 15 0x16d054824140010483921185b8401f80f8038322380b05802a148088d901c576049048107d40180d802) (.step 30 (.step 46 (.sum 21 15 (MH _hm 253 0xc0000400019 106 0x10001f8000040000000001)) (.step 45 (.sum 13 9 0x105a42e2152094826410205901c80c) (.step 48 (.sum 21 19 (MH _hn 316 0xf80001c0000000019 190 0x1f8000040000000001)) (.sum 24 16 (MH _ho 313 0x1f000000000019 145 0x3f00000102e80704e40f000001))))) (.sum 12 2 0x84083c))) (.sum 16 10 (MH _hD 129 0x602c000d 66 0xd))) (.step 35 (.step 44 (.step 42 (.sum 22 15 0xdf054a5c14001048238118148401f80f8438341600a8520223640711681252e0412b80a36401854802) (.step 49 (.sum 22 16 _hE) (.sum 24 16 (KB _hv 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.sum 16 10 (MH _hD 129 0x602c000d 66 0xd))) (.step 35 (.sum 12 2 0x846840) (.step 35 (.step 38 (.step 45 (.sum 22 17 (KB (O5 _he 22 221 0xa375008dbc072d60f8f10397b5031efc03) 11 0xb4c0506a0086c8013ab)) (.step 50 (.sum 16 8 0x3864284c904a284608382832302c480e) (.step 44 (.step 48 (.sum 22 18 (MH _hp 287 0x1f0000000000765a05d9680d 155 0xfc0000100000000001)) (.step 30 (.sum 24 16 (KB _ho 145 0x1f00000006300316d40c10e40700003f00000102e80704e40f000001)) (.sum 12 2 0x84683c))) (.sum 16 9 0xc058284c904a2846083828323018480e380c)))) (.step 51 (.step 44 (.sum 23 16 0x8e40b07a819a4b8265740500050904ec0f816c1c0dc0344790603700a86681121e81c2390346860495d00808880a) (.sum 23 16 0xb540b0188199e98250008482bb08c0fc0f82781c1318320580540a40883640e16a8180a70247a6038adc06072808)) (.step 50 (.step 42 (.sum 23 14 0xdd82a0100640f70cc0021205802303f03e10806452e0b0160150290220d90384c4048c0004483806) (.step 44 (.step 49 (.sum 22 15 0x11686253815255864aec13297050004120148461f80f843834e040c05802a148088d901c52e0416b002) (.sum 16 9 0x286280581064404a0838201a200e28082806)) (.sum 16 10 0xc0583864904a2846083828323018480e28082806))) (.step 44 (.sum 23 16 0x8e40b0b1419274c265740500050904ec0f816c1c0dc0341b80543340890f40e11c81a343024ae80411e4041ea002) (.sum 16 10 (KB _hD 66 0x30160006800180000000000d)))))) (.step 50 (.step 38 (.step 47 (.sum 13 3 0x417908082a) (.step 48 (.sum 21 14 _hA) (.step 44 (.sum 24 15 (KB _hB 193 0x36481c17d81f2190033cc41702140109cc07371c03)) (.sum 16 9 0xc058284c3864904a2840083828323018480e)))) (.sum 24 15 0xc8804c87a05000a0484ec0463180401258380ea83605803454803037002a33402287a01c68601243d0107a8002)) (.step 44 (.step 30 (.sum 23 16 0x8e40b0b14192ba02800284827608c8f20f016c1c0dc0341b80543340890f40e11c81a343024ae8040f50013e8000) (.sum 12 2 0x84083c)) (.sum 24 16 0xce00587f604a0020480fc0463200400ad8380728362700320b002a0a40221b201c33801814e0123fb00e2e000c188002)))))))) (.step 32 (.step 40 (.step 50 (.sum 14 9 (KB yH 102 0x9801)) (.step 52 (.sum 14 9 _hF) (.step 39 (.sum 13 3 0x4139054814) (.step 51 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 4 0x8342191084810) (.step 33 (.sum 12 2 0x864842) (.step 33 (.sum 16 9 (KB _hD 113 0x1)) (.step 33 (.step 44 (.sum 21 16 0xdf02c188198b009dbb06866c32002120b30858b0401f81f1660d0520446c81c37c0d14e049bb02072808) (.sum 15 10 0x202c3050106c20c880c0814301c60304042806)) (.sum 24 15 0x4980662a804e5160682a40640060482f4042ca404006c8381578360bc0340bc02a1ec02251601c3ea01228b010)))))) (.step 53 (.sum 14 11 0x106a219905020c902c2050812203880c6023806) (.step 45 (.sum 14 11 0x105a21aa05020c902c20988202058814403900c) (.step 44 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 4 0x8342191084810) (.step 33 (.sum 12 2 0x864842) (.step 33 (.sum 16 9 (KB _hD 113 0x1)) (.step 33 (.sum 23 19 0x16881602902d07e06a0b009cc181a0b98320008481ac084c781001f81f0d603405205c0a40901480f06c81c2d103460c040e04040b5802) (.step 42 (.sum 22 15 0xdf0540a413a970684ae190010481f81090c04010e0d04382a148088d901c45a0494b81036401854802) (.sum 23 15 _hG))))))) (.sum 15 10 0x202c3050106c20c880c0814301c60304042806)))))))) (.step 44 (.step 42 (.sum 21 16 (KB _hC 234 0x16c010b601)) (.step 49 (.sum 22 16 (KB _hE 221 0x3)) (.sum 24 16 (KB _hv 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 15 0x36406c364128008481221003f03e1b80d8148320b00a829022102050538121b20387c80c51601862002)))) (.step 40 (.step 34 (.sum 12 2 0x84482c) (.step 34 (.sum 14 7 0x184420d883240b08142022806) (.step 34 (.sum 14 9 (KB yH 100 0x2812a01)) (.step 34 (.step 38 (.sum 16 8 0x284c9050284408382832302c480e380c) (.step 50 (.sum 14 9 0x1864c14084420d883240b180e2022806) (.step 52 (.sum 16 9 (KB _hD 114 0xe0001)) (.step 44 (.step 42 (.sum 22 15 0xdf054a5c1a12b864430130010480521107e04010e0d05802a148088d901c45a0494b81036401854802) (.sum 23 15 (KB _hG 219 0x16f60105e405501))) (.sum 16 10 (KB _hD 66 0x30160000000100000000000d)))))) (.step 34 (.step 50 (.sum 14 9 (KB yH 102 0x9801)) (.step 52 (.sum 14 9 _hF) (.step 44 (.step 42 (.sum 21 16 (KB _hC 43 0xe1f70500000052c3d04c1d00003c0500822c1f1e00192b010310020800d)) (.sum 23 15 (KB _hG 219 0x280803501))) (.sum 15 10 0x202c3050106c20c880c0814301c60304042806)))) (.step 38 (.step 42 (.sum 14 11 0x1054613105020c902c2050812203880c8018804) (.step 39 (.sum 13 3 0x4139054814) (.step 50 (.sum 14 9 0x1864213305020d883240b0814603a006) (.step 52 (.sum 16 8 (KB oK 97 0x160039)) (.step 29 (.step 46 (.sum 21 14 0x15a0b9080683a0321601394e0a8008481f8227020e887058290223640e2100416b0059c800) (.step 44 (.sum 16 8 0x8058285c284c40500838201a200e100c) (.sum 16 9 0xc058284c90500838283230182814480e380c))) (.sum 16 8 0x284c9050283a08382832302c480e380c)))))) (.step 50 (.sum 14 9 (KB yH 102 0x9801)) (.step 52 (.sum 14 9 _hF) (.sum 21 15 0x3641a0990c97b84c008241f8110df06c438342c015148089b203814814538091b2041b200cc4002))))))))) (.step 44 (.step 42 (.sum 22 15 0xdf054a5c140010481f8100438341600a8520223640701481445a0494b8104ae028d90061520090c000) (.step 46 (.sum 23 16 0x1c70b816c150a402c5800500040903f01005801a280030160054290088d900e05201a241024b00040dac01431000) (.step 47 (.sum 15 9 _hz) (.step 48 (.sum 21 14 (KB _hA 190 0x3)) (.step 30 (.sum 23 15 0xd0c180dc02f58a05808009400a1209d8207d883c15a0703a80c06681121e81c2c5034080039c5c014ad800) (.sum 13 3 0x4179078828)))))) (.sum 23 16 0xbdc0b10181280042403f0401eb06c2700c8160150290220d90385ee0606400a05381240601c84c031b1c03062002)))))))) (.step 44 (.sum 23 16 0x8e40b15d01280142413b03e05b0703700d11e4180dc02a19a04487a0708e40d1a1812574020222028f50012ad000) (.step 32 (.sum 12 2 0x84082c) (.step 32 (.sum 13 4 0x825210102080a) (.step 32 (.step 38 (.step 54 (.sum 15 4 0x80d8816040e0818) (.step 55 (.sum 22 16 0x8101bb6406c2a8128008480fc0f82d8360b00d02c02a0a40888101a14e048550101140284380618800889000) (.step 39 (.sum 13 3 0x4139054814) (.step 56 (.step 57 (.sum 23 19 0x6201c90c83805804eee40dc0361300042411c84007e07c3320c8620130290221880401b2070ee40c0c40161990282d604886407115806) (.sum 21 18 0xa40e5020702c0274381b801090910401f81f25c0d85205c290241480f1b2070870303f0124080765e018ed00448800)) (.sum 24 15 0x87a07063004e00a0484ec03e1258380ea83605803454803005802a33402287a01c68601243d0107a800279c000))))) (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 16 _hH)) (.sum 22 15 0x1b206e518130018480c0100bd03e3760d82f0342100a87b0225160706c818154050fa81287a01926002))) (.step 32 (.step 35 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 27 15 _hI)) (.sum 25 15 _hJ)) (.step 35 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 27 15 (MH _hI 310 0x57b 1 0x30d4020361801))) (.sum 25 15 (MH _hJ 313 0x57b 1 0xc35008361801))) (.step 35 (.sum 12 2 0x846840) (.step 35 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 26 14 0x87a01b000f0481cbc11876203e07ba0e02db836081c0c81fd03014a00a84ce02221e80709c90122df00088df000)) (.step 30 (.sum 23 15 0x145816002424237046574080b6e0f06ec1c12e0322560606300a8b88113d081c28b030bbe049b900144e000) (.sum 12 2 0x84083c)))))) (.step 32 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 16 (KB _hH 245 0x4600c5540111301))) (.sum 22 15 0x1b206e006121460402f40f8dd8360bc0d08402a1ec0894581c1b2060550143ea0483000c87a01926002)) (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 24 15 0xa2c06c36406e0018480bd04001803809583600103208402a07b0220d901a0850140fa8120fe8061260021d3000)) (.sum 21 15 0x6c81b803090bd0400c01c2560d8020648402a3d811516070d9030850147d4093fa01a4c005d3000)))))))))
  h (by decide+kernel)
end FP2x933
theorem OoN (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a) (sp:2*w<=r+2*i \/w+e<=r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 ->a=1):
 0<=(1188)*i+(-363)*b+(-897)*v+(334)*k+(264)*r+(-434)*e+(-346)*w+(-82)*g+(82)*D+(217)*(g-g%8)+(402)*(if 0<g then e else 0)+(126)*y+(88)*(a-a%2):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,X4|Wu|high⟩
 .have mt:=mth g0
  have mz:¬(r=1/\ w=1):=fun p=>msm g0 p.1 p.2
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f3:0<=v:=OC vn
  have f4:0<=(-1)*i+(-1)*v+(1):=OC iv
  have f6:0<=(-1)*e+(1):=OC eu
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have f9:0<=r:=OC rn
  have MX:0<=i+k:=OC ki
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have RF:0<=D+(1):=OC lo
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Z9:(0<=k+(2)*w+(-2)*g+(-1)*a \/0<=(2)*k+(-1)*r+(2)*w):=OC sh
  have Qb:(0<=(2)*i+r+(-2)*w \/0<=i+r+(-1)*e+(-1)*w+g):=OC sp
  have Rm:0<=g:=OC g0
  have yQ:0<=(-1)*g:=OC g0
  have XJ:0<=i+r+(-1)*w:=OC wi
  have Xc:(0<=(-1)*v \/0<=r+(-2)):=OF z3 vn ii iv
  have WH:(0<=(-1)*v \/0<=(-1)*w):=OF z3 vn ii iv
  have kG:(0<=k+(-1)*r+w+D \/0<=(-1)*k+r+(-1)*w+D):=OC zl
  have tH:(0<=(-1)*r \/(0<=r+(-2) \/(0<=(-1)*w \/0<=w+(-2)))):=OC mz
  have f44:0<=i+y:=OC mi0
  have Sp:(0<=(-1)*k+(-1) \/(0<=k+(-1) \/(0<=(-1)*r \/(0<=r+(-2) \/(0<=w+(-1) \/(0<=(-1)*w+(-1) \/(0<=i+(-1) \/0<=y+(-2)))))))):=OE mi4 g0 ii
  have f50 : 0 <= (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (434)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - KG g0;simp only [g0,lt_self_iff_false,if_false] at KG;omega
  have f51:(0<=(-1)*(g/8)+(-1) \/0<=(g/8)):=OC ii
  have f52:(0<=(-1)*((r-e)/2)+(-1) \/0<=((r-e)/2)):=OC ii
  have f53:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have f54:(0<=(-1)*((r-e)/2) \/0<=((r-e)/2)+(-1)):=OC ii
  exact FP2x930.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f3⟩⟩,⟨⟨f4,f6⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,MX⟩,⟨Pt,ZO⟩⟩,⟨⟨OO,RF⟩,⟨Vu,Z9⟩⟩⟩⟩,⟨⟨⟨Qb,⟨Rm,yQ⟩⟩,⟨⟨XJ,Xc⟩,⟨WH,kG⟩⟩⟩,⟨⟨⟨tH,f44⟩,⟨Sp,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f2:0<=b:=OC bn
  have f3:0<=v:=OC vn
  have f4:0<=(-1)*i+(-1)*v+(1):=OC iv
  have f5:0<=e:=OC en
  have f6:0<=(-1)*e+(1):=OC eu
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have Mv:0<=z:=OC zn
  have Qf:0<=g+(-4)*(g/4):=OC gd
  have Rc:0<=(-1)*g+(4)*(g/4):=OC gd
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have Ko:0<=k+(-1)*r+w+z+(-1)*u:=OC ord
  have Om:0<=(-1)*k+r+(-1)*w+(-1)*z+u:=OC ord
  have RF:0<=D+(1):=OC lo
  have Uw:0<=u+D+(-2)*(u/2):=OC lo
  have Xt:0<=(-1)*u+(2)*(u/2)+(1):=OC ii
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have f29:(0<=i+r+(-1)*w \/(0<=(2)*i+r+(-1)*e+(-2)*w+(2)*g \/0<=(10)*i+(8)*r+(-4)*e+(-10)*w+(8)*g+(4))):=OC ml
  have Rm:0<=g+(-4):=OC ge
  have XJ:0<=(-1)*z:=OC zz
  have Zc:0<=(-1)*v+e:=OF ve iv ii en
  have Xc:0<=r+(-1)*g:=OC X4
  have WH:(0<=r+w+(-2)*g \/0<=i+r+(-2)*g):=OC X4
  have kG:(0<=i+r+(-1)*w \/0<=(-1)*r+(-1)*w+(2)*g+a):=OC X4
  have tH:(0<=i+r+(-1)*w \/0<=r+w+(-2)*g+(-1)*a):=OC X4
  have f40:0<=i+(2)*r+(-1)*w:=OC X4
  have f41:(0<=(-1)*v \/0<=a+(-1)):=OE vm ii iv
  have qG:(0<=(-1)*v \/0<=(-1)*a+(1)):=OE vm ii iv
  have XW:0<=i+y:=OC mi0
  have f44:(0<=(-1)*g \/(0<=(-1)*r+(2) \/(0<=(-1)*e \/(0<=a+(-2) \/(0<=i+(-1) \/0<=y+(-2)))))):=OE mi1 ii eu
  have f46:(0<=(-1)*g \/(0<=(-1)*r+(2) \/(0<=(-1)*e \/(0<=a+(-1) \/(0<=i+(-1) \/0<=y+(-3)))))):=OF mi2 eu an ii
  have Oy:(0<=e+(-1) \/(0<=i+(-1) \/(0<=(-1)*a+(1) \/(0<=a+(-3) \/0<=y+(-2))))):=OE mi3 en ii
  have ZE : 0 <= (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  have Sp:(0<=(-1)*i \/0<=i+(-1)):=OC ii
  have f50:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have f51:(0<=(-1)*(u/2) \/0<=(u/2)+(-1)):=OC ii
  have f52:(0<=(-1)*k+(2) \/0<=k+(-3)):=OC ii
  have f53:(0<=(-1)*w+(4) \/0<=w+(-5)):=OC ii
  have f54:(0<=(-1)*(u/2)+(1) \/0<=(u/2)+(-2)):=OC ii
  have f55:(0<=(-1)*((r-e)/2)+(2) \/0<=((r-e)/2)+(-3)):=OC ii
  have f56:(0<=(-1)*(g/4)+(1) \/0<=(g/4)+(-2)):=OC ii
  have f57:(0<=(-1)*w+(5) \/0<=w+(-6)):=OC ii
  have f58:(0<=(-1)*(a/2) \/0<=(a/2)+(-1)):=OC ii
  have f59:(0<=(-1)*k+(3) \/0<=k+(-4)):=OC ii
  have f60:(0<=(-1)*w+(7) \/0<=w+(-8)):=OC ii
  have f62:(0<=(-1)*((r-e)/2)+(1) \/0<=((r-e)/2)+(-2)):=OC ii
  have f63:(0<=(-1)*e \/0<=e+(-1)):=OC ii
  have f64:(0<=(-1)*v \/0<=v+(-1)):=OC ii
  exact FP2x931.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨Pt,ZO⟩,⟨Mv,Qf⟩⟩⟩⟩,⟨⟨⟨Rc,⟨OO,Ko⟩⟩,⟨Om,⟨RF,Uw⟩⟩⟩,⟨⟨Xt,⟨Vu,f29⟩⟩,⟨⟨Rm,XJ⟩,⟨Zc,Xc⟩⟩⟩⟩⟩,⟨⟨⟨⟨WH,⟨kG,tH⟩⟩,⟨f40,⟨f41,qG⟩⟩⟩,⟨⟨XW,⟨f44,f46⟩⟩,⟨⟨Oy,ZE⟩,⟨Sp,f50⟩⟩⟩⟩,⟨⟨⟨f51,⟨f52,f53⟩⟩,⟨f54,⟨f55,f56⟩⟩⟩,⟨⟨f57,⟨f58,f59⟩⟩,⟨⟨f60,f62⟩,⟨f63,f64⟩⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f6:0<=(-1)*e+(1):=OC eu
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have f9:0<=r:=OC rn
  have MX:0<=i+k:=OC ki
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Rm:0<=g+(-4):=OC ge
  have Xc:0<=(-1)*k+r+(-1)*w:=OC Wu
  have ZC:0<=i+r+(-1)*g+D:=OC Wu
  have Sc:0<=i+y:=OC mi0
  have f50 : 0 <= (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  have f51:(0<=(-1)*((r-e)/2)+(-1) \/0<=((r-e)/2)):=OC ii
  have f52:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  exact FP2x932.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f6,f7⟩⟩,⟨⟨f8,f9⟩,⟨MX,⟨Pt,ZO⟩⟩⟩⟩,⟨⟨⟨OO,Vu⟩,⟨Rm,Xc⟩⟩,⟨⟨ZC,Sc⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=OC ii
  have f1:0<=i+(-1)*b:=OC bi
  have f2:0<=b:=OC bn
  have f3:0<=v:=OC vn
  have f4:0<=(-1)*i+(-1)*v+(1):=OC iv
  have f5:0<=e:=OC en
  have f6:0<=(-1)*e+(1):=OC eu
  have f7:0<=(-1)*r+e+(2)*((r-e)/2):=OC er
  have f8:0<=r+(-1)*e+(-2)*((r-e)/2):=OC er
  have Pt:0<=(3)*i+(-1)*b+(-4)*v+(2)*k+(-1)*w:=OC so
  have ZO:0<=a:=OC an
  have Mv:0<=z:=OC zn
  have Qf:0<=g+(-4)*(g/4):=OC gd
  have Rc:0<=(-1)*g+(4)*(g/4):=OC gd
  have OO:0<=(-1)*g+(8)*(g/8)+(4):=OC gd
  have Ko:0<=k+(-1)*r+w+z+(-1)*u:=OC ord
  have Om:0<=(-1)*k+r+(-1)*w+(-1)*z+u:=OC ord
  have RF:0<=D+(1):=OC lo
  have Uw:0<=u+D+(-2)*(u/2):=OC lo
  have Xt:0<=(-1)*u+(2)*(u/2)+(1):=OC ii
  have PA:0<=a+(-2)*(a/2):=OC an
  have Vu:0<=(-1)*a+(2)*(a/2)+(1):=OC an
  have Rm:0<=g+(-4):=OC ge
  have XJ:0<=(-1)*z:=OC zz
  have Zc:0<=(-1)*v+e:=OF ve iv ii en
  have Xc:0<=r+w+(-2)*g+(-1)*a:=OC high
  have WH:0<=(-1)*r+(-1)*w+(2)*g+a:=OC high
  have ZC:0<=i+(-4)*v+(2)*r+(-1)*w:=OC high
  have kG:0<=(5)*i+(4)*r+(-2)*e+(-5)*w+(4)*g+(2):=OC high
  have tH:(0<=(-1)*v \/0<=a+(-1)):=OE high ii iv
  have f40:(0<=(-1)*v \/0<=(-1)*a+(1)):=OE high ii iv
  have XW:0<=i+y:=OC mi0
  have f44:(0<=(-1)*g \/(0<=(-1)*r+(2) \/(0<=(-1)*e \/(0<=a+(-2) \/(0<=i+(-1) \/0<=y+(-2)))))):=OE mi1 ii eu
  have Sc:(0<=(-1)*g \/(0<=(-1)*r+(2) \/(0<=(-1)*e \/(0<=a+(-2) \/(0<=(-1)*a \/0<=y+(-2)))))):=OD mi1 eu
  have f46:(0<=(-1)*g \/(0<=(-1)*r+(2) \/(0<=(-1)*e \/(0<=a+(-1) \/(0<=i+(-1) \/0<=y+(-3)))))):=OF mi2 eu an ii
  have Oy:(0<=e+(-1) \/(0<=i+(-1) \/(0<=(-1)*a+(1) \/(0<=a+(-3) \/0<=y+(-2))))):=OE mi3 en ii
  have ZE : 0 <= (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  have Sp:(0<=(-1)*((r-e)/2)+(2) \/0<=((r-e)/2)+(-3)):=OC ii
  have f50:(0<=(-1)*i \/0<=i+(-1)):=OC ii
  have f51:(0<=(-1)*(a/2)+(-1) \/0<=(a/2)):=OC ii
  have f52:(0<=(-1)*((r-e)/2)+(1) \/0<=((r-e)/2)+(-2)):=OC ii
  have f53:(0<=(-1)*(u/2) \/0<=(u/2)+(-1)):=OC ii
  have f54:(0<=(-1)*k+(2) \/0<=k+(-3)):=OC ii
  have f55:(0<=(-1)*w+(4) \/0<=w+(-5)):=OC ii
  have f56:(0<=(-1)*(g/4)+(1) \/0<=(g/4)+(-2)):=OC ii
  have f57:(0<=(-1)*(u/2)+(1) \/0<=(u/2)+(-2)):=OC ii
  have f58:(0<=(-1)*w+(5) \/0<=w+(-6)):=OC ii
  have f59:(0<=(-1)*(a/2) \/0<=(a/2)+(-1)):=OC ii
  have f60:(0<=(-1)*k+(3) \/0<=k+(-4)):=OC ii
  have f61:(0<=(-1)*w+(7) \/0<=w+(-8)):=OC ii
  have f62:(0<=(-1)*e \/0<=e+(-1)):=OC ii
  have f63:(0<=(-1)*b \/0<=b+(-1)):=OC ii
  have f64:(0<=(-1)*((r-e)/2) \/0<=((r-e)/2)+(-1)):=OC ii
  have f65:(0<=(-1)*k+(1) \/0<=k+(-2)):=OC ii
  have f66:(0<=(-1)*(g/8) \/0<=(g/8)+(-1)):=OC ii
  have f67:(0<=(-1)*(g/4)+(2) \/0<=(g/4)+(-3)):=OC ii
  have f68:(0<=(-1)*((r-e)/2)+(4) \/0<=((r-e)/2)+(-5)):=OC ii
  have f69:(0<=(-1)*(u/2)+(7) \/0<=(u/2)+(-8)):=OC ii
  exact FP2x933.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,Pt⟩⟩,⟨⟨ZO,Mv⟩,⟨Qf,Rc⟩⟩⟩⟩,⟨⟨⟨OO,⟨Ko,Om⟩⟩,⟨⟨RF,Uw⟩,⟨Xt,PA⟩⟩⟩,⟨⟨⟨Vu,Rm⟩,⟨XJ,Zc⟩⟩,⟨⟨Xc,WH⟩,⟨ZC,kG⟩⟩⟩⟩⟩,⟨⟨⟨⟨tH,⟨f40,XW⟩⟩,⟨⟨f44,Sc⟩,⟨f46,Oy⟩⟩⟩,⟨⟨ZE,⟨Sp,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩,⟨⟨⟨f55,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,f61⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,f69⟩⟩⟩⟩⟩⟩
theorem Ox3 (ft:Frame 2 0 i b v k r e w g a z u n D) (mid:AZh i v k r e w g a):
 0<=(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(a-a%2)+(72998217)*D+(16003566)*(g-g%8)+(45016047)*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,X4|Wu|high⟩
 .have mt:=mth g0
  have mz:¬(r=1/\ w=1):=fun p=>msm g0 p.1 p.2
  have U:0<=i:=OC ii
  have A:0<=b:=OC bn
  have y:i+v<=1:=OC iv
  have W:0<=e:=OC en
  have Uf:e<=1:=OC eu
  have Un:0<=r:=OC rn
  have Uo:0<=k+i:=OC ki
  have B:4*v-3*i+b<=2*k-w:=OC so
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=OC er
  have P:0<=a:=OC an
  have V:1*(u-z)<=k-r+w/\ k-r+w<=1*(u-z):=OD ord zd
  have d:-1<=D:=OC lo
  have Ua:2*((u-z)/2)-(u-z)<=D:=OD lo zd
  have t:2*((u-z)/2)<=(u-z)/\ (u-z)<=2*((u-z)/2)+1:=OD ii zd
  have Ug:a+2*g-2*w<=k \/r-2*w<=2*k:=OC sh
  have f:0<=g/\ g<=0:=OC g0
  have m:w<=r+i:=OC wi
  have S:v<=0 \/2<=r/\ w<=0:=OF z3 vn ii iv
  have L:r-k-w<=1*D \/k-r+w<=1*D:=OC zl
  have q:r<=0 \/2<=r \/w<=0 \/2<=w:=OC mz
  have s:8*(g/8)<=g/\ g<=8*(g/8)+4:=OC gd
  have H:2*(a/2)<=a/\ a<=2*(a/2)+1:=OC an
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*0 <= 0:=by clear * - KG g0;simp only [g0,lt_self_iff_false,if_false] at KG;omega
  exact AMY 36 6 [b,e,w,r,i,k,a,g,u,z,D,v,(g/8),(a/2),((r-e)/2),(0:ℤ),(0:ℤ),((u-z)/2)] [(_p OX),_q0,_q1,_q2,(LF (_m 2 ADV) QX),_q3,(OM (LF (_s (_s OK Qh) Os) (_m 1 Xr)) (LF (_a (_s Qh OK) Os) (_m 1 Xr))),(_p QX),(LF (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 QN)) (_m 30548997 OX)) (_m (-149454771) Xw)) (_m 72998221 Qh)) (_m 54000008 OK)) (_m 18998218 OB)) (_m (-16003566) Os)) (_m (-72998215) SQ)) (_m 13008915 (_m 2 ADV))) (_m 72998217 Xr)) (_m 16003566 (_m 8 lA))) (_m 45016047 (_n 0))) (_n 0)),(OM (LF Xw (_n 0)) (oG (LF (_n 2) OK) (LF Os (_n 0)))),(_p QN),(LF (_s (_m 2 AMz) (_s Rw UC)) Xr),(LF OB (_n 1)),_q5,(_p OK),(_p (_a Qh QN)),(LF (_m 1 (_s Rw UC)) (_a (_s Qh OK) Os)),(LF (_a (_s Qh OK) Os) (_m 1 (_s Rw UC))),(_p OB),(LF (_n (-1)) Xr),(_p SQ),(LF SQ (_n 0)),(LF Os (_a OK QN)),(OM (LF OK (_n 0)) (OM (LF (_n 2) OK) (OM (LF Os (_n 0)) (LF (_n 2) Os)))),(LF (_m 8 lA) SQ),_q4,(LF (_m 2 AMz) (_s Rw UC)),(LF (_s Rw UC) (_a (_m 2 AMz) (_n 1))),(LF (_a QN Xw) (_n 1))] (_J 13 (_J 6 (_C 12 (-1) (_W 0x39640a7) (_C 13 (-1) (_W 0x212dc25) (_C 11 0 (_W 0xc743fd93606340095b0f431edede54e0f3e6c22cee9f3684878f25b64878f22d84a459dd496c81211677521ba3a44808d8) (_J 9 (_Z 31 9) (_W _hK))))) (_C 12 (-1) (_W 0x39640a7) (_C 17 (-1) (_C 14 0 (_C 13 (-1) (_W 0x2131c25) (_W 0xe340097b604878f27df11e383d0c7b7f7cfd6a2f704d6d7d1b7ca8e86c8b3f96a13eb13ef4b1b3902cfe5a84f822ceea477dc878f27b604743fd95f040c43f1af8)) (_W 0x2405f7e9ef92627cd2f7c2f5662f37843797e01f22b82a4d8f815c152997e138bcb836864ea95cdf2d0ca3f39ed93e0805e6c880befd3be669fb21db025854140f8)) (_C 14 0 (_J 23 (_C 17 0 (_C 13 (-1) (_W 0x2133c25) (_W 0x38d0025eda90f1e076c1e863dbfbe2389028feb6643c793db290f1e06d86f519c06c88fbcf0d3e521e3c0db021ae98a8f9c811f79e1a7c0f23ada1bf04743fd95f040c43f1af8)) (_W _hL)) (_J 23 (_W 0x1087e0ae09e2) (_J 23 (_C 13 (-1) (_W 0x2131c25) (_W 0x38d0025ed990f1e076c1e863dbfbe2389028feb6643c793db290f1e06d86f519c06c88fbcf0d3e521e3c0db021ae98a8f9c811f79e1a7c0f23ada1bf04743fd95f040c43f1af8)) (_W 0xda972c4b64989f34bdf0a2f6fccdc1ad90a6c7c8ae0a9313ea390be4a0d0bf9a0f820179b02b82a4d8f83e0805e6d2d4b962362772c695b025eecb7cf8)))) (_W (MH _hL 498 0x230659822e918133dc11 75 0x7272869f03139435900d3688fe00b18133dc01d318ba90a400644cb227c1c763c3001ebc2fc401e4ae63001)))))) (_J 6 (_C 12 (-1) (_W 0x39640a7) (_C 13 (-1) (_W 0x212dc25) (_C 11 0 (_W 0xc743fd53606340095b0f431edede54e0f346c22ceea33684878f25b64878f36db459dd4d6c851677521b8103a4480cd8) (_J 9 (_Z 31 9) (_W _hK))))) (_C 12 (-1) (_W 0x39640a7) (_C 17 (-1) (_W (KB (KB (KB _hL 498 0xf99571c01) 382 0x2f99571c01) 234 0x5f32ae3804000000001)) (_C 13 (-1) (_W 0x212fc25) (_C 11 0 (_W _hM) (_J 9 (_Z 32 9) (_W (KB _hM 84 0x294e00e2d8f7f114b696b22dc3cb75805ea68ab451cb5f19cb572202a6c4e9085c73e855cd2b2a62a56622114f1e10080421cc77))))))))) 29 ⟨A,B,C.1,C.2,H.1,H.2,L,P,Q,S,U,Ua,Uf,Ug,Un,Uo,V.1,V.2,W,d,f.1,f.2,m,q,s.1,s.2,t.1,t.2,y⟩ (by decide+kernel)
 .have gpos:0<g:=by omega
  have U:0<=i:=OC ii
  have A:0<=b:=OC bn
  have Uq:b<=i:=OC bi
  have j:0<=v:=OC vn
  have y:i+v<=1:=OC iv
  have W:0<=e:=OC en
  have Uf:e<=1:=OC eu
  have Un:0<=r:=OC rn
  have Uo:0<=k+i:=OC ki
  have B:4*v-3*i+b<=2*k-w:=OC so
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=OC er
  have P:0<=a:=OC an
  have Ub:0<=z:=OC zn
  have Ur:z<=4*(z/4)/\ 4*(z/4)<=z:=OC zd
  have V:1*u<=z+k-r+w/\ z+k-r+w<=1*u:=OC ord
  have d:-1<=D:=OC lo
  have Ua:2*(u/2)-u<=D:=OC lo
  have t:2*(u/2)<=u/\ u<=2*(u/2)+1:=OC ii
  have Ug:a+2*g-2*w<=k \/r-2*w<=2*k:=OC sh
  have f:4<=g:=OD ge gd
  have m:4*(g/4)<=g/\ g<=4*(g/4):=OC gd
  have Uc:0<=z/\ z<=0:=OC zz
  have S:v<=e:=OF ve ii iv en
  have E:g<=r:=OC X4
  have L:2*g<=w+r \/2*g-i<=r:=OC X4
  have q:w<=r+i \/w<=2*g+a-r/\ 2*g+a-r<=w:=OC X4
  have s:w<=2*r+i:=OC X4
  have H:8*(g/8)<=g/\ g<=8*(g/8)+4:=OC gd
  have Q:2*(a/2)<=a/\ a<=2*(a/2)+1:=OC an
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e <= 0:=by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  exact AMY 35 6 [b,e,w,r,i,k,a,g,u,z,D,v,(g/8),(a/2),((r-e)/2),(u/2),(g/4),(0:ℤ),(z/4)] [(_p OX),_q0,_q1,_q2,(LF SQ OK),(LF (_m 8 lA) SQ),_q4,(OM (LF (_m 2 SQ) (_a Os OK)) (LF (_s (_m 2 SQ) QN) OK)),(_p QX),(LF (_m 2 ADV) QX),_q3,(LF Xw OB),(_p QN),(LF (_s (_m 2 AHv) Rw) Xr),(_p UC),(_p UC),(LF UC (_n 0)),(LF OB (_n 1)),_q5,(_p OK),(_p (_a Qh QN)),(LF OX QN),(LF UC (_m 4 ANp)),(LF (_m 4 ANp) UC),(LF (_m 1 Rw) (_a (_s (_a UC Qh) OK) Os)),(LF (_a (_s (_a UC Qh) OK) Os) (_m 1 Rw)),(_p OB),(LF (_n (-1)) Xr),(LF (_n 4) SQ),(_p Xw),(LF (_m 4 AIy) SQ),(LF SQ (_m 4 AIy)),_q6,(OM (LF Os (_a OK QN)) (oG (LF Os (_s (_a (_m 2 SQ) QX) OK)) (LF (_s (_a (_m 2 SQ) QX) OK) Os))),(LF Os (_a (_m 2 OK) QN)),(LF (_m 2 AHv) Rw),(LF Rw (_a (_m 2 AHv) (_n 1))),(LF (_a QN Xw) (_n 1))] (_J 18 (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_W 0x109de1047) (_C 15 0 (_C 1 0 (_C 4 0 (_W _hN) (_C 5 0 (_W 0x5ba21f890089e09e60808) (_W _hO))) (_W _hP)) (_J 33 (_C 16 1 (_C 14 1 (_W 0x211dc15c19c22) (_C 11 0 (_W 0x2c73375cda8b3ba916c0c68012b6090f1de5baa9c1e68d803f459dd486c3f459dd486d22ceea43611677535b055dc7f6dcf431ed5c9b2d5ac3644878ef1b0103a4480cd8) (_W (KB _hL 75 0x89053d833e060cb3045f051076f47b3f0aa973d518c8b3a32474da67904e58821cc706dc9745f956b91ac064391bb17711de52f01b4752a5760f42c49fa2042602e4ae63001)))) (_W 0x294111c19c19c22)) (_C 10 (-1) (_C 5 2 (_C 4 0 (_W 0x25050108be90303f10238800) (_W _hQ)) (_C 14 1 (_W 0x2121c15c19c22) (_C 16 1 (_C 11 0 (_W (KB _hO 153 0xdde5208059d3c764037b49b9d001d5d2530001958ff803a01b35168d6ff071ef6c6b0e76a6156fa1ef9ca7baca62a469c4b)) (_W (KB _hL 75 0x89053d833e0a31020adf030eae733b0f0aa973d518c8b3a32474da67904e58821cc706dc9745f956b91ac064391bb17711de52f01b4752a5760f42c49fa2042602e4ae63001))) (_W 0x29c111c19c19c22)))) (_W _hR))))) (_C 16 1 (_W 0x260cb2ed6f8202fbf4f7f3460cb2ed36c570549b1f03a81f3caf87e4e2f2e0dd134fd9147c2f5662f360f820179b2ca3f39ed94c4f9a56d080befd3be669fb21db025854140f8) (_W (KB _hP 154 0x239b39aa6f97fcf33d6c167a3fbd53ba3e5020abf5ca242d6aebb8cc01c93e213d4d5fc2653362b3e4d5d3e808cd3646948e01ef9c000523b61101)))) (_J 33 (_W _hS) (_C 13 0 (_C 14 1 (_W 0x2119c15c19c22) (_W _hT)) (_W (MH _hR 299 0x17fcf32d0edd618e371b6c8ce8f47a754b5ebe01 149 0x2000000001))))) (_W 0xb58a0b2cba3e0570549b1f1a52347ad87e4e2f2e0dd337f96c6c2f5662f360f820179b2ca3f39ed81017dfa77c2627cd2b7269fb21db025854140f8)) (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_W 0x109de1047) (_J 33 (_C 15 0 (_C 1 0 (_C 4 0 (_W _hN) (_C 15 (-1) (_W (KB _hN 62 0x184092c9d007)) (_C 10 (-1) (_C 5 0 (_W 0x25000e287f50303f10238800) (_W (MH _hO 330 0x264664c900be8fc318001958ff80079d8eb00147a5cc501 153 0xa469c4b))) (_W (KB _hR 218 0xd5610584049f6c8ce8f47a4a5c21e201ad481bd38af))))) (_W _hP)) (_C 14 1 (_W 0x211bc15c19c22) (_C 11 0 (_W 0x1c73375d6c88b3ba91be0c68012db090f1de6dde01c9c26c043f8b3ba916c3f8b3ba916d459dd48b615383d09b0abb8feedb365ab586c0f431edb6c90f1de5b090748901ad8) (_W _hU)))) (_C 5 2 (_C 15 0 (_C 1 0 (_C 4 0 (_W (KB _hN 85 0x1)) (_C 5 0 (_W 0x849024a1fd404a720000) (_W (MH _hO 330 0x64664c900be8fc318081958ff80079d8eb00147a5cc501 153 0xa469c4b)))) (_W (KB _hP 468 0x1))) (_C 4 0 (_W 0x2c848236d88b3ba916c54e0f34b646340095b0fc589f7a50d842c2b776c9e863dc3651677521b0fd1677521b48b3ba90def431ed5cbc8eb683695383cd9b0e406676d8) (_W (KB _hQ 500 0x30000000007)))) (_C 16 1 (_C 14 1 (_W 0x211fc15c19c22) (_C 11 0 (_W (KB _hO 153 0xdde5208059d3c764017b49b9d001d5d2530001958ff803a01b35168d6ff071ef6c6b0e76a6156fa1ef9ca7baca62a469c4b)) (_W (MH _hR 190 0x366cfdbcd87fcf33d6c3155a4b3de4ae813f6bf3e2b240a4e2c3807585356324cca71953c983213 74 0x6000000003)))) (_W 0x296111c19c19c22))))) (_C 16 1 (_C 15 (-2) (_C 13 (-1) (_W 0x109fe1047) (_W (KB _hU 185 0x37a971c5b5cdaaef09a52b7799dd2f9d70c0c5502fc5e1b5000000000812dae6d495a4a4adf0bb312b4c3e8e08f407))) (_W (KB _hL 75 0x29c5e5c2d828c4082b7c0c196608bf0557d5439732eaa85ef28a2223e8be3ec9a80ed0995861fd0efe312beff4f832424ec13e1c4f4f8644cb227c4000000003fa2042602e4ae63001))) (_W (KB _hP 154 0x239b39aa6f97fcf33d6c167a3fbd53ba3e5020abf5ca242d6aebb8cc01c93e213d4d5fc2653362b3e4d5d3e808cd3646948e01ef9c000523b61101)))) (_J 33 (_W _hS) (_C 13 0 (_C 14 1 (_W 0x2119c15c19c22) (_W _hT)) (_W (MH _hR 299 0x17fcf32d0edd618e371b6c8ce8f47a754b5ebe01 149 0x2000000001))))) (_W 0xc58b905095be0686cbed5f17c453f6d87e4e2f2e0dd459dd326c581422cb6129c01c5b294e00e2d815c152a07c2dc95c9b72a7079d5b02b11ed26f8))) 38 ⟨A,B,C.1,C.2,E,H.1,H.2,L,P,Q.1,Q.2,S,U,Ua,Ub,Uc.1,Uc.2,Uf,Ug,Un,Uo,Uq,Ur.1,Ur.2,V.1,V.2,W,d,f,j,m.1,m.2,o,q,s,t.1,t.2,y⟩ (by decide+kernel)
 .have gpos:0<g:=by omega
  have U:0<=i:=OC ii
  have A:0<=b:=OC bn
  have j:0<=v:=OC vn
  have y:i+v<=1:=OC iv
  have W:0<=e:=OC en
  have B:4*v-3*i+b<=2*k-w:=OC so
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=OC er
  have P:0<=a:=OC an
  have V:1*u<=z+k-r+w/\ z+k-r+w<=1*u:=OC ord
  have Ua:2*(u/2)-u<=D:=OC lo
  have t:2*(u/2)<=u/\ u<=2*(u/2)+1:=OC ii
  have f:4<=g:=OD ge gd
  have m:4*(g/4)<=g/\ g<=4*(g/4):=OC gd
  have Uc:0<=z/\ z<=0:=OC zz
  have S:v<=e:=OF ve ii iv en
  have E:k<=r-w/\ r-w<=k:=OC Wu
  have L:g-1*D<=r+i:=OC Wu
  have q:u<=0/\ 0<=u/\ 1<=n:=OC Wu
  have s:a+2*g-w-r<=1*n \/2*g-r-i<=2*n:=OC Wu
  have H:8*(g/8)<=g/\ g<=8*(g/8)+4:=OC gd
  have Q:2*(a/2)<=a/\ a<=2*(a/2)+1:=OC an
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e <= 0:=by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  exact AMY 36 6 [b,e,w,r,i,k,a,g,u,z,D,v,(g/8),(a/2),((r-e)/2),(u/2),(g/4),(0:ℤ),(0:ℤ),n] [(_p OX),_q0,_q1,_q2,(LF Qh (_s OK Os)),(LF (_s OK Os) Qh),(LF (_m 8 lA) SQ),_q4,(LF (_s SQ (_m 1 Xr)) (_a OK QN)),(_p QX),(LF (_m 2 ADV) QX),_q3,(LF Xw OB),(_p QN),(LF (_s (_m 2 AHv) Rw) Xr),(_p UC),(LF UC (_n 0)),(LF (_m 1 Rw) (_a (_s (_a UC Qh) OK) Os)),(LF (_a (_s (_a UC Qh) OK) Os) (_m 1 Rw)),(_p OB),(LF (_n 4) SQ),(_p Xw),(LF (_m 4 AIy) SQ),(LF SQ (_m 4 AIy)),_q6,(LF Rw (_n 0)),(_p Rw),(LF (_n 1) AW1),(OM (LF (_s (_s (_a QX (_m 2 SQ)) Os) OK) (_m 1 AW1)) (LF (_s (_s (_m 2 SQ) OK) QN) (_m 2 AW1))),(LF (_m 2 AHv) Rw),(LF Rw (_a (_m 2 AHv) (_n 1))),(LF (_a QN Xw) (_n 1))] (_J 28 (_C 15 (-1) (_W 0x21230d7) (_C 13 (-1) (_W 0x1095e104f) (_C 14 0 (_W (KB _hM 76 0x26b097cdc3433e07f41d645672dab353f73e641da5eaf9a4a7b20836ec466cf4ad863fd4b0fefb923fcd30599)) (_C 19 5 (_C 5 1 (_C 5 0 (_C 14 1 (_C 4 0 (_W 0x949504674906f08400) (_C 5 (-1) (_W 0x9685144fa906f08400) (_W _hV))) (_W 0x8416944fa906f08400)) (_C 14 1 (_C 11 0 (_W (KB _hV 214 0x98f0a48010afef6a001622467038000000007f38e6660143eadf122e7)) (_W 0x1ca290a292e608400)) (_C 16 1 (_W _hW) (_W _hX)))) (_C 14 1 (_W 0xb409ec1b613f38cadb4f82017ad88ed6989f35ede4fce3446c7e9a3ed36c570549b1f0989f34ad9268d4026d1a04f60b61cb736a1b020910382f8) (_C 16 1 (_W 0x50fc58bcdf0389b5986f8120a7b067d3e0805eb60ae0a9365fc2b82a4d8f86810fc58bc7c4715c1526c7c13e5e6c63e084eaf3f9f8989f34ada1f109456c7136b30b64b4fc17db17dd48f0d8) (_W (KB _hM 74 0x17a18ff76e2538038b607a0d6999f2ea1f13811a8c386fd4127858a81625dc03babed91bfdc5c2040501c8e1b2823d2df297e1ef9dd5407))))) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_W 0x951484674906f08400) (_C 5 (-1) (_W 0x9685144fa906f08400) (_W (KB _hV 259 0x1564932418f2b7c435e709657fb5bf5e62ba4eaa35bbe3c99)))) (_W 0x1c9290a292e608400)) (_W 0x8416144fa906f08400)) (_C 11 0 (_C 5 1 (_C 14 1 (_W (KB _hV 214 0x588919c036ac2280001622467030000000007f38e6660143eadf122e7)) (_C 16 1 (_W (KB _hW 483 0x1000000003)) (_W (KB _hX 367 0x300000003)))) (_W _hY)) (_W (KB _hM 74 0xaf88a7eb6d29c01c5b03d0d2c79a523a18347c26cb188facfa5171c98225dc03babed91bfd2af3546501c8e1b2823d2df297e18e1a08807)))))))) (_C 15 (-1) (_W 0x21230d7) (_C 13 (-1) (_W 0x1095e104f) (_C 14 0 (_W (KB _hM 76 0x26b097cdc3433e07f41d645672dab353f73e641da5eaf9a4a7b20836ec466cf4ad863fd4b0fefb923fcd30599)) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_W 0x951404674906f08400) (_C 19 2 (_W (KB _hM 76 0x114fc4ab17d0b72572abec499097403db24a7003b106fbc9a56daea8f370d444ed8ee9c69343d6d947aa8614809fe6901cf9b3fe07801)) (_C 5 (-1) (_W 0x9685144fa906f08400) (_W (KB _hV 259 0x156493241872b7c435e709657fb5bf5e62ba4faa35bbe3c99))))) (_W 0x1c9280a292e608400)) (_W 0x8415944fa906f08400)) (_C 11 0 (_C 5 1 (_C 14 1 (_W (KB _hV 214 0x588919c036ac2280001622467028000000007f38e6660143eadf122e7)) (_C 16 1 (_W (KB _hW 482 0x2000000001)) (_W (KB _hX 366 0x600000001)))) (_W (KB _hY 429 0x1))) (_W (KB _hM 74 0xaf88a7eb6929c01c5b03d0d2c79a523a18347c26cb188facfa5171c98225dc03babed91bfd2af3546501c8e1b2823d2df297e18e1a08807)))))))) 32 ⟨A,B,C.1,C.2,E.1,E.2,H.1,H.2,L,P,Q.1,Q.2,S,U,Ua,Uc.1,Uc.2,V.1,V.2,W,f,j,m.1,m.2,o,q.1,q.2.1,q.2.2,s,t.1,t.2,y⟩ (by decide+kernel)
 .have gpos:0<g:=by omega
  have U:0<=i:=OC ii
  have A:0<=b:=OC bn
  have j:0<=v:=OC vn
  have y:i+v<=1:=OC iv
  have W:0<=e:=OC en
  have Uf:e<=1:=OC eu
  have B:4*v-3*i+b<=2*k-w:=OC so
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=OC er
  have P:0<=a:=OC an
  have Ub:0<=z:=OC zn
  have V:1*u<=z+k-r+w/\ z+k-r+w<=1*u:=OC ord
  have d:-1<=D:=OC lo
  have Ua:2*(u/2)-u<=D:=OC lo
  have t:2*(u/2)<=u/\ u<=2*(u/2)+1:=OC ii
  have f:4<=g:=OD ge gd
  have m:4*(g/4)<=g/\ g<=4*(g/4):=OC gd
  have Uc:0<=z/\ z<=0:=OC zz
  have S:v<=e:=OF ve ii iv en
  have E:w<=2*g+a-r/\ 2*g+a-r<=w:=OC high
  have L:w<=2*r+i-4*v:=OC high
  have Up:5*w<=4*g+4*r-2*e+5*i+2:=OC high
  have q:v<=0 \/a<=1/\ 1<=a:=OE high ii iv
  have s:8*(g/8)<=g/\ g<=8*(g/8)+4:=OC gd
  have H:2*(a/2)<=a/\ a<=2*(a/2)+1:=OC an
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e <= 0:=by clear * - KG gpos;simp only [if_pos gpos] at KG;omega
  obtain Uj|Uj:=lt_or_ge ((r-e)/2) 2
  .obtain Ud|Ud:=lt_or_ge (u/2) 3
   .obtain F|F:=lt_or_ge (a/2) 0
    .linarith only[F,P,H]
    .obtain O|O:=lt_or_ge e 1
     .linarith only[Uj,O,C,P,f,E,L,j,y]
     .obtain G|G:=lt_or_ge ((r-e)/2) 1
      .linarith only[G,C,P,f,E,L,j,y,Uf]
      .obtain K|K:=lt_or_ge k 3
       .obtain M|M:=lt_or_ge (u/2) 2
        .linarith only[Uj,F,O,M,A,C,P,Ub,V,d,t,f,E,s,j,Q,B]
        .obtain N|N:=lt_or_ge (g/4) 2
         .linarith only[F,O,G,K,M,N,A,C,V,d,Ua,m,Uc,s,j,Q,B]
         .linarith only[Uj,Ud,N,A,C,P,Ub,V,t,m,E,j,y,Uf,B]
       .obtain q|q:=q
        .linarith only[Uj,Ud,F,O,K,U,A,C,P,Ub,V,d,t,E,q,s,Q]
        .linarith only[Uj,Ud,K,C,Ub,V,t,f,E,q,Uf]
   .linarith only[Uj,Ud,A,C,P,V,Ua,Uc,E,L,Up,s,H,j,Q,Uf,B]
  .obtain Ud|Ud:=lt_or_ge (u/2) 2
   .obtain F|F:=lt_or_ge (a/2) 0
    .linarith only[F,P,H]
    .obtain O|O:=lt_or_ge k 3
     .obtain G|G:=lt_or_ge (u/2) 1
      .obtain K|K:=lt_or_ge ((r-e)/2) 3
       .obtain M|M:=lt_or_ge e 1
        .obtain N|N:=lt_or_ge i 1
         .linarith only[G,K,M,N,A,C,P,Ub,V,t,f,E,j,B]
         .obtain T|T:=lt_or_ge k 1
          .linarith only[T,K,M,A,C,P,f,E,j,y,B]
          .linarith only[T,F,G,K,M,N,A,C,P,Ub,V,d,t,S,E,s,Q]
        .linarith only[Uj,F,G,M,U,A,C,P,Ub,V,d,t,E,s,j,Q,B]
       .obtain M|M:=lt_or_ge (g/4) 2
        .linarith only[F,K,M,U,A,C,P,d,m,S,E,s,Q,W,B]
        .linarith only[F,O,G,M,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      .obtain K|K:=lt_or_ge (g/4) 2
       .obtain M|M:=lt_or_ge i 1
        .linarith only[Uj,F,O,G,M,A,C,P,V,Ua,Uc,E,s,j,Q,W,B]
        .linarith only[Uj,G,K,M,A,C,V,d,Ua,m,Uc,S,E,s,H,Q,W,B]
       .linarith only[F,O,K,A,P,d,m,E,s,j,Q,y,W,B]
     .obtain q|q:=q
      .obtain K|K:=lt_or_ge (g/4) 2
       .linarith only[Ud,F,O,K,U,A,P,Ub,V,d,t,m,S,E,q,s,Q]
       .linarith only[Ud,F,K,U,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      .obtain K|K:=lt_or_ge ((r-e)/2) 3
       .linarith only[Ud,F,O,K,U,A,C,Ub,V,d,t,f,E,q,s,Q,B]
       .obtain M|M:=lt_or_ge (g/4) 2
        .linarith only[F,O,K,M,U,A,C,d,m,S,E,s,H,Q,B]
        .linarith only[Ud,F,M,U,A,Ub,V,d,t,m,E,q,s,j,Q,W,B]
   .obtain F|F:=lt_or_ge (a/2) 1
    .obtain O|O:=lt_or_ge (g/4) 2
     .linarith only[Uj,Ud,F,O,U,A,C,V,Ua,m,Uc,S,E,s,H,Q,W,B]
     .obtain G|G:=lt_or_ge (g/8) 1
      .linarith only[O,G,m,s]
      .obtain K|K:=lt_or_ge ((r-e)/2) 4
       .obtain M|M:=lt_or_ge (u/2) 4
        .linarith only[O,G,K,M,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
        .obtain N|N:=lt_or_ge ((r-e)/2) 3
         .linarith only[O,G,N,A,C,P,d,m,E,L,Up,H,j,Q,B]
         .obtain T|T:=lt_or_ge (g/4) 3
          .obtain l|l:=lt_or_ge (a/2) 0
           .linarith only[l,P,H]
           .linarith only[T,l,G,N,U,A,C,P,d,m,S,E,Q,W,B]
          .linarith only[T,G,K,A,C,P,d,m,E,L,H,j,Q,Uf,B]
       .obtain M|M:=lt_or_ge (g/4) 3
        .linarith only[G,K,M,U,A,C,P,d,m,S,E,H,Q,W,B]
        .obtain N|N:=lt_or_ge ((r-e)/2) 6
         .obtain T|T:=lt_or_ge (u/2) 5
          .linarith only[T,G,M,N,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
          .obtain l|l:=lt_or_ge (a/2) 0
           .linarith only[l,P,H]
           .obtain Ue|Ue:=lt_or_ge ((r-e)/2) 5
            .obtain Uh|Uh:=lt_or_ge (u/2) 7
             .linarith only[l,Ue,Uh,G,M,A,C,P,Ub,V,d,t,m,E,j,Q,y,B]
             .obtain Um|Um:=lt_or_ge i 1
              .obtain Ui|Ui:=lt_or_ge (g/8) 2
               .obtain Uk|Uk:=lt_or_ge e 1
                .obtain Ul|Ul:=lt_or_ge (u/2) 8
                 .linarith only[Ue,Um,Uk,Ul,M,A,C,P,Ub,V,t,m,E,j,B]
                 .linarith only[l,Ue,Uk,Ul,U,A,C,P,V,Ua,Uc,E,L,s,j,Q,B]
                .linarith only[l,Ui,Uk,K,U,A,C,P,d,E,L,s,Q,B]
               .linarith only[l,Ue,Um,Ui,A,C,P,d,E,L,Up,s,Q,B]
              .obtain Ui|Ui:=lt_or_ge e 1
               .obtain Uk|Uk:=lt_or_ge (g/8) 2
                .obtain Ul|Ul:=lt_or_ge k 7
                 .linarith only[l,Uh,Ul,G,K,A,C,P,V,Ua,Uc,E,j,Q,y,W,B]
                 .linarith only[l,Um,Uk,Ul,K,A,C,d,S,L,s,Q,W]
                .linarith only[l,Ue,Ui,Uk,A,C,P,d,E,L,s,j,Q,B]
               .linarith only[l,Um,Ui,K,A,C,P,d,E,L,s,j,Q,B]
            .obtain Uh|Uh:=lt_or_ge (g/4) 4
             .linarith only[l,Ue,Uh,U,A,C,P,d,m,S,E,s,Q,W,B]
             .linarith only[l,Uh,N,U,A,C,P,d,m,E,L,s,j,Q,B]
         .obtain T|T:=lt_or_ge (g/4) 4
          .linarith only[T,N,U,A,C,P,d,m,S,E,s,H,Q,W,B]
          .obtain l|l:=lt_or_ge (g/8) 2
           .linarith only[T,l,m,s]
           .obtain Ue|Ue:=lt_or_ge (g/4) 5
            .linarith only[l,Ue,N,U,A,C,P,d,m,S,E,H,Q,W,B]
            .obtain Uh|Uh:=lt_or_ge ((r-e)/2) 8
             .obtain Um|Um:=lt_or_ge (u/2) 12
              .linarith only[l,Ue,Uh,Um,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
              .obtain Ui|Ui:=lt_or_ge (a/2) 0
               .linarith only[Ui,P,H]
               .obtain Uk|Uk:=lt_or_ge ((r-e)/2) 7
                .linarith only[l,Ue,Ui,Uk,A,C,P,d,m,E,L,Up,j,Q,B]
                .obtain Ul|Ul:=lt_or_ge (g/4) 6
                 .linarith only[Ui,Uk,Ul,U,A,C,P,d,m,S,E,s,Q,W,B]
                 .linarith only[Uh,Ui,Ul,A,C,P,d,m,E,L,Up,s,j,Q,B]
             .linarith only[Uh,U,A,C,P,d,E,L,s,H,j,Q,W,B]
    .obtain O|O:=lt_or_ge (g/4) 2
     .linarith only[Uj,F,O,U,A,C,d,m,S,E,s,H,Q,W,B]
     .linarith only[F,O,U,A,d,m,S,E,Up,s,H,Q,W,B]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma RTF (st:YC i b v k r e w) (an:0<=a) (cn:0<=c) (Wd:(k-r+w)%8=0) (wi:w<=r+i):
  0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first | omega | grind -ring
lemma RTG (st:YC i b v k r e w) (an:0<=a) (g8:8<=g) (dv8:g%8=0) (Wf:c=g-g%16)
  (Wd:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2):
  0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have W2:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:8<=g:=by omega
 have ex2:g%16<=8:=by omega
 by_contra! KG
 by_cases bc0:(k-r+w)/8<=1
 .by_cases bc1:(r-e)/2<=2<;>omega
 have bc1:(g)/16<=0:=by omega
 have bc2:3<=(r-e)/2:=by omega
 by_cases bc3:v<=0
 .by_cases bc4:k<=10<;>omega
 by_cases bc4:r<=8<;>omega
end
section
end
section
end
section
lemma RTH (st:YC i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (wi:w<=r+i):
  0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e<=r:=by omega
 have ia:i<=1:=by omega
 have az:0<=a-a%2:=by omega
 have cn:0<=c:=by omega
 grind -ring
lemma RTI (st:YC i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w<=2*r+i) (wp:5*w<=4*g+4*r-2*e+5*i+2):
  0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have W2:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:0<=c:=by omega
 have ex2:g%8<=4:=by omega
 by_contra! KG
 by_cases bc0:(r-e)/2<=0
 .have bc1:(g)/4<=0:=by omega
  by_cases bc2:e<=0<;>omega
 by_cases bc1:r<=2
 .by_cases bc2:(g)/4<=0<;>omega
 by_cases bc2:(g)/8<=0
 .by_cases bc3:(k-r+w)/2<=2
  .have bc4:1<=(g)/4:=by omega
   by_cases bc5:i<=0
   .have bc6:2<=(r-e)/2:=by omega
    have bc7:3<=k:=by omega
    by_cases bc8:v<=0<;>omega
   have bc6:k<=1:=by omega
   by_cases bc7:(k-r+w)/2<=1<;>omega
  by_cases bc4:w<=5
  .have bc5:1<=v:=by omega
   have bc6:5<=k:=by omega
   have bc7:(k-r+w)/2<=3:=by omega
   by_cases bc8:(r-e)/2<=1<;>omega
  by_cases bc5:i<=0
  .have bc6:2<=(r-e)/2:=by omega
   have bc7:2<=3*r-2*g-a:=by omega
   by_cases bc8:r<=4
   .have bc9:1<=(a)/2:=by omega
    have CeJ:(k-r+w)/2<=3:=by omega
    by_cases CeK:v<=0<;>omega
   have bc9:2<=(a)/2:=by omega
   have CeJ:3<=3*r-2*g-a:=by omega
   have CeK:(r-e)/2<=2:=by omega
   have C0A:k<=5:=by omega
   by_cases DHX:v<=0<;>omega
  have bc6:1<=(a)/2:=by omega
  by_cases bc7:(r-e)/2<=1
  .by_cases bc8:w<=6<;>omega
  have bc8:3<=k:=by omega
  by_cases bc9:(k-r+w)/2<=3<;>omega
 have bc3:4<=(r-e)/2:=by omega
 have bc4:9<=r:=by omega
 by_cases bc5:(g)/8<=1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
private def K8:ZR ->ℤ
 | .one=>1
 | _=>0
private def LI:ZR ->ℤ
 | .exception=>1
 | _=>0
private theorem Q9 {kind:ZR} {x:L} (AGx:BYj D x kind):
 uem D x=K8 kind/\ u5m (EGB D) x=LI kind:=by
 have rep:uem D x=u5m (fun i=>D.k i=1) x:=by
  have e:x∈ui8 D↔x∈uwH (fun i=>D.k i=1):=by
   unfold ui8 uwH
   simp only[Finset.mem_map,Finset.mem_filter]
   constructor
   .rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
   .rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
  simp only[uem,u5m,e]
 rw [rep]
 cases AGx with
 | Apr away=>rw[Jt9 _ _ away,Jt9 _ _ away];exact ⟨rfl,rfl⟩
 | high i h two reg=>rw[DKP _ _ _ h,DKP _ _ _ h];simp [two,reg,K8,LI]
 | exception i h ZJ=>rw[DKP _ _ _ h,DKP _ _ _ h];simp [ZJ.1,ZJ,K8,LI]
 | one i h val=>rw[DKP _ _ _ h,DKP _ _ _ h];simp [val,EGB,K8,LI]
 | zero i h val=>rw[DKP _ _ _ h,DKP _ _ _ h];simp [val,EGB,K8,LI]
 | three i h val=>rw[DKP _ _ _ h,DKP _ _ _ h];simp [val,EGB,K8,LI]
theorem OpB (data:A.AFC B r) (input:AaX A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (x:L):
  let i:=oM D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.AY2)
  let AE9:=2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))
  let AeD:=ord x (ext (A.AHp B))
  let g:=ord x (ext (KT (A.WT B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (KT (D.gj 2)))
  let c:=uf0 j J x
  let mid:=ord x (ext (KT (D.gj 1)))-ord x (ext (KT LY))
  (j=0 ->0<=613*AE9-512*AeD-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid)/\
  (j=1 ->0<=154*k+491*AE9-237*AeD-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a)/\
  (j=2 ->(∃ f:EL,rho data=f^2) ->0<=43*k+42*AE9-18*AeD-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 obtain ⟨_,ai,av⟩:=AGx.site_values
 let n:=data.pointNumbers x m
 change AIk kind n at pr
 have st:=u6G data input AGx pr
 have hoG:=uk9 j J Jn x
 dsimp only at hoG
 rw[<-lB] at hoG
 let c:=uf0 j J x
 let g:=n.Np
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=hoG.2.1
 have cg:c=H*(g/H-g/H%2):=hoG.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.Xq+n.RE
 let w:=n.Np-n.W4
 have hr:=(uod pr).1
 have XC:n.Bra=2*w-r:=by
  have:=pr.XC
  have ph:=pr.BJv
  dsimp only[r,w]; clear * - hr this ph;omega
 have cases:w<=r+i\/(w=2*n.Np+n.leading-r/\w<=2*r+i/\
   5*w<=4*n.Np+4*r-2*n.RE+5*i+2):=by
  by_cases hw:w<=r+i
  .exact Or.inl hw
  right
  have gp:0<n.Np:=by
   by_contra! h
   have hh:=pr.Awx
   have:=(ul6 pr (OD h hh)).2.2.2.1
   dsimp only[r,w,i] at hw; clear * - this hw;omega
  have cl:n.ABa<n.Np:=by
   by_contra! h
   have aux:=(unb pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw; clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=ukb pr gp cl
  have sh:n.BQf=r-w:=by
   have:=pr.Cfw;have hh:=pr.BJv
   dsimp only[r,w]; clear * - this hh gc hr;omega
  have W1:w=2*n.Np+n.leading-r:=by
   have hp:=pr.CCq
   have hh:=pr.Cwn
   have hq:=pr.DO5
   have hk: -i<=n.tE:=st.k
   dsimp only[i,w,r] at hw sh ⊢; clear * - hp hh hq hk hw sh;omega
  have qi:0<=i/\i<=1:=by have:=st.ii;have hv:=st.vn;have hi:=st.iv;unfold i;omega
  have bound:w-i<=n.AGU:=by
   have hp:=pr.CLx
   dsimp only[r,w,i] at hw XC qi ⊢; clear * - hp qc hw qi XC rg;omega
  have lim:w<=2*r+i:=by
   have:=pr.CQ7
   unfold r at *; clear * - this bound qc;omega
  refine ⟨W1,lim,?_⟩
  have KX:=pr.B84
  have hcf:=pr.umD
  have hD:=pr.AmH
  have hsf:=pr.Zd
  have hml:=pr.Avg
  have Abb:=pr.CQ7
  have F1j:4*n.AXk i<=2*r-n.AGU+2:=by
   unfold lI.AXk lI.ATJ
   dsimp only[i,r] at hml ⊢
   exact OE Abb hml qc
  dsimp only[w,r,i] at KX F1j bound ⊢
  clear * - KX hcf hD hsf F1j bound gc;omega
 have an:=pr.BL8
 have gn:=pr.Awx
 have Py:
   (j=0 ->0<=613*r-512*n.RE-700*w+44*(n.leading-n.leading%2)+788*c+1000*i+184*uem D x-1000*kind.threeCredit+300*n.middle)/\
   (j=1 ->0<=154*n.tE+491*r-237*n.RE-418*w+54*(n.leading-n.leading%2)+191*c+1000*i-154*uem D x-783*kind.threeCredit+21*n.leading):=by
  have sr:=st.so
  have rn:=st.rn
  have kn:=st.k
  obtain ⟨ob,ex⟩:=Q9 AGx
  rw [ob] at sr
  rw [ob]
  dsimp only [r,w,i,g] at cases dg cg
  constructor
  .intro hj
   subst j
   have keep:n.Np%1=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.Np-n.Np%2:=OD cg dg
   rw [eq]
   cases kind
   .exact Sm740exterior.row n pr keep sr rn kn cases
   .exact Sm740high.row n pr keep sr rn kn cases
   .exact Sm740exception.row n pr keep sr rn kn cases
   .exact Sm740three.row n pr keep sr rn kn cases
   .exact Sm740one.row n pr keep sr rn kn cases
   .exact Sm740zero.row n pr keep sr rn kn cases
  .intro hj
   subst j
   have keep:n.Np%2=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.Np-n.Np%4:=OD cg dg
   rw [eq]
   cases kind
   .have aux:=Sm741exterior.row n pr keep sr rn kn cases;have aa:=pr.BL8;clear * - aux aa;dsimp only [K8,ZR.lowAllowance,ZR.threeCredit,r,w,i];omega
   .have aux:=Sm741high.row n pr keep sr rn kn cases;have aa:=pr.BL8;clear * - aux aa;dsimp only [K8,ZR.lowAllowance,ZR.threeCredit,r,w,i];omega
   .have aux:=Sm741exception.row n pr keep sr rn kn cases;have aa:=pr.GRP rfl;clear * - aux aa;dsimp only [K8,ZR.lowAllowance,ZR.threeCredit,r,w,i];omega
   .have aux:=Sm741three.row n pr keep sr rn kn cases;have aa:=pr.BL8;clear * - aux aa;dsimp only [K8,ZR.lowAllowance,ZR.threeCredit,r,w,i];omega
   .have aux:=Sm741one.row n pr keep sr rn kn cases;have aa:=pr.BL8;clear * - aux aa;dsimp only [K8,ZR.lowAllowance,ZR.threeCredit,r,w,i];omega
   .have aux:=Sm741zero.row n pr keep sr rn kn cases;have aa:=pr.BL8;clear * - aux aa;dsimp only [K8,ZR.lowAllowance,ZR.threeCredit,r,w,i];omega
 refine ⟨Py.1,Py.2,?_⟩
 .intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  .exact RTH st an gn lg h
  have ord:=EqF data x m pr
  have fn:f≠0:=by intro z;apply CW2 data;rw[hf,z,zero_pow (by decide)]
  rw[hf,Vj x fn] at ord
  have hoD:=uk9 2 e en x
  dsimp only at hoD
  rw[<-Zm] at hoD
  have dz:n.kU%4=0:=hoD.2.1
  change (↑(2:ℕ):ℤ)*ubQ.ord x f=n.kU+n.tE-r+w at ord
  have ev:(n.tE-r+w)%2=0:=OD dz ord
  exact RTI st an gn lg dg ev wm wc wp
end
section
set_option maxHeartbeats 4500000
variable {i b v k r e w g a z u n D M tw:ℤ}
theorem Ogp (ng:g=4→e=1) (ft:Frame 2 0 i b v k r e w g a z u n D):
 0≤8*e-2*g+3*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at gd cs
 rcases cs with h|h
 · have:=h.1
   omega
 have:=h.1
 omega
namespace C78x132
variable {i b v k r e w g a z u n D M tw H t xx yn:ℤ}
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(MF 9 (MF 4 (MF 2 CkR (MF 3 _ku _kE)) (MF 6 (MF 5 _kI DdF) FON)) (MF 14 (MF 11 (MF 10 (Ni FxJ) DRh) (MF 12 (Ni (PY (MS MR (KR (KR (KR _kF DG4) BpZ) Bdb)) FxK)) (MF 13 Czb A8Y))) (MF 16 (MF 15 (Ni (PY (MS MR (KR FN8 Adm)) (MS MR (KR DG0 Adm)))) (Ni (MS MR (KR (KR (KR (KR (KR (KR Hnz _kA) _kP) Hn0) D4w) D4x) AOO)))) (MF 17 EcM (MF 18 DqJ Czf)))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 14 (KA 16 (KA 17 (BE 668299 0x31c000cf32400f800820) (BE 668042 0x3380852701140110)) (BE 664203 0x7e02129c48007e01824)) (KA 11 (KA 16 (KA 18 (BE 668299 0xe780a7a1058460620) (BE 524939 0xdf0499240416a210)) (BE 664458 0xfc0938248506006048)) (KA 16 (BE 664458 0x3c0048827198806048) (BE 664458 0xfc00488709d0806048)))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(MF 11 (MF 5 (MF 2 CkR (MF 3 EKv (MF 4 _ku _kI))) (MF 8 (MF 6 Bf6 (MF 7 D4y DqK)) (MF 9 FxQ (MF 10 (Ni EK4) DRh)))) (MF 17 (MF 14 (MF 12 Byo (MF 13 (Ni (MS MR B2A)) (Ni (PY (MS MR DRi) (MS MR (KR DRZ BpZ)))))) (MF 15 (Ni EK5) (MF 16 (Ni Hnw) EcK))) (MF 20 (MF 18 (Ni (PY Hnp (MS MR (KR _kQ Bh4)))) (MF 19 CHu (Ni ExK))) (MF 21 (Ni BPT) (MF 22 EK6 (Ni (PY (MS MR (KR (KR (Uy (-2) Arz) Aw8) AOO)) (MS MR (KR (Uy 2 Arz) A7X)))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private def Zu:=BE 394122 0x4c1658822051c38
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 13 (KA 15 (KA 16 (BE 524940 0xb4421172499152c718) (KA 17 (KA 18 Zu (BE 656011 0x60f095ab1c3a5283e11)) (KA 19 (BE 525194 0x259012e5e215161c30) (KA 20 (BE 668556 0xe7f8404f8261350682e3860) (KA 21 (BE 524939 0xc01720575c926454b01) (KA 18 Zu (KA 22 (BE 263304 0x480004032007) (BE 263049 0x18832aa40b01)))))))) (BE 668300 0x808e7f384c4e8685ce30)) (BE 533130 0x67e6122604240)) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(MF 5 (MF 2 (MF 1 EKv _ku) (MF 3 Bf6 (MF 4 DqK DRh))) (MF 7 (MF 6 Byo EcB) (MF 8 (Ni (MS MR _ky)) (MF 9 (Ni (MS MR (KR (KR DRZ CkS) Adm))) (Ni EK5)))))
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (.sum 14 10 0x204a810203a00c802a0082019004600a000) h (by decide+kernel)

end P2
namespace P3
private def Xo:Lean.RArray ugQ.Lh:=(MF 22 (MF 11 (MF 5 (MF 2 _kj (MF 3 EKu (MF 4 EKv FOT))) (MF 8 (MF 6 _ku (MF 7 D42 DdF)) (MF 9 Czd (MF 10 Bf6 _kW)))) (MF 16 (MF 13 (MF 12 D4n D4y) (MF 14 DqK (MF 15 FxQ (Ni FxJ)))) (MF 19 (MF 17 (Ni EK4) (MF 18 DRh BkW)) (MF 20 Byo (MF 21 EcB DqA))))) (MF 33 (MF 27 (MF 24 (MF 23 (Ni (MS MR Fxb)) (Ni Fxc)) (MF 25 Fxd (MF 26 (Ni HoA) (Ni EK5)))) (MF 30 (MF 28 (Ni ExK) (MF 29 CHu EcN)) (MF 31 FxU (MF 32 (Ni Hnw) EK6)))) (MF 39 (MF 36 (MF 34 (Ni (PY ExH ExI)) (MF 35 (Ni Hn3) D40)) (MF 37 EcK (MF 38 FxW (Ni (PY (MS MR (KR _ke AOO)) (MS MR _kf)))))) (MF 42 (MF 40 (Ni (PY HnP (MS MR A7X))) (MF 41 (Ni Hn4) (Ni D41))) (MF 43 (Ni Gjo) (MF 44 (Ni (PY FOI FxZ)) ExJ))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 27 (KA 28 (KA 29 (BE 533389 0x3198441d1fb04945e7e0158) (BE 525197 0x78912040022b1f297864c48)) (BE 668556 0x18260881a4f9ed431d1bc22)) (KA 30 (KA 31 (KA 32 (KA 33 (KA 34 (KA 36 (KA 37 (BE 803724 0x7f3d5450751c5dcd0e34677822) (BE 132483 0x20491)) (BE 533389 0xf94121345cb1c000d3873)) (KA 38 (KA 35 (BE 668559 0x124410808d47517001d401850eb3b) (KA 29 (BE 668560 0x2645149a47517001d401850e305b33b) (BE 132484 0x43d08))) (KA 36 (BE 394127 0x3924d0d46008806104d1e02) (BE 803726 0x30ff2a18144a966967e0409d10588004f)))) (BE 398471 0x58042f814093)) (KA 29 (KA 39 (KA 28 (KA 40 (KA 41 (KA 36 (KA 37 (KA 42 (BE 668559 0x4e3e02ba3c8c203aa04e304344f10108) (BE 398474 0x7974883f582317c02)) (BE 132483 0x20491)) (BE 938892 0x612ff7c8800399cc7000fde2c348278)) (KA 43 (BE 398221 0x8802fba1d1ccd53193e030) (KA 36 (BE 803727 0x1d893dee1d03814e8c9010a038c8778c2) (BE 799631 0x29137ff3b40a8b04e99408a749b64088)))) (BE 394126 0x3017e10cc608888e080d3030)) (BE 263053 0xe92206e806108702)) (KA 44 (BE 668560 0x270806747517001d401850e305b3382288) (BE 668560 0x544c03f41cc19461021409c100098060))) (KA 28 (KA 34 (BE 803471 0x76d2d71060453bdeb5c39275aa6009a9) (KA 18 (BE 533392 0x1f16224389e30c304ac3e2199088) (BE 668560 0x1b8b86493c578c1c3026b06e485620d8))) (BE 397963 0x5a200b97808c0049c2)))) (BE 803724 0x9423667e163fcf8a79e0000fd8218)) (KA 29 (BE 668557 0x60e48f93e572ece0a962c9fc42) (BE 799629 0x151481e29e58c4c1c119914452)))) h (by decide+kernel)

end P3
theorem run (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (sp:2*w<=r+2*i∨w+e<=r+g+i)
 (va:v=1→a=1)
 (mm:Mid72 i k r e w g a M)
 :0<=11*i-2*b-4*v+5*k+4*r+e-w-5*g+5*D+(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 let G:=g/4
 let Pm:=z/4
 have gg:g=4*G:=OC gd
 have zo:z=4*Pm:=OC zd
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,v0⟩⟩
 ·have x0 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo g0;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo g0;omega
  have x2 : 0 ≤ (e) := by clear * - en ii iv vn en eu rn an gg zo g0;omega
  have x3 : 0 ≤ (r) := by clear * - rn ii iv vn en eu rn an gg zo g0;omega
  have x4 : 0 ≤ (i)+(k) := by clear * - ki ii iv vn en eu rn an gg zo g0;omega
  have x5 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo g0;omega
  have x6 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo g0;omega
  have x7 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo g0;omega
  have x8 : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo g0;omega
  have x9 : 0 ≤ (D)+1 := by clear * - lo ii iv vn en eu rn an gg zo g0;omega
  have KW : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have LH : (0 ≤ (k)+2*(w)+(-8)*(G)+(-1)*(a) ∨ 0 ≤ 2*(k)+(-1)*(r)+2*(w)) := by clear * - sh ii iv vn en eu rn an gg zo g0;omega
  have LS : 0 ≤ (-1)*(G) := by clear * - g0 ii iv vn en eu rn an gg zo g0;omega
  have LU : 0 ≤ (i)+(r)+(-1)*(w) := by clear * - wi ii iv vn en eu rn an gg zo g0;omega
  have Kp : (0 ≤ (k)+(-1)*(r)+(w)+(D) ∨ 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(D)) := by clear * - zl ii iv vn en eu rn an gg zo g0;omega
  have KN : 0 ≤ (-11)*(i)+2*(b)+4*(v)+(-5)*(k)+(-4)*(r)+(-1)*(e)+(w)+20*(G)+(-5)*(D)+(-8)*((G/2))+(-1) := by clear * - KG ii iv vn en eu rn an gg zo g0;omega
  have La : (0 ≤ ((G/2)) ∨ 0 ≤ (-1)*((G/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Ku : (0 ≤ (v)+(-1) ∨ 0 ≤ (-1)*(v)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have KV : (0 ≤ ((r/2))+(-1) ∨ 0 ≤ (-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  exact P0.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.leaf (k)))) (.branch 6 (.branch 5 (.leaf (r)) (.leaf (e))) (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (Pm)) (.leaf (u))) (.branch 12 (.leaf (n)) (.leaf (D)))) (.branch 15 (.branch 14 (.leaf (M)) (.leaf ((r/2)))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))))) ⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,⟨LS,LU⟩⟩⟩,⟨⟨Kp,KN⟩,⟨La,⟨Ku,KV⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo ge;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo ge;omega
  have x2 : 0 ≤ (v) := by clear * - vn ii iv vn en eu rn an gg zo ge;omega
  have x3 : 0 ≤ (e) := by clear * - en ii iv vn en eu rn an gg zo ge;omega
  have x4 : 0 ≤ (i)+(k) := by clear * - ki ii iv vn en eu rn an gg zo ge;omega
  have x5 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo ge;omega
  have x6 : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-4)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have x7 : 0 ≤ (k)+(-1)*(r)+(w)+4*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have x8 : 0 ≤ (u)+(D)+(-2)*((u/2)) := by clear * - lo ii iv vn en eu rn an gg zo ge;omega
  have x9 : 0 ≤ (-1)*(u)+2*((u/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KW : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have LH : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo ge;omega
  have LS : 0 ≤ (r)+(-4)*(G) := by clear * - gr ii iv vn en eu rn an gg zo ge;omega
  have LU : (0 ≤ (r)+(w)+(-8)*(G) ∨ 0 ≤ (i)+(r)+(-8)*(G)) := by clear * - X4 ii iv vn en eu rn an gg zo ge;omega
  have Kp : 0 ≤ (-11)*(i)+2*(b)+4*(v)+(-5)*(k)+(-4)*(r)+(-3)*(e)+(w)+20*(G)+(-5)*(D)+(-8)*((G/2))+(-1) := by clear * - KG ii iv vn en eu rn an gg zo ge;omega
  have KN : (0 ≤ (w)+(-4) ∨ 0 ≤ (-1)*(w)+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have La : (0 ≤ (G)+(-2) ∨ 0 ≤ (-1)*(G)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ku : (0 ≤ (w)+(-5) ∨ 0 ≤ (-1)*(w)+4) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KV : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KL : (0 ≤ (D) ∨ 0 ≤ (-1)*(D)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MI : (0 ≤ (r)+(-5) ∨ 0 ≤ (-1)*(r)+4) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MU : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MJ : (0 ≤ (-2)*(Pm)+((u/2))+(-1) ∨ 0 ≤ 2*(Pm)+(-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  exact P1.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.leaf (k)))) (.branch 6 (.branch 5 (.leaf (r)) (.leaf (e))) (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (Pm)) (.leaf (u))) (.branch 12 (.leaf (n)) (.leaf (D)))) (.branch 15 (.branch 14 (.leaf (M)) (.leaf ((r/2)))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))))) ⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,⟨LS,LU⟩⟩,⟨Kp,⟨KN,La⟩⟩⟩,⟨⟨Ku,⟨KV,KL⟩⟩,⟨MI,⟨MU,MJ⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (v) := by clear * - vn ii iv vn en eu rn an gg zo ge;omega
  have x1 : 0 ≤ (e) := by clear * - en ii iv vn en eu rn an gg zo ge;omega
  have x2 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo ge;omega
  have x3 : 0 ≤ (k)+(-1)*(r)+(w)+4*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have x4 : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x5 : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo ge;omega
  have x6 : 0 ≤ (-1)*(Pm) := by clear * - zz ii iv vn en eu rn an gg zo ge;omega
  have x7 : 0 ≤ (u) := by clear * - un ii iv vn en eu rn an gg zo ge;omega
  have x8 : 0 ≤ (i)+(r)+(-4)*(G)+(D) := by clear * - lg ii iv vn en eu rn an gg zo ge;omega
  have x9 : 0 ≤ (-11)*(i)+2*(b)+4*(v)+(-5)*(k)+(-4)*(r)+(-3)*(e)+(w)+20*(G)+(-5)*(D)+(-8)*((G/2))+(-1) := by clear * - KG ii iv vn en eu rn an gg zo ge;omega
  exact P2.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.leaf (k)))) (.branch 6 (.branch 5 (.leaf (r)) (.leaf (e))) (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (Pm)) (.leaf (u))) (.branch 12 (.leaf (n)) (.leaf (D)))) (.branch 15 (.branch 14 (.leaf (M)) (.leaf ((r/2)))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))))) ⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,x6⟩,⟨x7,⟨x8,x9⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x1 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo ge;omega
  have x2 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo ge;omega
  have x3 : 0 ≤ (v) := by clear * - vn ii iv vn en eu rn an gg zo ge;omega
  have x4 : 0 ≤ (-1)*(i)+(-1)*(v)+1 := by clear * - iv ii iv vn en eu rn an gg zo ge;omega
  have x5 : 0 ≤ (e) := by clear * - en ii iv vn en eu rn an gg zo ge;omega
  have x6 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo ge;omega
  have x7 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x8 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x9 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo ge;omega
  have KW : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo ge;omega
  have LH : 0 ≤ (Pm) := by clear * - zn ii iv vn en eu rn an gg zo ge;omega
  have LS : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-4)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have LU : 0 ≤ (k)+(-1)*(r)+(w)+4*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have Kp : 0 ≤ (u)+(D)+(-2)*((u/2)) := by clear * - lo ii iv vn en eu rn an gg zo ge;omega
  have KN : 0 ≤ (D)+1 := by clear * - lo ii iv vn en eu rn an gg zo ge;omega
  have La : 0 ≤ (-1)*(u)+2*((u/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ku : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KV : (0 ≤ (-1)*(v) ∨ 0 ≤ (a)+(-1)) := by clear * - va vn ii iv vn en eu rn an gg zo ge;omega
  have KL : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo ge;omega
  have MI : 0 ≤ (-1)*(Pm) := by clear * - zz ii iv vn en eu rn an gg zo ge;omega
  have MU : 0 ≤ (-1)*(v)+(e) := by clear * - ve vn ii iv vn en eu rn an gg zo ge;omega
  have MJ : 0 ≤ (r)+(w)+(-8)*(G)+(-1)*(a) := by clear * - wm ii iv vn en eu rn an gg zo ge;omega
  have MD : 0 ≤ (-1)*(r)+(-1)*(w)+8*(G)+(a) := by clear * - wm ii iv vn en eu rn an gg zo ge;omega
  have Mq : 0 ≤ (i)+(-4)*(v)+2*(r)+(-1)*(w) := by clear * - wv ii iv vn en eu rn an gg zo ge;omega
  have NJ : 0 ≤ 5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+16*(G)+2 := by clear * - wp ii iv vn en eu rn an gg zo ge;omega
  have Ms : 0 ≤ (-11)*(i)+2*(b)+4*(v)+(-5)*(k)+(-4)*(r)+(-3)*(e)+(w)+20*(G)+(-5)*(D)+(-8)*((G/2))+(-1) := by clear * - KG ii iv vn en eu rn an gg zo ge;omega
  have Lr : (0 ≤ (D) ∨ 0 ≤ (-1)*(D)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have NP : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Nb : (0 ≤ ((r/2))+(-2) ∨ 0 ≤ (-1)*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Nk : (0 ≤ (k)+(-2) ∨ 0 ≤ (-1)*(k)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have OV : (0 ≤ (w)+(-4) ∨ 0 ≤ (-1)*(w)+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have PK : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have O9 : (0 ≤ (r)+(-3) ∨ 0 ≤ (-1)*(r)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have RG : (0 ≤ ((u/2))+(-3) ∨ 0 ≤ (-1)*((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ri : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have TU : (0 ≤ (G)+(-2) ∨ 0 ≤ (-1)*(G)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have TG : (0 ≤ ((G/2))+(-1) ∨ 0 ≤ (-1)*((G/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have VE : (0 ≤ (b)+(-1) ∨ 0 ≤ (-1)*(b)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have VX : (0 ≤ ((u/2))+(-1) ∨ 0 ≤ (-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xa : (0 ≤ ((u/2))+(-2) ∨ 0 ≤ (-1)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xd : (0 ≤ (k)+(-4) ∨ 0 ≤ (-1)*(k)+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xk : (0 ≤ (k)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(k)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have pQ : (0 ≤ (a)+(-2) ∨ 0 ≤ (-1)*(a)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have sN : (0 ≤ ((r/2))+(-3) ∨ 0 ≤ (-1)*((r/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  exact P3.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.leaf (k)))) (.branch 6 (.branch 5 (.leaf (r)) (.leaf (e))) (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (Pm)) (.leaf (u))) (.branch 12 (.leaf (n)) (.leaf (D)))) (.branch 15 (.branch 14 (.leaf (M)) (.leaf ((r/2)))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))))) ⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,LS⟩,⟨LU,⟨Kp,KN⟩⟩⟩,⟨⟨La,⟨Ku,KV⟩⟩,⟨KL,⟨MI,MU⟩⟩⟩⟩⟩,⟨⟨⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩,⟨⟨Lr,⟨NP,Nb⟩⟩,⟨Nk,⟨OV,PK⟩⟩⟩⟩,⟨⟨⟨O9,⟨RG,Ri⟩⟩,⟨TU,⟨TG,VE⟩⟩⟩,⟨⟨VX,⟨Xa,Xd⟩⟩,⟨Xk,⟨pQ,sN⟩⟩⟩⟩⟩⟩
end C78x132
namespace C78x140
variable {i b v k r e w g a z u n D M tw H t xx yn:ℤ}
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(MF 23 (MF 11 (MF 5 (MF 2 CkR (MF 3 FOT (MF 4 D42 _kE))) (MF 8 (MF 6 DdF (MF 7 Czd Bf6)) (MF 9 _kW (MF 10 D4y DqK)))) (MF 17 (MF 14 (MF 12 DRh (MF 13 (Ni Fxj) DG8)) HnD) (MF 20 (MF 18 FOC (MF 19 (Ni EK8) (Ni D44))) (MF 21 (Ni Gjt) (MF 22 HoH (Ni (MS MR (KR (KR (KR (KR (KR (KR (KR (KR ExL (Uy 3 _ks)) FOW) Bvb) A4Q) ExM) EK2) A7Y) AOO)))))))) (MF 35 (MF 29 (MF 26 (MF 24 (Ni EcQ) (MF 25 (Ni EcO) EcM)) (MF 27 (Ni DRl) (MF 28 (Ni FOU) Czf))) (MF 32 (MF 30 (Ni (PY (MS MR (KR _kP A9M)) (MS MR (KR _kQ BB5)))) (MF 31 CHu (Ni B5w))) (MF 33 (Ni (PY (MS MR (KR (KR Arz BbV) BB5)) (MS MR (KR (KR Fw3 CNf) A9M)))) (MF 34 (Ni (PY (MS MR (KR Arz BbV)) (MS MR (KR (KR Fw3 CNf) AOO)))) (Ni Fxf))))) (MF 41 (MF 38 (MF 36 DqL (MF 37 (Ni DG7) (Ni (PY (MS MR (KR _kP BLN)) (MS MR (KR _kQ BZG)))))) (MF 39 DqJ (MF 40 (Ni D41) Bde))) (MF 44 (MF 42 D40 (MF 43 (Ni (PY (MS MR (KR Bvc AOO)) (MS MR CrT))) (Ni (PY (MS MR (KR (KR _kv AhY) AOO)) (MS MR (KR _kw BPU)))))) (MF 45 (Ni (PY (MS MR (KR (KR _kv _kQ) AOO)) (MS MR (KR _kw _kP)))) (MF 46 (Ni Gjq) EK6))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 25
private abbrev lld:=BE 529293
private abbrev lle:=BE 529037
private def Zu:=BE 132227 0x684b
private def ddb:=BE 132484 0xc41003
private def ddc:=BE 132227 0x6868
private def ddd:=lld 0x16be60289c41e4b12b5868
private def dde:=BE 664463 0x17a8ff382059c9f0f948b424e331e8
private def ddf:=BE 533390 0x10016be5009241e45863c30
private def V6:=BE 529038 0x85df60a65e801792c72e64
private def ddh:=BE 132228 0xd2843
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 18 (KA 23 (KA 24 (KM (lle 0x1f164144d87a005e4b1d0) Zu) ddb) ddc) (KA 18 (KA 23 (KM (KA 26 (KA 27 (KA 17 (KA 28 ddd (BE 132228 0x82166)) (KA 29 (KA 30 (KA 31 (BE 533389 0x463f94038521e455306878) (KA 32 (BE 668559 0x13840819be480183cb8838296850) dde)) (lld 0x40efe602814a43c94b400)) (lld 0x27f30140a125e4b438b8c8))) (KA 33 (BE 533390 0x7ec3e500514981e43465820) (KA 17 (KA 28 ddd (BE 529296 0xfc8c3e600398dc4c3c88ec9048)) (BE 1410 0x131)))) (KA 17 (KA 34 (BE 533133 0x600fe3ea04885d7a00469ae74) (KA 35 (BE 533133 0x18c023fa81224f4005f49b10) (lle 0x1c0471f60a0b3d002f499e44))) (lld 0x21f30140a125e4b438b8c8))) Zu) ddc) (KA 18 (KA 23 (KM (KA 37 (KA 38 (KA 39 (BE 664205 0x19002f7d4094487a004f05c94ac) (BE 398214 0x10d001de4501)) (BE 533389 0x61005ff94024921e454e1830)) (lld 0x100bff3014129e4b32838b8c8)) Zu) ddc) (KA 18 (KA 17 (KA 24 (KM (KA 23 (KA 40 (KA 31 (BE 529549 0x897e300670b8241e24945a130) (KA 41 (KA 33 (BE 668559 0x1a7295f2400c1442e78838bc570e8) (BE 529551 0xdf7f8c001c61b8441e211e0a0b0)) (lle 0xa003bfb05072e247a00bda4c))) (BE 529550 0xbbe0b080280e17081e2394e6190)) ddc) Zu) ddb) (KA 28 (KM (KA 23 (KA 29 (KA 30 (KA 31 (lld 0x24b5f302c1e4b12a3898a8) (KA 41 (KA 38 (KA 37 (KA 42 (BE 664717 0xc84dbe280122240f1130170942b0) (lld 0x5bc80cff3014921e4a9650911)) (BE 529294 0x27008f35f3014de4b14a38b8c8)) (BE 529038 0x5c03e76bec151c7a007c65e54)) (KA 32 (BE 668559 0xe011e70810337c9003138838296850) dde))) ddf) V6) ddc) Zu) ddh)) (KA 18 (KA 17 (KA 23 (KM (KA 34 (KA 41 (KA 24 (BE 529550 0x4c78f84c200a0385c5e23a4ee1d0) ddb) (BE 533645 0x46d1f14009060b8bc4424ae1d0)) (KA 35 (KA 24 (BE 533390 0x186011fe161009379171812c20) ddb) (KA 24 (BE 529038 0x1c04ff1641453d002f2529e44) ddb))) Zu) ddc) (KA 28 (KM (BE 529039 0x5df8a225e8000f092c72e64) Zu) ddh)) (KA 18 (KA 23 (KA 35 (KA 36 (KA 17 (KM (KA 31 (lld 0x3cafcc060b84879004f296898) (KA 41 (KA 33 (BE 668559 0x8a9ca57c90030402e78838bc570e8) (BE 529551 0x3fdfe300071800b8441e211e0a0b0)) (BE 529549 0xa87af8c014005c120f12da130))) Zu) (KA 28 (KM (KA 29 (KA 30 (KA 43 (KA 44 (BE 529294 0x8403bcbe606792c43038b8c8) (KA 38 (KA 45 (BE 664717 0x182705c593e2802de0788784b8c0) (BE 529292 0xb05780cff3014de4a96531)) (BE 533645 0x12ef93e280102c0f11305e150))) (KA 32 (BE 263305 0x1ac400170090c5) dde)) ddf) V6) Zu) ddh)) (KA 46 (KM (KA 34 (BE 664717 0x4f7a1f140091603c440080b8c0) (BE 529548 0x13747c600a201e22948e053)) Zu) (BE 263558 0x24a0e028281))) (KM (BE 533389 0x6013fe500908521e454e1830) Zu)) ddc) (KA 23 (KM (KA 41 (KA 24 (KA 17 (KA 40 (KA 36 (BE 529549 0x33d7c600a002e0907d945e150) (KA 35 (BE 799886 0x140c69c1bcdf076140854084bdcf89d3c1) (BE 533645 0x44d3f14009001483dd1c1c090))) (BE 529550 0x105df0984014001c5ef0a4e2130)) (KA 28 (lle 0x5df60a061e01f92c72a5c) ddh)) ddb) (KA 26 (KA 33 (BE 533390 0x2403f7ec3e500510607d465c30) (KA 17 (BE 664463 0x17e83f382059c109c3e1f85a14f0c8) (lle 0xa03ffb0500521e01f802672a5c))) (KA 17 (lle 0x140771f60a00ebc03f49a24c) (BE 529549 0x17a0f8c01400245ef21c321b0)))) Zu) ddc))))))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(MF 21 (MF 10 (MF 5 (MF 2 CkR (MF 3 D42 (MF 4 DdF Czd))) (MF 7 (MF 6 Bf6 _kW) (MF 8 DRh (MF 9 (Ni Fxj) (Ni (PY DRa (PY (MS MR (KR Fxi Bvb)) (MS MR (KR (KR HoE (Uy 32 _kX)) Bh4))))))))) (MF 15 (MF 12 (MF 11 DG8 (Ni (PY Dp9 FxZ))) (MF 13 (Ni (PY Ew3 HoF)) (MF 14 Byo DqA))) (MF 18 (MF 16 (Ni (PY DdC HoG)) (MF 17 (Ni (MS MR B2A)) (Ni (PY DRa (MS MR Fxb))))) (MF 19 (Ni (PY DRa Fxc)) (MF 20 (Ni D44) Gjx))))) (MF 31 (MF 26 (MF 23 (MF 22 (Ni EcQ) (Ni (PY Byn CX5))) (MF 24 EcN (MF 25 (Ni (PY Gjy Gjz)) (Ni (PY EcE FxN))))) (MF 28 (MF 27 DqL CHu) (MF 29 (Ni D41) (MF 30 (Ni BPT) ExJ)))) (MF 36 (MF 33 (MF 32 EK6 (Ni HoN)) (MF 34 (Ni (PY Hn5 FxM)) (MF 35 EcK (Ni (PY (MS MR (KR (KR _kF (Uy (-4) _kP)) (_pb 23))) (MS MR (KR (KR AmN FOW) (_pb (-24))))))))) (MF 39 (MF 37 (Ni (PY (MS MR (KR (KR _kP (Uy (-2) _kU)) AOO)) (MS MR (KR _kQ (Uy 2 _kU))))) (MF 38 (Ni (PY (MS MR (KR (KR _kv _kQ) BZG)) (MS MR (KR (KR _kw _kP) BLN)))) (Ni (PY Gjb DRd)))) (MF 40 (Ni (PY (MS MR (KR (KR _kF Bdb) AOO)) (MS MR (KR AmN _kU)))) (MF 41 D40 DqJ))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 9
private abbrev Kz:=KA 11
private abbrev Lm:=KA 12
private abbrev lle:=BE 934542
private abbrev llf:=BE 529037
private abbrev lli:=BE 529294
private abbrev llj:=BE 664206
private def Zu:=BE 132227 0x7026
private def ddb:=BE 1154 0x3b
private def ddc:=BE 263301 0x160b8042
private def ddd:=BE 1154 0x2c
private def dde:=BE 533390 0xd8043188d8b8c210407db8e8
private def ddf:=lli 0x4e00845a160e2e84f337888
private def V6:=BE 529038 0x225a3c3974041ed2d0
private def ddh:=Kz (BE 1410 0x3ab) (BE 529039 0x17f80af704501e207b2d624c)
private def ddi:=BE 533135 0x10086b12042700c01743d4c624c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 18 (KA 15 (KA 21 (llf 0x808928b0e5e27b003d634) Zu) (KA 15 (BE 263299 0x7d) (KA 15 (Kz (KA 22 (llf 0x24224b5d384f6a1634) (BE 132227 0x58c8)) ddb) (KA 15 (KA 21 (llf 0x20224a2c39789ed2d0) Zu) (KA 21 (KA 23 (KA 24 (BE 529293 0xe230040e817cf60c888b8) (BE 803469 0x511d908243240e00dcf70a35f90c)) ddc) Zu))))) (KA 15 (KA 21 (KM (llf 0x80a28b0e5e097b003d634) (KM (Lm ddd (Lm (BE 660110 0x40e4aa2a1e4e36c043e8e0138) (Lm (KA 17 (BE 529038 0x9828b0e5c1107b003d634) (BE 668302 0x214f2a8b9c2aa18217b400f4c64)) (Lm (KA 25 (KA 17 (lli 0x10118142c1c5d040f335868) (KA 26 (KA 27 dde (BE 660366 0xb0781c01100e237a11e4971)) (lli 0x3d0422d11b80840f337888))) ddf) (KA 22 (BE 393869 0x280cc833820f4803f1c) (lli 0x44108b42c1c5c0e0f338898)))))) (KA 25 (KA 17 (llf 0x809828b0e5e27b003d634) (KA 27 (Lm ddd (Lm (lle 0x1209c92ce3789e5f916c801227d27009c8) (Lm (KA 29 (KA 30 (BE 938639 0x5f013a44c24ec7c27803d2001227d99b98b27c) (BE 132228 0x83544)) (KA 31 (lle 0x8b015c82724b38de2797f4801227d27009c8) (BE 1192846 0x16c9ae7b10623da0bc43e07f24301007f50))) (Lm dde (KA 22 (KA 32 (KA 33 (BE 668302 0x284c05e8538937890085ea200f5454) (BE 795278 0x2e033c0f327cae4f740c3f5003e597c)) (lli 0x2013e20845a160e2e08f338898)) (BE 525198 0xe290020cc0d160c0330f7078)))))) (KA 26 (BE 660366 0xb078a02201c46f4101e4971) (BE 934798 0x4fb204e2459c78dfa9000909f24ee2c4f8)))) ddf))) Zu) (KA 15 (BE 263299 0x7d) (KA 15 (KA 22 (KA 17 (Kz (llf 0x24260b5d384f6a1634) ddb) (KA 23 (Lm (KA 28 (KA 34 (KM (llj 0x1780bf28cc607803d06afba5c4454) (KM (llj 0x1380dd184aa9e00f4010fba546c7c) (lle 0x5f80de4139259d4f007c801227d279bc8b27c))) (KM (Kz (BE 529293 0xf2110401fdc00e5ec0078a8) ddb) (KM (Kz (BE 533390 0xfdd161101682e0045ee178a8) ddb) (Kz (BE 1069967 0x57e93e23d2426095d83bc24040904fb239598778) ddb)))) (KA 26 (BE 533133 0x33a9890200dc44f729710) (KM (BE 397965 0x3d648401b109f655b34) (KM (BE 397967 0x7a242668427d91724) (BE 803470 0x279192504a7003c8a0033d9305d914))))) (Lm (KM (BE 397965 0x5921004ddb427d95150) (KM (BE 397966 0x1c90a976d01f66150) (BE 938639 0x5f9226127653d8b52001227d99b8f948))) (Lm (KA 28 (KM (llj 0x651991e5e4506afba5c4454) (KM (Kz (BE 529038 0x1007e0ea6169521247d2803de54) (BE 1154 0xb)) (Kz (KA 35 (BE 934799 0x334278389838d9df8b05f0647edc57c3b8) (KA 29 (KA 36 (KA 37 (BE 529549 0x3b807702602e0080f482e1d0) (KA 34 (lle 0xbf01bc82724b3804d3c900244fa4f788b27c) (BE 529797 0xfc85552))) (BE 1066126 0x3ce577b00bc44eb0f0b0202c0bf111181660f70)) (BE 803726 0x35ba17d9140915eb4578b6101467ee0))) (BE 1154 0xb)))) (KM (lli 0xac4119fc44052f25502828) (KM (BE 398221 0x56208abf0a411f2ae10) (KA 26 (KA 38 (BE 799375 0x1004e9d6f1729429622ce3004d7a7da71) (BE 1069967 0x14b013fe95f590338c89dc93ddfc003219f2872af490)) (BE 938639 0x37cf1b2d1b35003de2a5a0877dd9397b25c))))) (Lm ddd (KA 32 (KM (llj 0x2009f28cc8f2f146afba5c5464) (KM (Kz (BE 668302 0x3804f4a14f407082ae37b400f647c) (BE 1410 0x28b)) (KA 39 (Kz (KA 34 (lle 0xbf01bc82724b3803e427a0244fa4f789f2cc) (BE 664461 0xf8f94c04fc50c5442f20bf5f158)) (BE 1410 0x28b)) (BE 803471 0x1a01fd8b2c34e001f3c642006f54aa5c8e4)))) (Kz (BE 529039 0x40235921127440a00f7b25624c) ddb)))))) ddc)) (BE 132227 0x58c8)) (KA 15 (KM (BE 529038 0x2052343978001ed2d0) (KM (Kz (llj 0x8c2551b674f10043eea28) V6) (Kz (lle 0x482724b3916dfa9e4801227d27bcc8) V6))) (KA 21 (KM (KA 23 (KA 24 (BE 529293 0xe23004c17872f60c888b8) (BE 803725 0x142399040934074619e705197e218)) ddc) (KM (KA 23 (KA 40 (KA 41 (KA 34 (llj 0x1380dd184aa20f009810fba547c8c) ddh) (BE 660111 0xf2021a740e4964017087d1d257c8c)) (KA 22 (BE 397966 0x14086e485403804c7d99d3c) ddi)) ddc) (KA 17 (KA 23 (KA 24 (BE 529293 0xe230044e417cf60c888b8) (BE 803469 0x511d90824b140e00dcf70a35f90c)) ddc) (KA 23 (KA 40 (KA 41 (KA 34 (lle 0x5f80de4139259c909e01301227d279bc9f2cc) ddh) (KA 34 (BE 934798 0x27ebf01be409c48b389500909f24ebc27c598) (BE 918415 0x9c23bbc057ce8482604a1340012279265999e2c8))) (KA 22 (KA 32 (KA 28 (BE 795790 0x2bd977c03c309f0c13d00607e28e585f0) (BE 668558 0x1007f8ead141470a1bd81bca2d50a8)) (BE 533647 0x11d42c10804087000ccf143062130)) ddi)) ddc)))) Zu)))))) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(MF 14 (MF 7 (MF 3 (MF 1 _ki (MF 2 EKu D42)) (MF 5 (MF 4 _kE _kI) (MF 6 DdF Czd))) (MF 10 (MF 8 Bf6 (MF 9 _kW D4n)) (MF 12 (MF 11 D4y DRh) (MF 13 (Ni Fxj) DG8)))) (MF 21 (MF 17 (MF 15 Byo (MF 16 DqA (Ni (MS MR CNd)))) (MF 19 (MF 18 (Ni (PY (MS MR (KR Fxb _kZ)) (MS MR (KR (KR DRZ BpZ) (Uy 2 _kZ))))) (Ni (MS MR (KR (KR _ks AhY) (Uy (-4) (_pc 20)))))) (MF 20 (Ni (MS MR (KR (KR (KR _kA A5m) (Uy 4 (_pc 20))) CDr))) Gjx))) (MF 24 (MF 22 (Ni EcQ) (MF 23 (Ni (PY (MS MR (KR (_pc 20) AOO)) (MS MR (Uy (-1) (_pc 20))))) (Ni EcO))) (MF 26 (MF 25 (Ni DRl) DqJ) (MF 27 FxU DqL)))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private def Zu:=BE 132227 0x6068
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 17 (KA 21 (BE 529041 0x808882bf05e14b905861224) Zu) (KA 22 (KA 23 (KA 21 (KA 24 (KA 25 (BE 803471 0x2c51f0604999427c489ec0026e1410) (BE 664208 0x3359785912dd46f30fa7aac09ca4)) (KA 26 (BE 524942 0x1a648e0808d682e0174a8b38) (BE 799630 0x51813c3f1c18f262c5fb2a53b661a8))) Zu) (BE 131716 0x408682)) (KA 27 (KA 21 (BE 934801 0x547f0a0405614280c242bc1097830f1758090) Zu) (BE 529297 0xbe042003978001e0e3e06f302858)))) h (by decide+kernel)

end P2
namespace P3
private def Xo:Lean.RArray ugQ.Lh:=(MF 52 (MF 26 (MF 13 (MF 6 (MF 3 FxD (MF 4 EKv (MF 5 FOT _ku))) (MF 9 (MF 7 D42 (MF 8 DdF Czd)) (MF 11 (MF 10 Bf6 _kW) (MF 12 D4n D4y)))) (MF 19 (MF 16 (MF 14 DqK (MF 15 (Ni (MS MR (KR _ky DdA))) (Ni EK4))) (MF 17 DRh (MF 18 Hnt (Ni Fxj)))) (MF 22 (MF 20 DG8 (MF 21 (Ni (PY Dp9 FxZ)) BkW)) (MF 24 (MF 23 (Ni (PY Ew3 HoF)) Byo) (MF 25 EcB DqA))))) (MF 39 (MF 32 (MF 29 (MF 27 (Ni (PY DdC HoG)) (MF 28 (Ni (PY DdC (PY ExI (PY FOI (PY FxN FOG))))) (Ni (PY DdC FOZ)))) (MF 30 (Ni (MS MR Fxb)) (MF 31 (Ni Fxc) Fxd))) (MF 35 (MF 33 (Ni HoA) (MF 34 (Ni D44) (Ni Gjt))) (MF 37 (MF 36 (Ni (MS MR (KR Fxk Gjs))) HoH) (MF 38 Gjx (Ni (PY (MS MR (KR BbV BB5)) (MS MR (KR CNf A9M)))))))) (MF 45 (MF 42 (MF 40 (Ni Hn4) (MF 41 EcN (Ni (PY (MS MR (KR _kv B93)) (MS MR (KR _kw CDr)))))) (MF 43 (Ni EcQ) (MF 44 (Ni (PY (MS MR AhY) (MS MR (KR BPU AOO)))) EcK))) (MF 48 (MF 46 FxW (MF 47 (Ni (PY Gj0 Gj1)) (Ni (PY (MS MR (KR Aw8 BbT)) (MS MR (KR A7X (_pb 7))))))) (MF 50 (MF 49 (Ni (PY (MS MR (KR BbV Bh4)) (MS MR (KR CNf CSa)))) (Ni (PY (MS MR (KR _kF DqM)) (MS MR (KR AmN (_pb 8)))))) (MF 51 (Ni (PY (MS MR (KR A0R CSa)) (MS MR (KR BD3 Bh4)))) (Ni (PY Hnq (MS MR (KR EcD BB5)))))))))) (MF 78 (MF 65 (MF 58 (MF 55 (MF 53 (Ni (PY (MS MR (KR _kv DqM)) (MS MR (KR _kw (_pb 8))))) (MF 54 (Ni Hn3) (Ni D41))) (MF 56 (Ni (PY (MS MR (KR BbV BZG)) (MS MR (KR CNf BLN)))) (MF 57 EK6 (Ni (PY Byn CX5))))) (MF 61 (MF 59 (Ni HoN) (MF 60 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR Gj2 DRn) Fww) D47) DG4) DqN) A0R) D4x) EcF) BPU) A9M)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR Fxn (Uy 3 _kv)) D4o) DdD) CkS) BD3) (Uy 8 B5u)) DRe) AhY) BB5)))) (Ni (PY (MS MR (KR Aw8 B93)) (MS MR (KR A7X CDr)))))) (MF 63 (MF 62 (Ni (PY (MS MR (KR (KR _ky DdA) AOO)) (MS MR EcI))) (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR _kb _km) _kv) _kQ) (Uy (-2) Arz)) _ky) DdA) BZG)) (MS MR (KR (KR (KR (KR (KR (KR (KR _kk _kl) _kw) _kP) (Uy 2 Arz)) CNd) EK3) BLN))))) (MF 64 FxU Czf)))) (MF 71 (MF 68 (MF 66 CHu (MF 67 (Ni (PY ExH ExI)) D40)) (MF 69 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR EcP CkT) _kA) (Uy (-3) _kP)) Gjp) (Uy 2 _kU)) Ew0) EcF) A9M)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR Fxo CrU) _ks) (Uy 3 _kP)) Fxp) (Uy (-2) _kU)) ExR) DRe) BB5)))) (MF 70 (Ni (PY (MS MR (KR (KR DRn _ky) A9M)) (MS MR (KR (KR CrS CNd) BB5)))) (Ni B5w)))) (MF 74 (MF 72 (Ni (PY (MS MR (KR _kF BbT)) HoO)) (MF 73 (Ni Gjo) (Ni (PY (MS MR (KR (KR (KR (KR _kA _ky) A7X) (Uy 2 BbV)) BB5)) (MS MR (KR (KR (KR Fxk Aw8) (Uy (-2) BbV)) A9M)))))) (MF 76 (MF 75 (Ni (PY (MS MR (KR A0R BbV)) (MS MR (KR (KR BD3 CNf) AOO)))) (Ni (PY (MS MR (KR (KR (KR ELE CkS) A0R) AOO)) (MS MR (KR (KR ELB DqN) BD3))))) (MF 77 (Ni (PY (MS MR (KR (KR (KR (KR D45 _ks) CkS) A0R) AOO)) (MS MR (KR (KR (KR FOX _kA) DqN) BD3)))) (Ni (PY (MS MR (KR _ky CSb)) (MS MR (KR CNd DRm))))))))) (MF 91 (MF 84 (MF 81 (MF 79 (Ni (PY (MS MR (KR (KR (KR (KR ELD _kQ) DqN) _kU) A0R)) (MS MR (KR (KR (KR (KR (KR EcR _kP) CkS) Bdb) BD3) AOO)))) (MF 80 (Ni (PY (MS MR (KR DRn _ky)) (MS MR (KR (KR CrS CNd) AOO)))) (Ni (PY (MS MR (KR (KR BCw BbV) BLN)) (MS MR (KR (KR CDq CNf) BZG)))))) (MF 82 (Ni (PY (MS MR (KR (KR _ky CDq) BLN)) (MS MR (KR (KR CNd BCw) BZG)))) (MF 83 (Ni (PY (MS MR (KR (KR DdD _ky) (_pb 7))) (MS MR (KR (KR DG4 CNd) BbT)))) (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (Uy (-7) _kb) FOO) EcL) DRn) Fww) D47) _kP) Bvb) _kU) BCw) D4x) EcF) BPU) BLN)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (Uy 7 _kb) (Uy (-2) _ke)) _kL) CrS) (Uy 3 _kv)) D4o) _kQ) BpZ) Bdb) CDq) (Uy 8 B5u)) DRe) AhY) BZG))))))) (MF 87 (MF 85 (Ni (PY (MS MR (KR (KR (KR _kF _kP) CNd) CSa)) (MS MR (KR (KR (KR AmN _kQ) _ky) Bh4)))) (MF 86 (Ni HoK) (Ni (PY (MS MR (KR (KR _kP (Uy 3 BbV)) AOO)) (MS MR (KR _kQ (Uy (-3) BbV))))))) (MF 89 (MF 88 (Ni HoL) (Ni (PY (MS MR (KR (KR _kP CNd) AOO)) (MS MR (KR _kQ _ky))))) (MF 90 (Ni (PY (MS MR (KR (KR _kP (Uy 4 BbV)) BB5)) (MS MR (KR (KR _kQ Gjs) A9M)))) (Ni (PY (MS MR (KR _kF ExO)) (MS MR (KR (KR AmN Bf7) AOO)))))))) (MF 97 (MF 94 (MF 92 (Ni (PY (MS MR (KR (KR _kF BbV) A9M)) (MS MR (KR (KR AmN CNf) BB5)))) (MF 93 (Ni (PY (MS MR (KR (KR Aw8 (Uy 2 BbV)) BB5)) (MS MR (KR (KR A7X (Uy (-2) BbV)) A9M)))) (Ni (PY (MS MR (KR (KR _kP CDq) BLN)) (MS MR (KR (KR _kQ BCw) BZG)))))) (MF 95 (Ni (PY (MS MR (KR CNf BLN)) (MS MR (KR BbV BZG)))) (MF 96 (Ni (PY (MS MR (KR _kv ExO)) (MS MR (KR (KR _kw Bf7) AOO)))) (Ni (PY (MS MR (KR (KR _kP (Uy 3 AhY)) A9M)) (MS MR (KR (KR _kQ (Uy (-3) AhY)) BB5))))))) (MF 100 (MF 98 (Ni (PY (MS MR (KR (KR _kF AhY) BLN)) (MS MR (KR (KR AmN BPU) BZG)))) (MF 99 (Ni (PY (MS MR (KR (KR _kF ExO) AOO)) (MS MR (KR AmN Bf7)))) (Ni Gjq))) (MF 102 (MF 101 (Ni (PY (MS MR (KR (KR _kF Fww) (_pb 9))) (MS MR (KR (KR AmN (Uy 3 _kv)) (_pb (-10)))))) (Ni (PY EcE FxN))) (MF 103 (Ni (PY ExI ExH)) (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR Gj2 DRn) CrU) DG4) DqN) BD3) D4x) EcF) BPU) A9M)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR Fxn CkT) DdD) CkS) A0R) (Uy 8 B5u)) DRe) AhY) BB5)))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 44
private abbrev Kz:=KA 40
private abbrev Lm:=KA 42
private abbrev ML:=KA 45
private abbrev lle:=BE 799631
private def Zu:=BE 132483 0x371ca
private def ddb:=BE 132483 0x206d0
private def ddc:=BE 668809 0x237028282bf911c18083
private def ddd:=BE 132483 0x3e1d2
private def dde:=BE 131972 0x40ff16
private def ddf:=BE 398985 0x50429e51450a03c28106
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 26 (KA 38 (KA 39 (Kz (BE 664466 0x2b185e222c03f246b043794707c4079568138) (BE 799634 0x7caf005814c47d6f6000f3a0bc7081d3812)) (KA 41 (Lm (BE 664463 0x58553e22c166c6b15ef07c9e01f8138) Zu) (BE 799634 0xe3c3802298996f6000f0654178e117812))) (Kz (KA 43 (Lm (KM (ML (BE 668558 0x1f342a25c20ab227e80aaf94108) ddb) (lle 0x1bc1359d44030c827b020cfc4cb3b0228)) Zu) (KM (ML (Lm (KA 46 (KA 47 (KA 48 (BE 263302 0xc132072ce) (KA 49 (KA 50 (KA 51 (BE 668558 0xf808f511d1c20ab227e80aaf94108) (BE 930703 0xdf0ce033c31300619027b020dfe1326760228)) (BE 394125 0x143c6064b9305c03f519438)) (lle 0x1b0feb421c9891cfe123eb9e3633c02))) (KA 52 (BE 668559 0x159d2a23ac986a8af0c983e7803f0138) (BE 799633 0x742e2f83e8a032788b03a54178c117812))) (BE 799630 0x7c5f5511d1c20ab2008e02a9f28108)) Zu) ddb) (KA 22 (BE 1410 0x76) (KA 22 (lle 0x1bde750c9803111a92a0419f899668941) (KA 22 (KA 53 (KA 54 (KA 55 (BE 1070225 0x23c0d7373205109046142c1ae4f120080a3ce2047ce80a50) (BE 1069713 0x11f015d3c0368047a220988de35c8fb5480828f88e02fd0b0)) (KA 56 (BE 1069967 0x1ea62013dbee8eaa65706633aa9542a35fc692a3ac1) (BE 398220 0xb32202fc8e3c001f8075f12))) (BE 934801 0x6e03fa1c9d149578f240414f1a5a0de486b808978)) (KA 22 (BE 799634 0x7f70c9f001912e85c1f388001e4d509c680b8) (KA 57 (KA 58 (KA 54 (BE 529550 0x44797b0700415c2e42bf8a0f0) (BE 1069967 0x963e4b301bcae9e7f02112eefc3d5ff9326a6e71c2)) (BE 529295 0x84033fded0e543a2bf45a46088)) (BE 799634 0x6c067fee193e003225d0b83e41f1e4d509c680c8)))))))) (BE 394377 0x58020917c028c043))) (KA 26 (BE 398471 0x4252fc14093) (KA 26 (KA 20 (KA 22 (KA 57 (Kz (KM (ML (BE 787598 0x46ef720d10189024163020af64483420240) ddb) (lle 0x6f79d432600c007e8ca71020cfc4cb3b0228)) ddc) ddd) (KA 22 (KA 57 (Kz (BE 533391 0x18087c93c000524e6704bfb1551) ddc) ddd) (KA 22 (KA 54 (KM (ML (BE 787342 0x17807e43440c90cc98c100837e450708120) ddb) (Kz (KA 55 (BE 795794 0x1b82d9be6ccb10d000074df0c185f98d06e6654b8550) (BE 1070225 0x23f54f64008e510404c199c23e3509bc1004051e447bd02c0)) (BE 935055 0x9f7ec90720b127aff82c8bb8201029eefa2c29c1))) (KA 56 (BE 938894 0x24812e838818a0b70c8a38402063f4486881) (BE 799630 0x2e4d810e0c9c59e290003d88a24bc52))) (KA 22 (BE 1410 0x76) (KA 57 (KA 53 (KA 41 (Kz (KA 59 (KA 60 (KM (BE 938894 0x44033dd907103140a06814771fa2434402d8) (BE 939152 0x13c1214b3fc987480e60027cdd4d3c6609948598260)) (KA 61 (KA 62 (KM (BE 934801 0x6ea4033d7e4393a2a3454f1a5a0de4854938089c8) (BE 656528 0x491048738f9000cc400bcce67324a9552090)) (BE 799377 0x13c4e4f09201f8007c86bae18047c00f4f17410ba)) (BE 533391 0x10c21803f811d00674eed079c575098))) (BE 132486 0xd4e342082)) dde) (BE 1065870 0x2403f96da1c84111511438c3c20d993f4803f41)) (Kz (BE 668816 0x28fb2b243a76245bc18981f1e15440c02d0) (BE 1065873 0x4989c06769a43906227a27acf8452789290279e034930e))) ddd))))) (BE 1410 0xb4)) (KA 26 (Lm (KA 43 (KA 63 (KA 64 (KA 65 (BE 533388 0x202bf0d154cce4bfa2c9e61) (BE 533389 0x20f029f0d1592b92fe49cde41)) (lle 0x3586027c8140a5cf5fec175e2d4b951ca1)) (BE 799630 0x1b027c814000fe2cf60bac022889711c52)) (KA 66 (KA 63 (KA 38 (BE 664463 0x11e04fa09be02c01fdf823de0fc2caea1) (KA 53 (KM (ML (BE 668558 0x1f5511d1c20a1c89fa029527ca1) ddb) (KA 27 (Kz (lle 0x1bde750c98030e484760419f899668941) (BE 132484 0x66c488)) (KA 27 (BE 1666 0x99b) (KA 27 (KA 57 (KA 67 (KA 68 (BE 668561 0xa80af2b601fd9f3ad7e7a32fc902782b3299d41) (BE 529544 0x1613045f0bc80a0b377)) (KA 69 (BE 398478 0x1111013f0e00a1801f40bca359) (BE 799888 0x171973404fd0e84040402283f1e3425e65c2fc911))) (BE 132483 0x3d212)) (KA 27 (BE 799889 0x21ce8fe2480645c5c0bc4fa0170b0331097241) (BE 799630 0xcc0afdfa193006140ee01fc19f89ae29d41)))))) (Kz (BE 668560 0x1c02bd1ad23ad386a8af0c983e78aa4181) (BE 263559 0x31621c250308)))) (BE 394124 0x44c0a73033960be68a602)) (BE 398471 0x2822f045fc14093))) Zu) (KA 28 (KA 38 (BE 934801 0xde104c25280bca157c414f7a0de3c086b8089c8) (Kz (Lm (KA 70 (KM (ML (BE 668558 0xa031df5512e10145004f7e80aaf94138) ddb) (lle 0x26067ef79d4403048c04fa0cfc4cb3b0278)) (KM (ML (KA 71 (KA 47 (KA 48 (BE 263558 0xae0581468e) (KA 72 (BE 529551 0x6818f1240e10a6203e1e052285e4a170) (KA 73 (KA 74 (BE 529551 0x262702ff2c814e4bc6438a441380270) (BE 926609 0x760740c818ea689e24eb145dc03f1f43ae01d90e61)) (BE 132740 0xc81c68e)))) (BE 795793 0x10817f4627cb223c601b8a05f03c0891108e02058330)) (BE 529293 0x4067fd5071882200fe02d7a48)) ddb) (KA 57 (KA 58 (KA 54 (BE 529550 0x44797b0700405c40bc3f8a0f0) (BE 1069967 0x963e4b301bcae9e7f02112d3cb7f9ff9326a6e71c2)) (BE 529551 0x82cf9ec838a300f0f685a218110)) (BE 799634 0x6c067fee193e003225cc01707ef1e4d509c680c8)))) Zu) (BE 394377 0x58020127c028c043))) (KA 28 (BE 398471 0x4054fc14093) (KA 28 (KA 53 (KA 41 (Kz (KA 54 (KM (ML (KA 74 (BE 664722 0x1f039efbc2c084080c31e0be781f13c4f04802b0) (BE 1074066 0x8f81cf7803f20232440f068620ac4818fd206f28d11e55468090)) ddb) (KA 20 (BE 935055 0x9e6bcb40e241c80828342bb8a053e0cbc0630) (BE 934802 0x412011f3db7a1332c3102f04ee8447c50114dea8198))) (BE 668561 0xbc700bec85d23a8850bf50de58337cd3dc62)) dde) (Kz (BE 131972 0x410715) (KA 56 (KA 75 (BE 533394 0x1e04bb56019f24f005345f51f9413853c61) (BE 132487 0x32601013046)) (BE 668808 0x23b019c0a0212fe28)))) (KA 41 (KA 39 (Kz (KA 38 (BE 664210 0xacc5e48b00bc6007e37a9c3e9eaa0740d4) (KA 76 (KA 57 (BE 668816 0x28fac027243a64068bc18981f1e14d402d0) (BE 656275 0x1e04ba5d4067a9d810322a3b101e39b852187b954030)) (BE 131720 0x20bb00258488))) dde) (BE 934801 0xdca1c9d078a157c414f1a5a0de4854938089c8)) (KA 56 (BE 934801 0x728dc07f4393a0f142af8829e34b41bc90a927012) (BE 664716 0x10b59370225ee8901e217002)))) (KA 28 (Lm (KA 64 (KA 53 (KM (BE 668558 0x71a88e8e101394013efa029527ca1) (KA 67 (lle 0x11ace04fefd0c980307b9800fe0cfc4cb349d41) (BE 668815 0xed6ae463e154b5161e7fc4808f16f181))) (KA 67 (BE 668816 0x20abaeaa443a4d4526f062607c785526201) (BE 799889 0x2b4bd5221d090c0251429ecbc28a817840115e3))) (BE 394377 0x2820f0217e014284043)) Zu) (KA 65 (KA 77 (KA 53 (KA 78 (Kz (KA 70 (Lm (KA 79 (KM (KA 80 (BE 799889 0x1f060672e06fcfa71308060b075ff64e28cd38b05f0) (ML (BE 1066130 0x4f12fb89c0c7cfc84e92091b08be12327d48f81e1b111c780210) ddb)) (BE 1201041 0x16602389e067dbee7753460cc66767d98a7e8b365494eca3e4c7182)) (KA 81 (KA 82 (KA 21 (BE 529549 0x22a2037f0cc8808a7147c254a190) (KA 83 (BE 668815 0x7055f01dffe0058f82f561fca8e06f554390) (BE 132233 0x82df2802665420))) (KA 20 (BE 529550 0x3c406fe18881ee6f3387cc010a190) (KA 84 (ML (BE 664721 0x30272c0c7be45a45c2825be781f1c2009424310) (BE 660618 0x420008fff4a698df380fb)) (BE 131715 0xa813f)))) (BE 935055 0x3020827037e4e2b6528917a27cf40de26628ea609b0))) Zu) (KA 85 (KA 72 (ML (BE 803984 0x12c6e06bfce43518009241f068b41bc0c10252a90) (BE 1062030 0x39c33812f33bffdd8f8285858999867ec15701)) (KA 86 (KA 87 (KA 88 (Lm (BE 799888 0x5c1bb80efd0d121d225af32e17c4f8a021370c2) Zu) (BE 922513 0x4e03c047a8f81ff21c4548073f421e89ecd1c829)) (KA 89 (KA 21 (KA 90 (BE 1209235 0xf78ba2dc03bcae5f80efb6438ae8a611c238f7f4b3a1c3dc59b1bd56aac1) (BE 930963 0xf8709fc13bb020f22e1000123023bf5211f13f02f5133271a1)) (KA 56 (BE 664463 0x4a03f96a32c010a1312a1bf1660121) (BE 660620 0x424f163692057e10a4bca63c0bd))) (KA 90 (BE 1340562 0x5de1b8449c11318b822f3436a0700820341342760c5ea6826bc4c5818bba01) (KA 74 (BE 398473 0x98e302fff9825865) (BE 799889 0x3889c71f024f00222181c003bea03c24c0bcaf141))))) (KA 91 (BE 922512 0xb31541e82fe029511943a7a10f452884a53c829) (KA 61 (BE 1205394 0x336faa78053f71020984185910238bd4109e222c811361f824f88a1) (KA 92 (BE 263817 0x40042d4fc900050105) (BE 132484 0xf98785)))))) (KA 21 (KA 93 (KA 87 (KA 94 (Lm (KA 74 (BE 799888 0xa8ea5607fe91098091080e2a2f3603e6554884d0) ddf) Zu) (BE 795537 0x5e0007e5416776b21614dafac5fb16178c8dd2e338)) (KA 72 (KM (KA 95 (BE 799887 0x19b93e4e06fd5b41930018186ee5033e790e8770) (BE 394384 0x7730d5822f06450c01207a9227c5050)) (BE 795792 0x195dc3c0dfff36648f04142891ab2427f858150)) (BE 922513 0x5f553c0ff90e22a4039fa10f24e09ecd1c829))) (BE 529296 0x780fe7049e43a09a3e9282f47428d28c8)) (KA 93 (KA 96 (KA 87 (KA 97 (KA 55 (BE 669071 0x806cc6e9e202828180401e1c0270a0b0b80) (KA 74 (KA 98 (BE 669071 0x75fa5d141d07008144a06f31058044c06e0) (BE 1205138 0x17017f0f812e47811f31620d9901310e7794c337bc418f272943e821148)) ddf)) (BE 132228 0x414e046f)) (KA 72 (KM (ML (BE 668815 0xddc06bdf743a1c1004662417d88a930370) ddb) (BE 660877 0x13967379820000044813cd1c00a0)) (BE 1057682 0x1780ce9f03ff24f00052504e7eb2443e49e09f533b9059))) (KM (BE 398472 0x44030ffab31cc046) (KA 20 (BE 791695 0x22f028f9e66c838210472e208f79828050) (BE 398471 0x30ff37924c045)))) (KA 100 (BE 795536 0x4e2a03fc049e1a4f449782e9244fa95bd16198) (KM (BE 664463 0xd061efc9e7025192917f626a252168) (BE 398219 0x1037ff8720802787f2aae8))))))) (KA 101 (KA 56 (BE 656527 0x4047eb8c00ff8908ca000408405221bba058881) (BE 669320 0x22c83e31c02816f3910706)) (KA 102 (BE 796047 0x5f7ccdb034122122004de4011e5162437e181) (Lm (KA 99 (BE 394383 0x2062c0a7f047e4590326c05f826c5040) (KA 56 (BE 533645 0x688ea1590343885bde0a4b0c1) (BE 263564 0x2510145fa826a0804163))) Zu)))) (BE 132743 0x1b80130204280)) (BE 132739 0x5f28f)) (KA 21 (Lm (KA 103 (Kz (KM (BE 935056 0x12033fa041f5e32891d313cf40de14021040a09c240330) (BE 664465 0x4083deff5196a188fd0ded03c9a5f29a188)) (KA 38 (BE 799633 0xc067c00be840b7667db40bc57c3ec888e0091a9c178) (BE 398475 0x2d8063dc7c6617e8070068))) (BE 132486 0x420fc85000c2)) Zu) (KA 41 (Kz (KM (BE 934800 0x34083d7e4393a046f2414f7a0de4854938089c8) (BE 664465 0x4083de90dd465a8623f437b40f2696ea188)) dde) (BE 398728 0x165e585f08800eb)))) (KA 56 (KA 38 (BE 799632 0x4a047af08a91180927c42bdd05e381145d73) (Lm (BE 664719 0x5c23b8df0418b09a48df77cb192b7881) Zu)) (BE 799630 0x1b011ca812e0c9c0093e01eb408a24bc52))))))))))) h (by decide+kernel)

end P3
theorem run (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (sp:2*w<=r+2*i∨w+e<=r+g+i)
 (va:v=1→a=1)
 (mm:Mid72 i k r e w g a M)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0→0<n→4*((e+n)/4)-e<=tw)
 :0<=16*i-3*b-12*v+4*k+5*r-3*e-4*w-2*g+(a-a%2)+2*(g-g%8)+M+(if 0<g then e else 0)+2*tw:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 let G:=g/4
 let Pm:=z/4
 have gg:g=4*G:=OC gd
 have zo:z=4*Pm:=OC zd
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,v0⟩⟩
 ·have x0 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo g0;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo g0;omega
  have x2 : 0 ≤ (-1)*(i)+(-1)*(v)+1 := by clear * - iv ii iv vn en eu rn an gg zo g0;omega
  have x3 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo g0;omega
  have x4 : 0 ≤ (r) := by clear * - rn ii iv vn en eu rn an gg zo g0;omega
  have x5 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo g0;omega
  have x6 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo g0;omega
  have x7 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo g0;omega
  have x8 : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo g0;omega
  have x9 : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-4)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo g0;omega
  have KW : 0 ≤ (k)+(-1)*(r)+(w)+4*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo g0;omega
  have LH : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have LS : 0 ≤ (-1)*(a)+2*((a/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have LU : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo g0;omega
  have Kp : 0 ≤ (G) := by clear * - g0 ii iv vn en eu rn an gg zo g0;omega
  have KN : 0 ≤ (-1)*(G) := by clear * - g0 ii iv vn en eu rn an gg zo g0;omega
  have La : 0 ≤ (i)+(r)+(-1)*(w) := by clear * - wi ii iv vn en eu rn an gg zo g0;omega
  have Ku : (0 ≤ (-1)*(v) ∨ 0 ≤ (r)+(-2)) := by clear * - z3 vn ii iv vn en eu rn an gg zo g0;omega
  have KV : (0 ≤ (i)+(-1) ∨ (0 ≤ (-1)*(e) ∨ (0 ≤ (r)+(-3) ∨ (0 ≤ (k)+(-1) ∨ (0 ≤ (-1)*(w)+(-1) ∨ (0 ≤ (w)+(-1) ∨ 0 ≤ (M)+(-2))))))) := by clear * - mz g0 ki ii er en eu ii iv vn en eu rn an gg zo g0;omega
  have KL : 0 ≤ (tw)+2 := by clear * - tl ii iv vn en eu rn an gg zo g0;omega
  have MI : 0 ≤ (e)+(-1)*(u)+(tw)+(-4)*(((e-u)/4)) := by clear * - tc ii iv vn en eu rn an gg zo g0;omega
  have MU : 0 ≤ (-1)*(e)+(u)+4*(((e-u)/4))+3 := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have MJ : 0 ≤ (-16)*(i)+3*(b)+12*(v)+(-4)*(k)+(-5)*(r)+3*(e)+4*(w)+8*(G)+(-1)*(M)+(-16)*((G/2))+(-2)*((a/2))+(-2)*(tw)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo g0;omega
  have MD : (0 ≤ ((a/2)) ∨ 0 ≤ (-1)*((a/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Mq : (0 ≤ ((r/2)) ∨ 0 ≤ (-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have NJ : (0 ≤ ((G/2)) ∨ 0 ≤ (-1)*((G/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Ms : (0 ≤ (w) ∨ 0 ≤ (-1)*(w)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Lr : (0 ≤ (r)+(-1) ∨ 0 ≤ (-1)*(r)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have NP : (0 ≤ ((r/2))+(-1) ∨ 0 ≤ (-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Nb : (0 ≤ (w)+(-2) ∨ 0 ≤ (-1)*(w)+1) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Nk : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have OV : (0 ≤ (tw)+1 ∨ 0 ≤ (-1)*(tw)+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have PK : (0 ≤ (Pm)+(((e-u)/4))+1 ∨ 0 ≤ (-1)*(Pm)+(-1)*(((e-u)/4))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have O9 : (0 ≤ (Pm)+(((e-u)/4)) ∨ 0 ≤ (-1)*(Pm)+(-1)*(((e-u)/4))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have RG : (0 ≤ (k) ∨ 0 ≤ (-1)*(k)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Ri : (0 ≤ (v) ∨ 0 ≤ (-1)*(v)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have TU : (0 ≤ (k)+(-1) ∨ 0 ≤ (-1)*(k)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have TG : (0 ≤ (w)+(-3) ∨ 0 ≤ (-1)*(w)+2) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have VE : (0 ≤ (v)+(-1) ∨ 0 ≤ (-1)*(v)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have VX : (0 ≤ (k)+(-4) ∨ 0 ≤ (-1)*(k)+3) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Xa : (0 ≤ (w)+(-1) ∨ 0 ≤ (-1)*(w)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Xd : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have Xk : (0 ≤ (k)+(-1)*(w)+(-1) ∨ 0 ≤ (-1)*(k)+(w)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have pQ : (0 ≤ (r)+(tw)+(-1) ∨ 0 ≤ (-1)*(r)+(-1)*(tw)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have sN : (0 ≤ (r)+(-1)*(w)+(-1) ∨ 0 ≤ (-1)*(r)+(w)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have sO : (0 ≤ (k)+(-1)*(r)+(-1) ∨ 0 ≤ (-1)*(k)+(r)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  have x46 : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo g0;omega
  exact P0.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (G)) (.branch 9 (.leaf (a)) (.leaf (Pm)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (u)) (.leaf (n))) (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2)))))) (.branch 18 (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2))))) (.branch 19 (.leaf (tw)) (.branch 20 (.leaf (((e-u)/4))) (.leaf (((e+n)/4)))))))) ⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,⟨LS,LU⟩⟩,⟨Kp,⟨KN,La⟩⟩⟩,⟨⟨Ku,⟨KV,KL⟩⟩,⟨MI,⟨MU,MJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨MD,⟨Mq,NJ⟩⟩,⟨Ms,⟨Lr,NP⟩⟩⟩,⟨⟨Nb,⟨Nk,OV⟩⟩,⟨PK,⟨O9,RG⟩⟩⟩⟩,⟨⟨⟨Ri,⟨TU,TG⟩⟩,⟨VE,⟨VX,Xa⟩⟩⟩,⟨⟨Xd,⟨Xk,pQ⟩⟩,⟨sN,⟨sO,x46⟩⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo ge;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo ge;omega
  have x2 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo ge;omega
  have x3 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x4 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x5 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo ge;omega
  have x6 : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo ge;omega
  have x7 : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x8 : 0 ≤ (-1)*(a)+2*((a/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x9 : (0 ≤ (i)+(r)+(-1)*(w) ∨ (0 ≤ 2*(i)+(r)+(-1)*(e)+(-2)*(w)+8*(G) ∨ 0 ≤ 10*(i)+8*(r)+(-4)*(e)+(-10)*(w)+32*(G)+4)) := by clear * - ml ii iv vn en eu rn an gg zo ge;omega
  have KW : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo ge;omega
  have LH : (0 ≤ (-1)*(v) ∨ 0 ≤ (-1)*(a)+1) := by clear * - va vn ii iv vn en eu rn an gg zo ge;omega
  have LS : (0 ≤ (e)+(-1) ∨ (0 ≤ (i)+(-1) ∨ (0 ≤ (a)+(-3) ∨ (0 ≤ (-1)*(a)+1 ∨ 0 ≤ (M)+(-2))))) := by clear * - me en ii ii iv vn en eu rn an gg zo ge;omega
  have LU : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo ge;omega
  have Kp : 0 ≤ (-1)*(v)+(e) := by clear * - ve vn ii iv vn en eu rn an gg zo ge;omega
  have KN : (0 ≤ (-1)*(e) ∨ (0 ≤ (-1)*(r)+2 ∨ (0 ≤ (a)+(-2) ∨ (0 ≤ (i)+(-1) ∨ 0 ≤ (M)+(-2))))) := by clear * - mo ge en ii ii iv vn en eu rn an gg zo ge;omega
  have La : 0 ≤ (r)+(-4)*(G) := by clear * - gr ii iv vn en eu rn an gg zo ge;omega
  have Ku : (0 ≤ (i)+(r)+(-1)*(w) ∨ 0 ≤ (r)+(w)+(-8)*(G)+(-1)*(a)) := by clear * - wf ii iv vn en eu rn an gg zo ge;omega
  have KV : (0 ≤ (i)+(r)+(-1)*(w) ∨ 0 ≤ (-1)*(r)+(-1)*(w)+8*(G)+(a)) := by clear * - wf ii iv vn en eu rn an gg zo ge;omega
  have KL : 0 ≤ (tw)+2 := by clear * - tl ii iv vn en eu rn an gg zo ge;omega
  have MI : 0 ≤ (-16)*(i)+3*(b)+12*(v)+(-4)*(k)+(-5)*(r)+2*(e)+4*(w)+8*(G)+(-1)*(M)+(-16)*((G/2))+(-2)*((a/2))+(-2)*(tw)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo ge;omega
  have MU : (0 ≤ ((a/2)) ∨ 0 ≤ (-1)*((a/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MJ : (0 ≤ ((a/2))+(-1) ∨ 0 ≤ (-1)*((a/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MD : (0 ≤ ((r/2))+(-2) ∨ 0 ≤ (-1)*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Mq : (0 ≤ (k)+(-5) ∨ 0 ≤ (-1)*(k)+4) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have NJ : (0 ≤ (a)+(-1) ∨ 0 ≤ (-1)*(a)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ms : (0 ≤ (v) ∨ 0 ≤ (-1)*(v)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Lr : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have NP : (0 ≤ (k)+(-4) ∨ 0 ≤ (-1)*(k)+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Nb : (0 ≤ (r)+(-5) ∨ 0 ≤ (-1)*(r)+4) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Nk : (0 ≤ ((r/2))+(-3) ∨ 0 ≤ (-1)*((r/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have OV : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have PK : (0 ≤ (a)+(-3) ∨ 0 ≤ (-1)*(a)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have O9 : (0 ≤ (-1)*(k)+3 ∨ 0 ≤ (k)+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have RG : (0 ≤ (G)+(-2) ∨ 0 ≤ (-1)*(G)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ri : (0 ≤ (k)+(-4)*(w)+23 ∨ 0 ≤ (-1)*(k)+4*(w)+(-24)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have TU : (0 ≤ (w)+(-2)*(a)+(-1) ∨ 0 ≤ (-1)*(w)+2*(a)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have TG : (0 ≤ (r)+(-1)*(w)+2 ∨ 0 ≤ (-1)*(r)+(w)+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have VE : (0 ≤ (M) ∨ 0 ≤ (-1)*(M)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have VX : (0 ≤ (k)+(-1)*(a)+(-1) ∨ 0 ≤ (-1)*(k)+(a)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xa : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xd : (0 ≤ (v)+(-1) ∨ 0 ≤ (-1)*(v)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  exact P1.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (G)) (.branch 9 (.leaf (a)) (.leaf (Pm)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (u)) (.leaf (n))) (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2)))))) (.branch 18 (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2))))) (.branch 19 (.leaf (tw)) (.branch 20 (.leaf (((e-u)/4))) (.leaf (((e+n)/4)))))))) ⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,x6⟩,⟨x7,⟨x8,x9⟩⟩⟩⟩,⟨⟨⟨KW,LH⟩,⟨LS,⟨LU,Kp⟩⟩⟩,⟨⟨KN,⟨La,Ku⟩⟩,⟨KV,⟨KL,MI⟩⟩⟩⟩⟩,⟨⟨⟨⟨MU,MJ⟩,⟨MD,⟨Mq,NJ⟩⟩⟩,⟨⟨Ms,Lr⟩,⟨NP,⟨Nb,Nk⟩⟩⟩⟩,⟨⟨⟨OV,PK⟩,⟨O9,⟨RG,Ri⟩⟩⟩,⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo ge;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo ge;omega
  have x2 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo ge;omega
  have x3 : 0 ≤ (r) := by clear * - rn ii iv vn en eu rn an gg zo ge;omega
  have x4 : 0 ≤ (i)+(k) := by clear * - ki ii iv vn en eu rn an gg zo ge;omega
  have x5 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x6 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x7 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo ge;omega
  have x8 : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo ge;omega
  have x9 : 0 ≤ (Pm) := by clear * - zn ii iv vn en eu rn an gg zo ge;omega
  have KW : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-4)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have LH : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have LS : 0 ≤ (-1)*(a)+2*((a/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have LU : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo ge;omega
  have Kp : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo ge;omega
  have KN : 0 ≤ (-1)*(v)+(e) := by clear * - ve vn ii iv vn en eu rn an gg zo ge;omega
  have La : 0 ≤ (-1)*(u) := by clear * - un ii iv vn en eu rn an gg zo ge;omega
  have Ku : (0 ≤ (r)+(w)+(-8)*(G)+(-1)*(a)+(n) ∨ 0 ≤ (i)+(r)+(-8)*(G)+2*(n)) := by clear * - nv0 ii iv vn en eu rn an gg zo ge;omega
  have KV : 0 ≤ (e)+(tw)+(-4)*(((e+n)/4)) := by clear * - tn un np ii iv vn en eu rn an gg zo ge;omega
  have KL : 0 ≤ (-1)*(e)+(-1)*(n)+4*(((e+n)/4))+3 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MI : 0 ≤ (-16)*(i)+3*(b)+12*(v)+(-4)*(k)+(-5)*(r)+2*(e)+4*(w)+8*(G)+(-1)*(M)+(-16)*((G/2))+(-2)*((a/2))+(-2)*(tw)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo ge;omega
  have MU : (0 ≤ ((a/2)) ∨ 0 ≤ (-1)*((a/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MJ : (0 ≤ (((e+n)/4))+(-1) ∨ 0 ≤ (-1)*(((e+n)/4))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have MD : (0 ≤ ((r/2)) ∨ 0 ≤ (-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Mq : (0 ≤ (w) ∨ 0 ≤ (-1)*(w)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have NJ : (0 ≤ (v)+(-1) ∨ 0 ≤ (-1)*(v)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ms : (0 ≤ (k)+(-2) ∨ 0 ≤ (-1)*(k)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Lr : (0 ≤ (v) ∨ 0 ≤ (-1)*(v)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  exact P2.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (G)) (.branch 9 (.leaf (a)) (.leaf (Pm)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (u)) (.leaf (n))) (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2)))))) (.branch 18 (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2))))) (.branch 19 (.leaf (tw)) (.branch 20 (.leaf (((e-u)/4))) (.leaf (((e+n)/4)))))))) ⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨⟨x3,x4⟩,⟨x5,x6⟩⟩⟩,⟨⟨x7,⟨x8,x9⟩⟩,⟨⟨KW,LH⟩,⟨LS,LU⟩⟩⟩⟩,⟨⟨⟨Kp,⟨KN,La⟩⟩,⟨⟨Ku,KV⟩,⟨KL,MI⟩⟩⟩,⟨⟨MU,⟨MJ,MD⟩⟩,⟨⟨Mq,NJ⟩,⟨Ms,Lr⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x1 : 0 ≤ (i)+(-1)*(b) := by clear * - bi ii iv vn en eu rn an gg zo ge;omega
  have x2 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo ge;omega
  have x3 : 0 ≤ (v) := by clear * - vn ii iv vn en eu rn an gg zo ge;omega
  have x4 : 0 ≤ (-1)*(i)+(-1)*(v)+1 := by clear * - iv ii iv vn en eu rn an gg zo ge;omega
  have x5 : 0 ≤ (e) := by clear * - en ii iv vn en eu rn an gg zo ge;omega
  have x6 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo ge;omega
  have x7 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x8 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo ge;omega
  have x9 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo ge;omega
  have KW : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo ge;omega
  have LH : 0 ≤ (Pm) := by clear * - zn ii iv vn en eu rn an gg zo ge;omega
  have LS : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-4)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have LU : 0 ≤ (k)+(-1)*(r)+(w)+4*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo ge;omega
  have Kp : 0 ≤ (u)+(-2)*((u/2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KN : 0 ≤ (-1)*(u)+2*((u/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have La : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Ku : 0 ≤ (a)+(-2)*((a/2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KV : 0 ≤ (-1)*(a)+2*((a/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have KL : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo ge;omega
  have MI : (0 ≤ (-1)*(v) ∨ 0 ≤ (-1)*(a)+1) := by clear * - va vn ii iv vn en eu rn an gg zo ge;omega
  have MU : (0 ≤ (-1)*(v) ∨ 0 ≤ (a)+(-1)) := by clear * - va vn ii iv vn en eu rn an gg zo ge;omega
  have MJ : (0 ≤ (e)+(-1) ∨ (0 ≤ (i)+(-1) ∨ (0 ≤ (a)+(-3) ∨ (0 ≤ (-1)*(a)+1 ∨ 0 ≤ (M)+(-2))))) := by clear * - me en ii ii iv vn en eu rn an gg zo ge;omega
  have MD : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo ge;omega
  have Mq : 0 ≤ (-1)*(Pm) := by clear * - zz ii iv vn en eu rn an gg zo ge;omega
  have NJ : 0 ≤ (-1)*(v)+(e) := by clear * - ve vn ii iv vn en eu rn an gg zo ge;omega
  have Ms : (0 ≤ (-1)*(e) ∨ (0 ≤ (-1)*(r)+2 ∨ (0 ≤ (a)+(-2) ∨ (0 ≤ (i)+(-1) ∨ 0 ≤ (M)+(-2))))) := by clear * - mo ge en ii ii iv vn en eu rn an gg zo ge;omega
  have Lr : (0 ≤ (-1)*(e) ∨ (0 ≤ (-1)*(r)+2 ∨ (0 ≤ (a)+(-2) ∨ (0 ≤ (-1)*(a) ∨ 0 ≤ (M)+(-2))))) := by clear * - mo ge en ii ii iv vn en eu rn an gg zo ge;omega
  have NP : (0 ≤ (-1)*(e) ∨ (0 ≤ (-1)*(r)+2 ∨ (0 ≤ (a)+(-1) ∨ (0 ≤ (i)+(-1) ∨ 0 ≤ (M)+(-3))))) := by clear * - mt ge en ii an ii iv vn en eu rn an gg zo ge;omega
  have Nb : 0 ≤ (r)+(w)+(-8)*(G)+(-1)*(a) := by clear * - wm ii iv vn en eu rn an gg zo ge;omega
  have Nk : 0 ≤ (-1)*(r)+(-1)*(w)+8*(G)+(a) := by clear * - wm ii iv vn en eu rn an gg zo ge;omega
  have OV : 0 ≤ (i)+(-4)*(v)+2*(r)+(-1)*(w) := by clear * - wv ii iv vn en eu rn an gg zo ge;omega
  have PK : 0 ≤ 5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+16*(G)+2 := by clear * - wp ii iv vn en eu rn an gg zo ge;omega
  have O9 : 0 ≤ (tw)+2 := by clear * - tl ii iv vn en eu rn an gg zo ge;omega
  have RG : 0 ≤ (e)+(-1)*(u)+(tw)+(-4)*(((e-u)/4)) := by clear * - tc ii iv vn en eu rn an gg zo ge;omega
  have Ri : 0 ≤ (e)+(-1)*(u)+(-4)*(((e-u)/4)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have TU : 0 ≤ (-1)*(e)+(u)+4*(((e-u)/4))+3 := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have TG : 0 ≤ (-16)*(i)+3*(b)+12*(v)+(-4)*(k)+(-5)*(r)+2*(e)+4*(w)+8*(G)+(-1)*(M)+(-16)*((G/2))+(-2)*((a/2))+(-2)*(tw)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo ge;omega
  have VE : (0 ≤ (((e-u)/4))+1 ∨ 0 ≤ (-1)*(((e-u)/4))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have VX : (0 ≤ ((u/2))+(-2) ∨ 0 ≤ (-1)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xa : (0 ≤ ((r/2))+(-2) ∨ 0 ≤ (-1)*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xd : (0 ≤ (r)+(-4) ∨ 0 ≤ (-1)*(r)+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have Xk : (0 ≤ ((a/2)) ∨ 0 ≤ (-1)*((a/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have pQ : (0 ≤ (tw) ∨ 0 ≤ (-1)*(tw)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have sN : (0 ≤ (G)+(-2) ∨ 0 ≤ (-1)*(G)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have sO : (0 ≤ ((G/2))+(-1) ∨ 0 ≤ (-1)*((G/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x46 : (0 ≤ (G)+(-3) ∨ 0 ≤ (-1)*(G)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x47 : (0 ≤ ((u/2))+(-8) ∨ 0 ≤ (-1)*((u/2))+7) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have yM : (0 ≤ (((e-u)/4))+4 ∨ 0 ≤ (-1)*(((e-u)/4))+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x49 : (0 ≤ (k)+(-9) ∨ 0 ≤ (-1)*(k)+8) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x50 : (0 ≤ ((r/2))+(-5) ∨ 0 ≤ (-1)*((r/2))+4) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x51 : (0 ≤ ((G/2))+(-2) ∨ 0 ≤ (-1)*((G/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x52 : (0 ≤ (r)+(-9) ∨ 0 ≤ (-1)*(r)+8) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x53 : (0 ≤ ((u/2))+(-3) ∨ 0 ≤ (-1)*((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x54 : (0 ≤ (k)+(-4) ∨ 0 ≤ (-1)*(k)+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x55 : (0 ≤ (((e-u)/4))+2 ∨ 0 ≤ (-1)*(((e-u)/4))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x56 : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x57 : (0 ≤ ((a/2))+(-1) ∨ 0 ≤ (-1)*((a/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x58 : (0 ≤ (a)+(-3) ∨ 0 ≤ (-1)*(a)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x59 : (0 ≤ (-8)*(i)+2*(b)+6*(v)+(-2)*(k)+(-3)*(r)+2*(e)+2*(w)+4*(G)+((r/2))+(-8)*((G/2))+(-1)*((a/2))+(-1)*(tw)+(-2) ∨ 0 ≤ 8*(i)+(-2)*(b)+(-6)*(v)+2*(k)+3*(r)+(-2)*(e)+(-2)*(w)+(-4)*(G)+(-1)*((r/2))+8*((G/2))+((a/2))+(tw)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x60 : (0 ≤ ((u/2))+(-4) ∨ 0 ≤ (-1)*((u/2))+3) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x61 : (0 ≤ (u)+(-2)*((u/2))+(-1) ∨ 0 ≤ (-1)*(u)+2*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x62 : (0 ≤ (i)+(-1)*(v)+(r)+(-1)*(w)+(-2)*(Pm)+(u)+(-2)*((u/2))+2 ∨ 0 ≤ (-1)*(i)+(v)+(-1)*(r)+(w)+2*(Pm)+(-1)*(u)+2*((u/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x63 : (0 ≤ (k)+(-2) ∨ 0 ≤ (-1)*(k)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x64 : (0 ≤ ((r/2))+(-1) ∨ 0 ≤ (-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x65 : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x66 : (0 ≤ (r)+(-3) ∨ 0 ≤ (-1)*(r)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x67 : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x68 : (0 ≤ 2*(i)+2*(r)+(-1)*(e)+(-3)*(w)+16*(G)+2*(a)+(-4)*((r/2))+(-1)*((a/2))+(-2) ∨ 0 ≤ (-2)*(i)+(-2)*(r)+(e)+3*(w)+(-16)*(G)+(-2)*(a)+4*((r/2))+((a/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x69 : (0 ≤ (-2)*(k)+(u)+(-2) ∨ 0 ≤ 2*(k)+(-1)*(u)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x70 : (0 ≤ (tw)+1 ∨ 0 ≤ (-1)*(tw)+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x71 : (0 ≤ (k)+(-8) ∨ 0 ≤ (-1)*(k)+7) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x72 : (0 ≤ (k)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(k)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x73 : (0 ≤ (-1)*(e)+(u)+(-1)*((u/2))+2*(((e-u)/4))+1 ∨ 0 ≤ (e)+(-1)*(u)+((u/2))+(-2)*(((e-u)/4))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x74 : (0 ≤ ((r/2))+(((e-u)/4)) ∨ 0 ≤ (-1)*((r/2))+(-1)*(((e-u)/4))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x75 : (0 ≤ (i)+(-2)*(v)+(r)+(-4)*(G)+((r/2))+(-1) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+4*(G)+(-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x76 : (0 ≤ 2*(i)+(-2)*(v)+(k)+(e)+(-4)*(G)+((r/2))+(-1) ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(k)+(-1)*(e)+4*(G)+(-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x77 : (0 ≤ (u)+(-6) ∨ 0 ≤ (-1)*(u)+5) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x78 : (0 ≤ (i)+(-2)*(v)+(-1)*(w)+4*(G)+(a)+((r/2)) ∨ 0 ≤ (-1)*(i)+2*(v)+(w)+(-4)*(G)+(-1)*(a)+(-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x79 : (0 ≤ (-2)*(k)+(u) ∨ 0 ≤ 2*(k)+(-1)*(u)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x80 : (0 ≤ 2*((r/2))+(((e-u)/4))+(-3) ∨ 0 ≤ (-2)*((r/2))+(-1)*(((e-u)/4))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x81 : (0 ≤ (u)+(-2)*((r/2))+(-3) ∨ 0 ≤ (-1)*(u)+2*((r/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x82 : (0 ≤ (-2)*(w)+(u)+7 ∨ 0 ≤ 2*(w)+(-1)*(u)+(-8)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x83 : (0 ≤ (-7)*(i)+2*(b)+4*(v)+(-2)*(k)+(-3)*(r)+2*(e)+(w)+8*(G)+(a)+2*((r/2))+(-8)*((G/2))+(-1)*((a/2))+(-1)*(tw)+(-3) ∨ 0 ≤ 7*(i)+(-2)*(b)+(-4)*(v)+2*(k)+3*(r)+(-2)*(e)+(-1)*(w)+(-8)*(G)+(-1)*(a)+(-2)*((r/2))+8*((G/2))+((a/2))+(tw)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x84 : (0 ≤ (k)+(w)+(-1)*(u)+(-5) ∨ 0 ≤ (-1)*(k)+(-1)*(w)+(u)+4) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x85 : (0 ≤ (-2)*(k)+(w) ∨ 0 ≤ 2*(k)+(-1)*(w)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x86 : (0 ≤ (w)+3*(((e-u)/4))+(-1) ∨ 0 ≤ (-1)*(w)+(-3)*(((e-u)/4))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x87 : (0 ≤ (w)+(-2)*((u/2))+(-1) ∨ 0 ≤ (-1)*(w)+2*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x88 : (0 ≤ (w)+(-1)*(u)+(-1) ∨ 0 ≤ (-1)*(w)+(u)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x89 : (0 ≤ (w)+4*(((e-u)/4))+1 ∨ 0 ≤ (-1)*(w)+(-4)*(((e-u)/4))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x90 : (0 ≤ (k)+(-3)*(G) ∨ 0 ≤ (-1)*(k)+3*(G)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x91 : (0 ≤ (k)+(((e-u)/4))+(-2) ∨ 0 ≤ (-1)*(k)+(-1)*(((e-u)/4))+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x92 : (0 ≤ ((u/2))+2*(((e-u)/4))+1 ∨ 0 ≤ (-1)*((u/2))+(-2)*(((e-u)/4))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x93 : (0 ≤ (w)+(-2)*((r/2))+(-3) ∨ 0 ≤ (-1)*(w)+2*((r/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x94 : (0 ≤ (-1)*(((e-u)/4))+(-3) ∨ 0 ≤ (((e-u)/4))+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x95 : (0 ≤ (r)+(-3)*(G) ∨ 0 ≤ (-1)*(r)+3*(G)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x96 : (0 ≤ (w)+3*(tw)+(-2) ∨ 0 ≤ (-1)*(w)+(-3)*(tw)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x97 : (0 ≤ (k)+(tw)+(-3) ∨ 0 ≤ (-1)*(k)+(-1)*(tw)+2) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x98 : (0 ≤ (k)+(-3)*(G)+(-1) ∨ 0 ≤ (-1)*(k)+3*(G)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have x99 : (0 ≤ (k)+(-1)*(r)+(-1) ∨ 0 ≤ (-1)*(k)+(r)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have BWC : (0 ≤ (k)+(-3)*(r)+9 ∨ 0 ≤ (-1)*(k)+3*(r)+(-10)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have BWD : (0 ≤ (a)+(-1) ∨ 0 ≤ (-1)*(a)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have BZ0 : (0 ≤ (-1)*(r)+2 ∨ 0 ≤ (r)+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  have BZ1 : (0 ≤ (-8)*(i)+2*(b)+6*(v)+(-2)*(k)+(-2)*(r)+2*(w)+4*(G)+(-1)*((r/2))+(-8)*((G/2))+(-1)*((a/2))+(-1)*(tw)+(-2) ∨ 0 ≤ 8*(i)+(-2)*(b)+(-6)*(v)+2*(k)+2*(r)+(-2)*(w)+(-4)*(G)+((r/2))+8*((G/2))+((a/2))+(tw)+1) := by clear * - ii ii iv vn en eu rn an gg zo ge;omega
  exact P3.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (i)) (.leaf (b))) (.branch 3 (.leaf (v)) (.branch 4 (.leaf (k)) (.leaf (r))))) (.branch 7 (.branch 6 (.leaf (e)) (.leaf (w))) (.branch 8 (.leaf (G)) (.branch 9 (.leaf (a)) (.leaf (Pm)))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (u)) (.leaf (n))) (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2)))))) (.branch 18 (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2))))) (.branch 19 (.leaf (tw)) (.branch 20 (.leaf (((e-u)/4))) (.leaf (((e+n)/4)))))))) ⟨⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨⟨x9,KW⟩,⟨LH,LS⟩⟩⟩⟩,⟨⟨⟨LU,⟨Kp,KN⟩⟩,⟨La,⟨Ku,KV⟩⟩⟩,⟨⟨KL,⟨MI,MU⟩⟩,⟨⟨MJ,MD⟩,⟨Mq,NJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ms,⟨Lr,NP⟩⟩,⟨Nb,⟨Nk,OV⟩⟩⟩,⟨⟨PK,⟨O9,RG⟩⟩,⟨⟨Ri,TU⟩,⟨TG,VE⟩⟩⟩⟩,⟨⟨⟨VX,⟨Xa,Xd⟩⟩,⟨Xk,⟨pQ,sN⟩⟩⟩,⟨⟨sO,⟨x46,x47⟩⟩,⟨⟨yM,x49⟩,⟨x50,x51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨x52,⟨x53,x54⟩⟩,⟨x55,⟨x56,x57⟩⟩⟩,⟨⟨x58,⟨x59,x60⟩⟩,⟨⟨x61,x62⟩,⟨x63,x64⟩⟩⟩⟩,⟨⟨⟨x65,⟨x66,x67⟩⟩,⟨x68,⟨x69,x70⟩⟩⟩,⟨⟨x71,⟨x72,x73⟩⟩,⟨⟨x74,x75⟩,⟨x76,x77⟩⟩⟩⟩⟩,⟨⟨⟨⟨x78,⟨x79,x80⟩⟩,⟨x81,⟨x82,x83⟩⟩⟩,⟨⟨x84,⟨x85,x86⟩⟩,⟨⟨x87,x88⟩,⟨x89,x90⟩⟩⟩⟩,⟨⟨⟨x91,⟨x92,x93⟩⟩,⟨x94,⟨x95,x96⟩⟩⟩,⟨⟨x97,⟨x98,x99⟩⟩,⟨⟨BWC,BWD⟩,⟨BZ0,BZ1⟩⟩⟩⟩⟩⟩⟩
end C78x140
namespace C78x145
variable {i b v k r e w g a z u n D M tw H t xx yn:ℤ}
namespace P0
private def Xo:Lean.RArray ugQ.Lh:=(MF 24 (MF 12 (MF 6 (MF 3 Bm8 (MF 4 D42 (MF 5 _kE DdF))) (MF 9 FON (MF 10 (Ni (MS MR Gju)) (MF 11 (Ni (MS MR Gjv)) FxQ)))) (MF 18 (MF 15 (MF 13 (Ni EK4) (MF 14 DRh (Ni (PY (MS MR (KR (KR (KR _kF DG4) Fxp) Bdb)) FxK)))) (MF 16 DG8 (MF 17 Czb A8Y))) (MF 21 (MF 19 FOC (MF 20 (Ni EK8) (Ni ELC))) (MF 22 Gjw (MF 23 (Ni EcU) (Ni ExK)))))) (MF 36 (MF 30 (MF 27 (MF 25 (Ni EcO) (MF 26 EcM (Ni FOe))) (MF 28 (Ni Fxf) (MF 29 (Ni (PY (MS MR (KR D46 AOO)) (MS MR Fxt))) D40))) (MF 33 (MF 31 (Ni DG7) (MF 32 Czf DqL)) (MF 34 EK6 (MF 35 (Ni DRl) (Ni (PY (MS MR (KR (KR (KR (KR _kF _kP) D4z) A7X) AOO)) (MS MR (KR (KR (KR AmN _kQ) DG1) Aw8)))))))) (MF 42 (MF 39 (MF 37 Bde (MF 38 (Ni (PY (MS MR (KR _kY B5u)) (MS MR (KR (KR _kX EcD) AOO)))) (Ni (PY (MS MR (KR (KR (KR (KR DG1 _ky) A0R) A7X) AOO)) (MS MR (KR (KR (KR D4z CNd) BD3) Aw8)))))) (MF 40 (Ni (PY (MS MR (KR (KR _kP D46) AOO)) (MS MR (KR _kQ Fxt)))) (MF 41 (Ni (PY (MS MR (KR (KR _kP BpZ) AOO)) (MS MR (KR _kQ Bvb)))) (Ni (PY (MS MR (KR _kB BD3)) (MS MR (KR (KR _kx A0R) AOO))))))) (MF 45 (MF 43 (Ni (PY (MS MR (KR (KR (KR DRZ D4z) A7X) AOO)) (MS MR (KR (KR (KR _kk _kw) DG1) Aw8)))) (MF 44 (Ni FOU) (Ni (PY (MS MR (KR (KR (KR (KR _kP D4z) CNd) Aw8) AOO)) (MS MR (KR (KR (KR _kQ DG1) _ky) A7X)))))) (MF 46 (Ni (PY (MS MR (KR (KR _kF _kP) AOO)) (MS MR (KR AmN _kQ)))) (MF 47 (Ni HoU) (Ni (PY (MS MR (KR _kw A0R)) (MS MR (KR (KR _kv BD3) AOO))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 19
private abbrev Kz:=KA 25
private abbrev Lm:=KA 24
private abbrev ML:=KA 18
private abbrev lle:=BE 1069710
private abbrev llf:=BE 1410
private def Zu:=BE 132484 0xc41003
private def ddb:=llf 0x153
private def ddc:=BE 394630 0x806872012229
private def ddd:=BE 131972 0x5812723
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 23 (KM (Lm (BE 922255 0x178464442da1fe48f805c451706523045) Zu) (KM (Kz (ML (KA 26 (lle 0x23e62020002162263e0001f42ca40e8) (lle 0x363e62021e0216221c23e3c01f425241)) (BE 1069454 0x1f001c4081022cc0023e0803d00098880b6)) (BE 1053326 0x3fe88c8880ba331f00b84618a2302216c)) (KM (BE 922510 0x2310840c483fc447e88b170460442d8) (KM (ML (Lm (BE 790926 0x2e22001135097f00063c03c5a0075a) Zu) (BE 922510 0x2310844c403fc447e88b170460442d8)) (KM (KA 14 (ML (KA 27 (Lm (BE 668559 0x425c22000000c8d50061d1950c7b8) Zu) (BE 795535 0x21b8e30c3062f03e1fc3e1aace1796a1e8)) (BE 930703 0x46081020520cd10e03f384317086204a8)) (ML (Lm (BE 921998 0x1788d243735801ffa0887c03c5c5a00ede) Zu) (BE 922253 0x464441b88aff90220f809c5c6b76c))) (KM (Kz (ML (lle 0x1f3101010118111911f0200fa000f594010) (lle 0xf988080809c0008f81007d0007ac442016c)) (BE 1069966 0xff9880402010c0e44231fa83584410140)) (KA 28 (KA 29 (Lm (ML (BE 922511 0xd89b3823100400467fd0fd11266c441e8) (BE 922510 0xa11880200333fe87e88b17046044308)) Zu) (Kz (ML (lle 0x1602be62020002002263e02342ca40f0) (lle 0x580af98808000800c98f808d0009c420184)) (BE 1053582 0x1712ff9118802058fd08a199118088308))) (ML (BE 938894 0x18e44021a0086822190ff4f541ac50040) (BE 922510 0x231084206201fe87e88b170460442f8))))))))) (KA 30 (ML (KA 29 (Lm (Kz (BE 934799 0x10027e1e20000026a1023c014042ba168) (BE 934799 0x8013ff1e20000026a104063c4042ba168)) Zu) (Kz (KA 26 (BE 934797 0x100a421e402026a0c23dc04341988) (BE 934542 0x4055e3d008004d4c11e42810015b0)) (BE 934798 0x8053ff40000026a104063c404339968))) (KA 31 (Kz (BE 1069968 0x2ebf20804022c00047c04a211340aca20802d8) (BE 1069968 0x175ffa0804022c0008463e2211340aca20802d8)) (BE 132228 0xe2c43))) (KA 14 (KA 27 (KA 34 (KA 35 (KA 36 (KA 32 (KA 33 (KA 37 (BE 803726 0x3cf1d8400000240de00a0219c141aa) (BE 132483 0x3408d)) (BE 263046 0x286502dca1)) (BE 803726 0x39b590800000581fc00b8404003f52e0)) (KM (BE 799632 0x6619ce00fc00001b58061c158224c86941aa) (KM (KA 38 (BE 938898 0xbe72467cdb00fc60301a0c1e1f0df08e760f0d0dcf41e0) (BE 132232 0x9986338446)) (KM (BE 787344 0x316100fc30180c66c30787c462347869ae5a0f0) (KM ddb (KM (llf 0x1d3) (KM (llf 0x213) (KA 39 (Kz (BE 918416 0xeaa0cf2bc7e81907489ae1196608834cb934110) (BE 1340303 0xf3da9693ffa0e21c981c7f1f8238b616a6bc5a8140)) (BE 132484 0x90c053))))))))) (BE 132231 0x40c3580a4)) (ML (Lm (Kz (BE 791440 0x6f8897e1798423ad40894611a228b836f78) (BE 1069712 0x47ff2e420202628263e444400f41586a40e0)) Zu) (BE 787344 0x30e100fc30180ce6830787c462347869ae5a0f0))) (KM (Lm (Kz (BE 934544 0x7c590000013d1e02810007a150c5821) (BE 930704 0x3fe05c8000009d818f022045c1a187041)) Zu) (KM (KA 32 (KA 36 (KA 37 (BE 1069967 0x7f04b011e2830180c2e3e0df81911c11de8a85a1) (BE 132483 0x3408d)) (KA 40 (BE 795535 0x17b2adec732082046e15e1a86adba9a9b9) (BE 132228 0xe30a8))) (KA 26 (BE 799631 0x21d6644817295703e11846b842c50178) (BE 799632 0x8749b21808172cce0e07c2308d708b0098))) (KM (BE 1192848 0x15670e1c0cf58f8e1807f047823d601ad8be46b03d8) (KM (llf 0xf3) (KM (Lm (Kz (BE 787089 0x46fe5e8606063800f0c458c8e44695c6e6878) (BE 1335953 0xa8e3f05fa381c0e0098e060e7c11e08f861a9bc6eb51e8)) Zu) (KM (Kz (Lm (BE 1204880 0x113f8a4860301894bc23f035188c00f68a8422d1) Zu) (BE 1200783 0x44fff0c0c0c096f88cc7e08e08e00fd2a0b9d1)) (KA 32 (KA 36 (Lm (Kz (BE 1069968 0x1b332404be08e440201008681af7a0d1d462751) (BE 1201040 0xd9992037f811c880402010d0daf1a0d1d462751)) Zu) (KA 41 (KA 28 (BE 787344 0x8e0ce2628aa0442a585c341a4587022544e1) (BE 132484 0x1e6053)) (BE 131972 0x411f003))) (Lm (Kz (BE 934545 0x11e01b7f24983060caec46a388f11905092b014c) (BE 1069968 0x22dff17108040201101c7c44226815830901d0)) Zu))))))))) (KA 42 (KA 43 (KM (BE 922511 0xc40a78420b641fe223e08c11b1162e08c089) (KM (KA 31 (BE 1205392 0xf965f86271c038071ffe0380607e023c08f3d4378f507a0) (BE 132228 0x5ed86)) (KM (BE 1205135 0x18803f1c0701c0dd5ff81c060fc08f047bd4ef1d43d0) (KM ddb (KM (BE 132228 0x66a8e) (KM (KA 44 (Kz (BE 1475216 0x10f812c9fe1302604d490b3f04c0b12b16661cc3001eee618038) (BE 1606288 0x43e04b9ffc2604c09a922260582cfc2b16661cc3001eee618038)) (BE 132230 0x20c5182a)) (KA 45 (KA 33 (BE 922767 0xc657ea0820840ff21f0230233113170230111) (KA 32 (BE 263558 0x5c0c358281) (BE 1057935 0xc7133302040824d0bf90bc06a03530623100590))) (BE 132483 0x2170e)))))))) (KA 46 (KM (Lm (Kz (BE 1069966 0x4053fc2e2122f90047dc422681583062081) (BE 1069966 0x2029ffe2e2122f901c7c4422681583062081)) Zu) (KM (KA 27 (ML (KA 33 (BE 799628 0x33afa4602a0d440feb81104774) ddc) (llf 0x312)) (Kz (BE 1204877 0x3012fb3fa0d2e6211faa18c46007b4a54d1) (BE 1204877 0x18097d9ffe0d2e624a08fc8c46007b4a54d1))) (KM (llf 0x2f3) (KM ddb (KM (BE 132228 0xd5124) (KM (Lm (Kz (BE 1069966 0x1222811ff0b8848be4c223ee211340aca2081) (BE 1205134 0x190c019d14ffc5e21952311c7e2308cda15cda1)) Zu) (KA 27 (ML (KA 28 (KA 47 (BE 1074063 0x5e6990e701bc70cd0310c5ae7fe5407c176231e4d75) ddd) (BE 938895 0x93c87301bd2c2ec0848640d67fd3c1744478ab3)) (llf 0x312)) (Lm (Kz (BE 1205134 0x3012fd8fe1788691047e5418c23368570349a1) (BE 1205134 0x18097ec7ff178869112811f88c23368570349a1)) Zu)))))))) (KA 27 (ML (KM (Lm (BE 791439 0x451720001686a048fe023c110468b14) Zu) (KM (KA 33 (BE 799630 0x5b48c00000506a207f00781104774) ddc) (KM (llf 0x2f3) (KM ddb (KM (BE 132228 0xd5124) (KM (KA 47 (BE 803727 0x59c007f840000005a1a86e3f80170808555) ddd) (BE 1412 0xc0013))))))) (llf 0x312)) (KA 47 (Kz (BE 1204880 0x17809fb9fd060301a7847e06123188c00f68ae3f4d1) (BE 1204880 0xbc04fdcfff060301a78861211f9188c00f68ae3f4d1)) ddd)))) (BE 132232 0xd98a501660))))) h (by decide+kernel)

end P0
namespace P1
private def Xo:Lean.RArray ugQ.Lh:=(MF 6 (MF 3 Bm8 (MF 4 D42 (MF 5 Bf6 (Ni FxJ)))) (MF 9 (MF 7 DRh (MF 8 (Ni (PY DRa (PY (MS MR (KR Fxi Gjp)) (MS MR (KR (KR HoE (Uy 64 _kX)) Bh4))))) DG8)) (MF 11 (MF 10 Byo (Ni (MS MR ELH))) (MF 12 (Ni HoV) (Ni EcU)))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 7 (BE 921997 0x1218a3d00f88c221711844b6) (KA 7 (BE 1057165 0x330ca87b007e238461688e1196e) (BE 1343885 0x4c133eca7e130009f2cc591ccb316472e))) h (by decide+kernel)

end P1
namespace P2
private def Xo:Lean.RArray ugQ.Lh:=(MF 17 (MF 8 (MF 4 (MF 2 (MF 1 _kd EKu) (MF 3 D42 _kE)) (MF 6 (MF 5 DdF Czd) (MF 7 Bf6 D4n))) (MF 12 (MF 10 (MF 9 (Ni (MS MR Gju)) (Ni (MS MR Gjv))) (MF 11 DRh DG8)) (MF 14 (MF 13 Byo DqA) (MF 15 (Ni (MS MR _ky)) (MF 16 (Ni (MS MR CNd)) (Ni (MS MR (KR (KR DRZ BpZ) Adm)))))))) (MF 26 (MF 21 (MF 19 (MF 18 FOC (Ni ELC)) (MF 20 Gjw (Ni EcU))) (MF 23 (MF 22 CHu D40) (MF 24 (Ni DG7) (MF 25 (Ni EcO) Bde)))) (MF 30 (MF 28 (MF 27 DqL EK6) (MF 29 (Ni (PY (MS MR (KR Arz AOO)) GjP)) (Ni FOe))) (MF 32 (MF 31 Czf (Ni HoU)) (MF 33 (Ni Fxf) (MF 34 (Ni (PY (MS MR (KR D46 BLN)) (MS MR (KR Fxt BZG)))) DqJ))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 21 (BE 660112 0x2a000a20eda1e01e8e7e000fe407c) (KA 17 (KA 22 (KA 23 (BE 660112 0x2b0005a220f1e01e8e7e000f2c07c) (KA 24 (KA 25 (KA 26 (KA 27 (BE 664209 0xed5803e108626a0af217a03c6d55346d) (BE 263046 0x10c05021c81)) (BE 664209 0x18b5803e108ea0af217a03c6d55346c74)) (KA 28 (BE 664465 0x1eeb704106235015e20bc82d9549a1b0e8) (BE 398472 0x3c808001c4104))) (BE 131716 0x409642))) (KA 29 (BE 660366 0x2cb98021188dbe00fb451e510b8) (BE 656016 0x24036b4218089220e7861e8cf8a86a9))) (KA 30 (KA 31 (KA 25 (BE 656269 0x10bc236013d200b9bb99593099) (KA 28 (BE 656015 0x8aa700f8801fa00e0bb740b553f1a44) (BE 1069966 0x833cf44373001a0781a0389c38841730))) (KA 29 (KA 28 (KA 32 (BE 660368 0x2aff00fc000a2073683c00f2391f200f8) (KA 33 (BE 660111 0x29f013c04c7463e03e00f453dac445c) (BE 533135 0x222f01381018d07887803d6e522d))) (BE 1069967 0x410830871cfd300090ca0781a0389c38841730)) (KA 34 (KA 27 (BE 664209 0x15ce806e108ea0712f217a03c6d55fc6d) (BE 263304 0xd11d511c4101)) (BE 664209 0xc401f5809e108ea0af217a03c6d55346c74)))) (BE 132228 0xe2c42)))) h (by decide+kernel)

end P2
namespace P3
private def Xo:Lean.RArray ugQ.Lh:=(MF 97 (MF 48 (MF 24 (MF 12 (MF 6 (MF 3 (MF 1 _kd (MF 2 EKu D42)) (MF 4 _kW (MF 5 Czd Bf6))) (MF 9 (MF 7 Byo (MF 8 (Ni (MS MR (KR (KR Fw1 Fxp) Bdb))) Fxd)) (MF 10 (Ni (MS MR (KR (KR Bdd (Uy 32 _kX)) BZG))) (MF 11 DRh (Ni HoV))))) (MF 18 (MF 15 (MF 13 DG8 (MF 14 (Ni (PY DdC FOZ)) (Ni (MS MR (KR DRZ (Uy (-2) B5x)))))) (MF 16 (Ni (MS MR (KR (KR (KR (KR (KR _kF _kA) _kP) Adm) CDq) DdA))) (MF 17 (Ni (MS MR (KR (KR DG0 EK3) BB5))) (Ni (PY (MS MR DG0) (PY (MS MR (KR DRZ Fxp)) (PY (MS MR (KR (KR (KR DG0 A4Q) AhY) BB5)) (PY (MS MR (KR (KR (KR (KR BpZ A4Q) AhY) B5x) BB5)) (MS MR (KR (KR (KR CrU _ks) _kU) AhY)))))))))) (MF 21 (MF 19 (Ni (PY Hnx (PY (MS MR (KR _kv D4p)) (PY FOf (PY (MS MR (KR _kF CSb)) (PY DdB (PY EcE (MS MR (KR Cdx B93))))))))) (MF 20 (Ni EcU) (Ni (PY (MS MR (KR A0R B93)) (MS MR (KR BD3 CDr)))))) (MF 22 EcK (MF 23 ExJ (Ni ExK)))))) (MF 36 (MF 30 (MF 27 (MF 25 DqL (MF 26 (Ni (PY (MS MR (KR AhY (_pb (-11)))) (MS MR (KR BPU (_pb 10))))) (Ni (PY EcV Gj5)))) (MF 28 (Ni (PY (MS MR (KR Aw8 CSb)) (MS MR (KR A7X DRm)))) (MF 29 (Ni (PY (MS MR (KR _kF D4p)) Gj6)) (Ni (PY (MS MR (KR ExO A0R)) (MS MR (KR (KR Bf7 BD3) AOO))))))) (MF 33 (MF 31 EK6 (MF 32 (Ni (PY (MS MR (KR (KR (KR (KR _ks BpZ) BCw) Aw8) BLN)) (MS MR (KR (KR (KR (KR _kA Bvb) CDq) A7X) BZG)))) DqJ)) (MF 34 (Ni (PY (MS MR (KR _kF CSb)) (MS MR (KR AmN DRm)))) (MF 35 (Ni (PY (MS MR (KR (KR (KR ELE BpZ) A0R) AOO)) (MS MR (KR (KR ELB Bvb) BD3)))) (Ni (PY (MS MR (KR Aw8 CSa)) (MS MR (KR A7X Bh4)))))))) (MF 42 (MF 39 (MF 37 (Ni (PY (MS MR Gj7) (MS MR (KR Gj3 AOO)))) (MF 38 (Ni (PY _kt (MS MR (KR _kA AOO)))) (Ni (PY (MS MR (KR (KR CDq AhY) DqM)) (MS MR (KR (KR BCw BPU) (_pb 8))))))) (MF 40 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR HoP D48) (Uy (-6) _kv)) D47) DG4) (Uy 18 _kX)) Fxq) ExR) (Uy (-4) B5u)) CSa)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR HoQ FOa) (Uy 6 _kv)) D4o) DdD) (Uy (-18) _kX)) ELF) Ew0) (Uy 4 B5u)) Bh4)))) (MF 41 (Ni (PY (MS MR (KR (KR _kv A7X) AOO)) (MS MR (KR _kw Aw8)))) D40))) (MF 45 (MF 43 (Ni (PY (MS MR (KR AhY DqM)) (MS MR (KR BPU (_pb 8))))) (MF 44 (Ni (PY Gjy Gjz)) (Ni (PY (MS MR (KR _kb A9M)) (MS MR (KR _kk BB5)))))) (MF 46 (Ni (PY (MS MR (KR (KR (KR (KR (KR AmN _ks) BpZ) BCw) Aw8) BZG)) (MS MR (KR (KR (KR (KR (KR _kF _kA) Bvb) CDq) A7X) BLN)))) (MF 47 (Ni (PY Gjb DRd)) CHu)))))) (MF 72 (MF 60 (MF 54 (MF 51 (MF 49 (Ni (PY (MS MR (KR (KR (KR (KR _kb D4o) _kQ) (Uy 7 _kX)) DRm)) (MS MR (KR (KR (KR (KR _kk D47) _kP) (Uy (-7) _kX)) CSb)))) (MF 50 (Ni (PY (MS MR (KR _kv CSb)) FOf)) (Ni (PY (MS MR (KR (KR DRn AhY) A9M)) (MS MR (KR (KR CrS BPU) BB5)))))) (MF 52 (Ni (PY (MS MR (KR FOb BZG)) (MS MR (KR FOY BLN)))) (MF 53 (Ni (PY (MS MR (KR DGz AOO)) (MS MR Ewx))) (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR HoP (Uy (-7) _kF)) ExE) D47) DdD) (Uy 18 _kX)) Fxq) (Uy 10 Aw8)) (Uy (-4) B5u)) AhY) B93)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR HoQ (Uy 7 _kF)) EK7) D4o) DG4) (Uy (-18) _kX)) ELF) (Uy (-10) Aw8)) (Uy 4 B5u)) BPU) CDr))))))) (MF 57 (MF 55 (Ni (PY (MS MR (KR FxX BLN)) (MS MR (KR FxY BZG)))) (MF 56 (Ni HoK) (Ni (PY (MS MR (KR Gj7 CDr)) (MS MR (KR Gj3 B93)))))) (MF 58 (Ni (PY (MS MR (KR (KR (KR EcS CrS) _kQ) AOO)) (MS MR (KR (KR Fxm DRn) _kP)))) (MF 59 (Ni Gjo) (Ni (PY (MS MR (KR (KR (KR (KR (KR D45 _kQ) BpZ) Fxr) Aw8) BB5)) (MS MR (KR (KR (KR (KR (KR FOX _kP) Bvb) Fxs) A7X) A9M)))))))) (MF 66 (MF 63 (MF 61 (Ni (PY (MS MR (KR FOc AhY)) (MS MR (KR (KR FOd BPU) AOO)))) (MF 62 (Ni (PY (MS MR (KR (KR Fxs Aw8) CDr)) (MS MR (KR (KR Fxr A7X) B93)))) (Ni (PY (MS MR (KR (KR _kF CrU) (_pb 6))) (MS MR (KR (KR AmN CkT) D4p)))))) (MF 64 (Ni (PY (MS MR Ewx) (MS MR (KR DGz AOO)))) (MF 65 FxW (Ni (PY (MS MR (KR A0R CSb)) (MS MR (KR BD3 DRm))))))) (MF 69 (MF 67 (Ni (PY (MS MR (KR B5x CSb)) (MS MR (KR CrV DRm)))) (MF 68 (Ni (PY Gj0 Gj1)) (Ni (PY (MS MR (KR Aw8 (_pb (-16)))) (MS MR (KR A7X (_pb 15))))))) (MF 70 (Ni (PY (MS MR (KR _kF (_pb (-17)))) (MS MR (KR AmN (_pb 16))))) (MF 71 (Ni (PY (MS MR (KR A0R DqM)) (MS MR (KR BD3 (_pb 8))))) (Ni (PY (MS MR (KR (KR _kP Ew0) AOO)) (MS MR (KR _kQ ExR))))))))) (MF 84 (MF 78 (MF 75 (MF 73 (Ni (PY (MS MR (KR (KR (KR (KR (KR EcS _kv) Cdx) BD3) CrV) AOO)) (MS MR (KR (KR (KR (KR Fxm _kw) A4Q) A0R) B5x)))) (MF 74 (Ni (PY (MS MR (KR B2A B93)) (MS MR (KR (KR _kw DqN) CDr)))) (Ni (PY (MS MR (KR CDq Aw8)) (MS MR (KR (KR BCw A7X) AOO)))))) (MF 76 (Ni (PY (MS MR (KR (KR (KR BpZ BCw) Aw8) BLN)) (MS MR (KR (KR (KR Bvb CDq) A7X) BZG)))) (MF 77 (Ni (PY (MS MR (KR B5x A9M)) (MS MR (KR CrV BB5)))) (Ni (PY (MS MR (KR _kQ (_pb 9))) (MS MR (KR _kP (_pb (-10))))))))) (MF 81 (MF 79 (Ni (PY (MS MR (KR (KR ELE _kQ) Bh4)) (MS MR (KR (KR ELB _kP) CSa)))) (MF 80 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (Uy 21 _kb) (Uy (-11) _kl)) D48) CrU) (Uy 12 _ks)) (Uy (-6) _kP)) (Uy (-28) _kX)) Fxq) (Uy 20 A0R)) (Uy 4 Aw8)) (Uy 24 B5u)) (Uy 3 AhY)) (_pb 34))) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (Uy (-21) _kb) (Uy 11 _kl)) FOa) CkT) (Uy (-12) _ks)) (Uy 6 _kP)) (Uy 28 _kX)) ELF) (Uy (-20) A0R)) (Uy (-4) Aw8)) (Uy (-24) B5u)) (Uy (-3) AhY)) (_pb (-35)))))) (Ni (PY (MS MR (KR BPU Bh4)) (MS MR (KR AhY CSa)))))) (MF 82 (Ni (PY (MS MR (KR (KR (KR (KR (KR EcS _kv) BpZ) Cdx) A0R) AOO)) (MS MR (KR (KR (KR (KR Fxm _kw) Bvb) A4Q) BD3)))) (MF 83 (Ni (PY (MS MR (KR B5x B93)) (MS MR (KR CrV CDr)))) (Ni (PY (MS MR (KR _kP (_pb (-13)))) (MS MR (KR _kQ (_pb 12))))))))) (MF 90 (MF 87 (MF 85 (Ni (PY (MS MR (KR (KR A0R Aw8) (_pb (-10)))) (MS MR (KR (KR BD3 A7X) (_pb 9))))) (MF 86 (Ni Gjq) (Ni (PY (MS MR (KR (KR (KR (KR ELD AmN) CkT) _kQ) Aw8)) (MS MR (KR (KR (KR (KR (KR EcR _kF) CrU) _kP) A7X) AOO)))))) (MF 88 (Ni (PY (MS MR (KR _kw (_pb 7))) (MS MR (KR _kv BbT)))) (MF 89 (Ni (PY (MS MR (KR (KR A0R A7X) BZG)) (MS MR (KR (KR BD3 Aw8) BLN)))) (Ni (PY (MS MR (KR _ks BB5)) (MS MR (KR _kA A9M))))))) (MF 93 (MF 91 (Ni (PY (MS MR (KR (KR ELG Aw8) BZG)) (MS MR (KR (KR Gj4 A7X) BLN)))) (MF 92 (Ni (PY FOf (MS MR (KR _kv CSb)))) (Ni (PY (MS MR (KR B5x BLN)) (MS MR (KR CrV BZG)))))) (MF 95 (MF 94 (Ni (PY (MS MR FOb) (MS MR (KR FOY AOO)))) (Ni (PY (MS MR (KR Bvc DRm)) (MS MR (KR CrT CSb))))) (MF 96 (Ni (PY (MS MR (KR CrU _kP)) (MS MR (KR (KR CkT _kQ) AOO)))) (Ni (PY (MS MR (KR (KR (KR (KR AmN _ks) A0R) Aw8) BLN)) (MS MR (KR (KR (KR (KR _kF _kA) BD3) A7X) BZG))))))))))) (MF 146 (MF 121 (MF 109 (MF 103 (MF 100 (MF 98 (Ni (PY (MS MR (KR FOb AOO)) (MS MR FOY))) (MF 99 (Ni (PY (MS MR (KR (KR CrU _kP) AOO)) (MS MR (KR CkT _kQ)))) (Ni (PY Gj5 EcV)))) (MF 101 (Ni (PY (MS MR (KR _kv D4p)) (MS MR (KR _kw (_pb 6))))) (MF 102 (Ni (PY (MS MR (KR B5x D4p)) (MS MR (KR CrV (_pb 6))))) (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (Uy (-8) _kb) (Uy 9 _kl)) D48) (Uy (-6) _kv)) (Uy 4 _ks)) DG4) (Uy 14 _kX)) Fxq) ExR) EcD) B5x) B93)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (Uy 8 _kb) (Uy (-9) _kl)) FOa) (Uy 6 _kv)) DqC) DdD) (Uy (-14) _kX)) ELF) Ew0) B5u) CrV) CDr))))))) (MF 106 (MF 104 (Ni (PY (MS MR (KR (KR (KR (KR ELD _ks) _kQ) BCw) Aw8)) (MS MR (KR (KR (KR (KR (KR EcR _kA) _kP) CDq) A7X) AOO)))) (MF 105 (Ni (PY (MS MR (KR (KR (KR (KR ELE _ks) BpZ) A0R) A9M)) (MS MR (KR (KR (KR (KR ELB _kA) Bvb) BD3) BB5)))) (Ni (PY Gjz Gjy)))) (MF 107 (Ni (PY (MS MR (KR (KR (KR (KR DRZ Adm) BD3) CrV) AOO)) (MS MR (KR (KR (KR (KR _kk _kw) Cza) A0R) B5x)))) (MF 108 (Ni (PY (MS MR (KR AhY B93)) (MS MR (KR BPU CDr)))) (Ni (PY (MS MR (KR Cdx BB5)) (MS MR (KR A4Q A9M)))))))) (MF 115 (MF 112 (MF 110 (Ni (PY (MS MR (KR (KR D48 AhY) DRm)) (MS MR (KR (KR FOa BPU) CSb)))) (MF 111 (Ni (PY (MS MR (KR _kF (_pb (-11)))) (MS MR (KR AmN (_pb 10))))) (Ni (PY (MS MR (KR Aw8 (_pb (-11)))) (MS MR (KR A7X (_pb 10))))))) (MF 113 (Ni (PY (MS MR (KR (KR ELE BpZ) A0R)) (MS MR (KR (KR (KR ELB Bvb) BD3) AOO)))) (MF 114 (Ni (PY (MS MR (KR (KR _kb A0R) CrV)) (MS MR (KR (KR (KR _kk BD3) B5x) AOO)))) (Ni (PY Gj1 Gj0))))) (MF 118 (MF 116 (Ni (PY (MS MR (KR (KR ExO A0R) BB5)) (MS MR (KR (KR Bf7 BD3) A9M)))) (MF 117 (Ni (PY (MS MR (KR (KR D45 BpZ) A0R)) (MS MR (KR (KR (KR FOX Bvb) BD3) AOO)))) (Ni (PY (MS MR (KR (KR (KR (KR ELD _ks) BpZ) BCw) BZG)) (MS MR (KR (KR (KR (KR EcR _kA) Bvb) CDq) BLN)))))) (MF 119 (Ni (PY (MS MR FxX) (MS MR (KR FxY AOO)))) (MF 120 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR _kb ExE) (Uy 5 _ks)) _kQ) (Uy 7 _kX)) Fxu) BZG)) (MS MR (KR (KR (KR (KR (KR (KR _kk EK7) (Uy (-5) _ks)) _kP) (Uy (-7) _kX)) Fxv) BLN)))) (Ni (PY (MS MR (KR (KR ELG EK3) A9M)) (MS MR (KR (KR Gj4 DdA) BB5))))))))) (MF 133 (MF 127 (MF 124 (MF 122 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR _kb ExE) D4o) _kQ) (Uy 7 _kX)) Fxu) (_pb 9))) (MS MR (KR (KR (KR (KR (KR (KR _kk EK7) D47) _kP) (Uy (-7) _kX)) Fxv) (_pb (-10)))))) (MF 123 (Ni (PY (MS MR (KR (KR (KR BpZ BCw) Aw8) A9M)) (MS MR (KR (KR (KR Bvb CDq) A7X) BB5)))) (Ni (PY (MS MR (KR (KR DRn Aw8) (_pb 6))) (MS MR (KR (KR CrS A7X) D4p)))))) (MF 125 (Ni HoL) (MF 126 (Ni (PY (MS MR (KR DdA AhY)) (MS MR (KR (KR EK3 BPU) AOO)))) (Ni (PY (MS MR (KR (KR ELE A7X) AOO)) (MS MR (KR ELB Aw8))))))) (MF 130 (MF 128 (Ni (PY (MS MR (KR (KR (KR (KR D45 EK7) DdD) CrV) B93)) (MS MR (KR (KR (KR (KR FOX ExE) DG4) B5x) CDr)))) (MF 129 (Ni (PY (MS MR (KR (KR _kv CDq) AOO)) (MS MR (KR _kw BCw)))) (Ni (PY (MS MR (KR (KR A0R A7X) CDr)) (MS MR (KR (KR BD3 Aw8) B93)))))) (MF 131 (Ni (PY (MS MR (KR (KR CkN A0R) AOO)) (MS MR (KR (Uy 2 _kX) BD3)))) (MF 132 (Ni (PY (MS MR (KR (KR (KR (KR (KR Fw1 (Uy (-19) _kX)) (Uy 6 A0R)) DdA) (Uy 6 B5u)) BbT)) (MS MR (KR (KR (KR (KR (KR GjQ (Uy 19 _kX)) (Uy (-6) A0R)) EK3) (Uy (-6) B5u)) (_pb 7))))) (Ni (PY (MS MR (KR (KR CkS A0R) BZG)) (MS MR (KR (KR DqN BD3) BLN)))))))) (MF 139 (MF 136 (MF 134 (Ni (PY (MS MR (KR _kF CDq)) (MS MR (KR (KR AmN BCw) AOO)))) (MF 135 (Ni (PY (MS MR (KR (KR D45 A7X) AOO)) (MS MR (KR FOX Aw8)))) (Ni (PY (MS MR (KR (KR AhY B5x) (_pb (-13)))) (MS MR (KR (KR BPU CrV) (_pb 12))))))) (MF 137 (Ni (PY (MS MR (KR (KR Bvc Aw8) AOO)) (MS MR (KR CrT A7X)))) (MF 138 (Ni (PY (MS MR (KR (KR _kv Aw8) (_pb (-13)))) (MS MR (KR (KR _kw A7X) (_pb 12))))) (Ni (PY HoO (MS MR (KR _kF BbT))))))) (MF 142 (MF 140 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR EcP _kL) EK7) D4o) _kQ) BpZ) Adm) CDq) Aw8) A9M)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR Fxo EcL) ExE) D47) _kP) Bvb) Cza) BCw) A7X) BB5)))) (MF 141 (Ni (PY (MS MR (KR (KR (KR (KR _ks BpZ) A0R) Aw8) AOO)) (MS MR (KR (KR (KR _kA Bvb) BD3) A7X)))) (Ni (PY (MS MR (KR FOb A9M)) (MS MR (KR FOY BB5)))))) (MF 144 (MF 143 (Ni (PY (MS MR (KR A7X Bh4)) (MS MR (KR Aw8 CSa)))) (Ni (PY (MS MR (KR (KR ELH Aw8) BLN)) (MS MR (KR (KR (KR _kw Bvb) A7X) BZG))))) (MF 145 (Ni (PY (MS MR (KR (KR _kv Fxs) BB5)) (MS MR (KR (KR _kw Fxr) A9M)))) (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR DRg _kL) EKr) CrU) (Uy 8 _ks)) (Uy (-7) _kP)) (Uy 20 A0R)) (Uy 12 Aw8)) CSa)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (Uy (-3) _kb) EcL) (Uy 4 _kF)) CkT) (Uy (-8) _ks)) (Uy 7 _kP)) (Uy (-20) A0R)) (Uy (-12) Aw8)) Bh4)))))))))) (MF 170 (MF 158 (MF 152 (MF 149 (MF 147 (Ni (PY (MS MR (KR (KR Aw8 BPU) DRm)) (MS MR (KR (KR A7X AhY) CSb)))) (MF 148 (Ni (PY (MS MR (KR (KR _kP A7X) D4p)) (MS MR (KR (KR _kQ Aw8) (_pb 6))))) (Ni (PY (MS MR (KR (KR _kP FOc) CDr)) (MS MR (KR (KR _kQ FOd) B93)))))) (MF 150 (Ni (PY (MS MR (KR _kP Ew0)) (MS MR (KR (KR _kQ ExR) AOO)))) (MF 151 (Ni (PY (MS MR (KR DRn AhY)) (MS MR (KR (KR CrS BPU) AOO)))) (Ni (PY (MS MR (KR (KR CkN A0R) A9M)) (MS MR (KR (KR (Uy 2 _kX) BD3) BB5))))))) (MF 155 (MF 153 (Ni (PY (MS MR (KR (KR DRn AhY) AOO)) (MS MR (KR CrS BPU)))) (MF 154 (Ni (PY (MS MR (KR (KR (KR (KR (KR D48 CkT) BpZ) BD3) FOd) AOO)) (MS MR (KR (KR (KR (KR FOa CrU) Bvb) A0R) FOc)))) (Ni (PY (MS MR (KR (KR _kP FOc) Bh4)) (MS MR (KR (KR _kQ FOd) CSa)))))) (MF 156 (Ni (PY (MS MR (KR FxY AOO)) (MS MR FxX))) (MF 157 (Ni (PY (MS MR (KR (KR (KR CkT BpZ) BD3) AOO)) (MS MR (KR (KR CrU Bvb) A0R)))) (Ni (PY (MS MR (KR (KR _kF CrU) DRm)) (MS MR (KR (KR AmN CkT) CSb)))))))) (MF 164 (MF 161 (MF 159 (Ni (PY (MS MR (KR (KR DGz A0R) B93)) (MS MR (KR (KR Ewx BD3) CDr)))) (MF 160 (Ni (PY (MS MR (KR CrU AhY)) (MS MR (KR (KR CkT BPU) AOO)))) (Ni (PY (MS MR (KR (KR (KR (KR _kx _kP) BpZ) A0R) AOO)) (MS MR (KR (KR (KR _kB _kQ) Bvb) BD3)))))) (MF 162 (Ni (PY (MS MR (KR (KR _kv BPU) Bh4)) (MS MR (KR (KR _kw AhY) CSa)))) (MF 163 (Ni (PY (MS MR (KR (KR _kv CrV) CSa)) (MS MR (KR (KR _kw B5x) Bh4)))) (Ni (PY (MS MR (KR (KR _kF BPU) CDr)) (MS MR (KR (KR AmN AhY) B93))))))) (MF 167 (MF 165 (Ni (PY (MS MR (KR Adm AOO)) (MS MR Cza))) (MF 166 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR _kb _kw) _ks) A0R) Aw8) CrV) AOO)) (MS MR (KR (KR (KR (KR (KR _kk _kv) _kA) BD3) A7X) B5x)))) (Ni (PY (MS MR (KR (Uy 2 B5x) CSb)) (MS MR (KR (Uy (-2) B5x) DRm)))))) (MF 168 (Ni (PY (MS MR (KR (KR _kP CrV) (_pb (-11)))) (MS MR (KR (KR _kQ B5x) (_pb 10))))) (MF 169 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR _kk (Uy (-3) _kl)) (Uy (-16) _kF)) (Uy (-9) _kv)) (Uy (-15) _ks)) FOW) CkN) (Uy 2 Adm)) (Uy 13 A0R)) (Uy 12 Aw8)) (Uy 4 B5u)) BPU) BZG)) (MS MR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR (KR _kb (Uy 3 _kl)) (Uy 16 _kF)) (Uy 9 _kv)) (Uy 15 _ks)) (Uy (-4) _kP)) (Uy 2 _kX)) EKs) (Uy (-13) A0R)) (Uy (-12) Aw8)) (Uy (-4) B5u)) AhY) BLN)))) (Ni (PY (MS MR (KR (KR _kv BPU) CDr)) (MS MR (KR (KR _kw AhY) B93))))))))) (MF 182 (MF 176 (MF 173 (MF 171 (Ni (PY (MS MR (KR CrV CDr)) (MS MR (KR B5x B93)))) (MF 172 (Ni (PY (MS MR (KR (KR (KR (KR (KR (KR (KR DRg _kF) CkT) _kA) DdD) DqN) B5x) BB5)) (MS MR (KR (KR (KR (KR (KR (KR (KR (Uy (-3) _kb) AmN) CrU) _ks) DG4) CkS) CrV) A9M)))) (Ni (PY (MS MR (KR (KR (KR _kP (Uy (-12) _kX)) A0R) A9M)) (MS MR (KR (KR (KR _kQ (Uy 12 _kX)) BD3) BB5)))))) (MF 174 (Ni (PY (MS MR (KR (KR CkS Aw8) A9M)) (MS MR (KR (KR DqN A7X) BB5)))) (MF 175 (Ni (PY (MS MR (KR (KR (KR DRi A0R) BPU) AOO)) (MS MR (KR (KR CNe BD3) AhY)))) (Ni (PY (MS MR (KR B2A A9M)) (MS MR (KR (KR _kw DqN) BB5))))))) (MF 179 (MF 177 (Ni (PY (MS MR (KR (KR (KR ELE _kQ) BCw) AOO)) (MS MR (KR (KR ELB _kP) CDq)))) (MF 178 (Ni (PY (MS MR (KR (KR (KR _kF BpZ) BD3) Aw8)) (MS MR (KR (KR (KR (KR AmN Bvb) A0R) A7X) AOO)))) (Ni (PY Gj6 (MS MR (KR _kF D4p)))))) (MF 180 (Ni (PY (MS MR (KR (KR (KR (KR _kb _km) BCw) Aw8) BPU)) (MS MR (KR (KR (KR (KR (KR _kk _kl) CDq) A7X) AhY) AOO)))) (MF 181 (Ni (PY (MS MR (KR Bvc CDr)) (MS MR (KR CrT B93)))) (Ni (PY (MS MR (KR (KR (KR (KR Ewx A0R) Aw8) BPU) BB5)) (MS MR (KR (KR (KR (KR DGz BD3) A7X) AhY) A9M)))))))) (MF 188 (MF 185 (MF 183 (Ni (PY (MS MR (KR (KR FOc AhY) Bh4)) (MS MR (KR (KR FOd BPU) CSa)))) (MF 184 (Ni (PY (MS MR (KR _kl A9M)) (MS MR (KR _km BB5)))) (Ni (PY (MS MR (KR (KR (KR (KR (KR ELD AmN) CkT) BpZ) Aw8) A9M)) (MS MR (KR (KR (KR (KR (KR EcR _kF) CrU) Bvb) A7X) BB5)))))) (MF 186 (Ni (PY (MS MR (KR (KR CDq Aw8) BB5)) (MS MR (KR (KR BCw A7X) A9M)))) (MF 187 (Ni (PY (MS MR (KR (KR _kP Fxs) A9M)) (MS MR (KR (KR _kQ Fxr) BB5)))) (Ni (PY (MS MR (KR ELH BB5)) (MS MR (KR (KR _kw Bvb) A9M))))))) (MF 191 (MF 189 (Ni (PY (MS MR (KR (KR ELE _kQ) Aw8)) (MS MR (KR (KR (KR ELB _kP) A7X) AOO)))) (MF 190 (Ni (PY (MS MR (KR (KR (KR _kv _kQ) Aw8) AOO)) (MS MR (KR (KR _kw _kP) A7X)))) (Ni (PY (MS MR (KR (KR (KR (KR ELD AmN) _kv) _kQ) EK3)) (MS MR (KR (KR (KR (KR (KR EcR _kF) _kw) _kP) DdA) AOO)))))) (MF 193 (MF 192 (Ni (PY (MS MR (KR (KR _kF BD3) BLN)) (MS MR (KR (KR AmN A0R) BZG)))) (Ni (PY (MS MR (KR (KR ELG Aw8) CDr)) (MS MR (KR (KR Gj4 A7X) B93))))) (MF 194 (Ni (PY (MS MR (KR (KR ELH BD3) Aw8)) (MS MR (KR (KR (KR (KR _kw Bvb) A0R) A7X) AOO)))) (Ni (PY (MS MR (KR (KR DRn _kP) AOO)) (MS MR (KR CrS _kQ))))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 24
private abbrev Kz:=KA 21
private abbrev Lm:=KA 18
private abbrev ML:=KA 32
private abbrev Mw:=KA 22
private abbrev NK:=KA 23
private abbrev Nv:=KA 64
private abbrev OS:=KA 58
private abbrev OU:=KA 35
private abbrev llj:=BE 918161
private abbrev QD:=KA 30
private abbrev Qj:=KA 63
private abbrev RD:=KA 98
private abbrev lln:=BE 1204880
private abbrev Sy:=KA 37
private abbrev llq:=BE 938641
private abbrev lls:=BE 934545
private abbrev llt:=BE 1180304
private abbrev llw:=BE 918160
private abbrev llx:=BE 1049233
private abbrev lly:=BE 1204881
private abbrev llz:=BE 787089
private abbrev llA:=BE 795281
private abbrev llB:=BE 1069712
private abbrev llC:=BE 934544
private abbrev llD:=BE 787088
private abbrev llE:=BE 1475217
private abbrev llF:=BE 1073807
private def Zu:=BE 799880 0x10e8f00602f891080c2
private def ddb:=BE 1340305 0x67083e89f827e350488902362c804076025240c60b21206303d0
private def ddc:=BE 1065617 0x11f0417c3f82ccc9823847089801f01888cb0c44616c
private def ddd:=BE 795280 0x67f82cf388e47519a81115a8c8e2b5190c
private def dde:=BE 132739 0x1a850a
private def ddf:=llE 0x94f099131662cc04828704ccf82e058086cd3f1641dd8436ac9
private def V6:=BE 1467278 0x2b015e59f7ffca62988b38243d04c44fc38021ac59d90d8
private def ddh:=BE 131719 0x867c2008
private def ddi:=BE 132742 0x3ebc3a08003
private def ddj:=BE 525702 0x132ec01104c362
private def ddk:=BE 132232 0x402a3ca814012
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 17 (llB 0x19882384786063e007a2fe6811ce8a8d0c8) (KA 17 (BE 1200784 0x19d011c11e1818f940308fc8811c30b888a8) (KA 17 (KA 13 (Lm (llt 0x1197f04650ca1aa9046c7c0b03e1aaacca18d5566484) (Lm (KA 20 (Kz (llt 0xbfa2344650ca1aa9046c7c0b03e1aaacca18d5566484) (llC 0x9f16c32611c4740193f585127305127164)) (BE 132228 0x89104)) (Lm (Mw (KM (BE 1065616 0x2cb68010c0102101738344fc40434a1) (BE 524944 0x65e00402088170155041541c)) (lln 0x73c190c46233f80cbe08030dc57e260bb37299)) (Lm (Mw (KA 25 (KA 26 (KA 27 (NK (BE 1074062 0x1aecb05c0b3f40b15f810200e46f1e46f0858) (KA 28 (KA 20 (KA 29 (BE 1073808 0x9f011f20b2586b8d7420595faa080f626101ec434) (BE 1200784 0x57e02318595835c35d5fc592fcd0a053d1dc8cc53d1dd)) (BE 1065615 0x77807efe59b0d71aececb2bf1028439d970e772c)) (QD (BE 1073808 0x10b01596170586b8d77d0595f82080726f0d739379) (KA 31 (BE 938895 0x43868c58577f3188c1610e4a031f820f47a1) (BE 132230 0x38140a03))))) (BE 938639 0x11e680c01718898f11dbafa79d0471e74114)) (ML (BE 656270 0x8e0d0a88895a79403940883940a8) (BE 799630 0x29d3a092f441194611c3e5072a1cb68))) (ML (BE 656016 0x5806624468d3104dd50d3e38d0d5c6c) (BE 656270 0xd63d008840404128413a1a401a98))) (BE 1335951 0x153c189c062311927e065f080680bf2dfa66c17e00f)) (Lm (llt 0x1192104650ca1aa9046c7c0b03e1aa5fc599431aaacd) (Lm (KA 33 (KA 27 (KA 34 (llD 0x1100d8e01f0c300c7c8d200d7c0931446a4460) (BE 131975 0x407f440230)) (BE 938640 0x4700bcc01f38f838a323d5f0e5fdd0f9d08fb439c)) (BE 1479312 0x7d00dc4623604628628651a04663e04863620fc790a1a7902e8)) (OU (NK (BE 1205134 0x50ee308c23354d47e160f81ab17f859cb565671458) (KA 36 (Mw (Sy (KA 38 (KA 39 (KA 40 (BE 656012 0x161c0b7d2e0137a20eb83875c5c) (BE 1069967 0x4fa9982980cf170f2180c0610f15f9f0006822713)) (BE 398218 0x28007f916d4856050)) (llw 0x901fb383844224723a2e7e880fab0461f5615c)) (llw 0x1280ed7c2c160b359ac0277c08141caeca6395d9e4)) (BE 1344143 0x31063e02f13167e1302604ce380273e0a4430a354628d120)) (BE 529287 0x140b79b0cae240))) (llB 0x6c03f181818318476abe007a2fe6811ce9d0e8)))))))) (KA 13 (lln 0x6431188cf2032f8200c3715f8988c6e05099) (KA 13 (Mw (KA 25 (KA 27 (NK (lln 0x2f003e572f5198cae57b2331f8b02545ed53e48c53c9cc) (Kz (llt 0xbfa2344650ca1ad5046c7c0b03e1aaacca1aa9166484) (BE 1606542 0x18fb1306b089f9131131c721319f01c08639110711178))) (ML (BE 656270 0x8e0d0a88893a79403940895840a8) (BE 524942 0x1004d50ae0ac84e78d50a528))) (ML (OU (BE 656016 0xe880cc2847914e057a80ea08ab104c) (lln 0x15a2003310880852c32810cea511f918b0ba230f8)) (BE 533135 0x801b55e0c2245c45f6564963c))) (lln 0x73c190c46233b80cbe08030dc57e260bb7f099)) (KA 13 (KA 42 (OU (KA 43 (Mw (llw 0x5f0b459acd6ed05b7c08141caeca639128ed) (BE 1065615 0x77814eff59b0d71aef2cb2bf1028439d970e64ee)) (NK (BE 787340 0x604bc6c3b2a7c04080a944aa11089) (KA 44 (BE 787086 0x254302d8746460137c082055448c544445) (KA 45 (BE 938894 0x438480406c8e02ffcc64f0879f041e88a1a1) (BE 132486 0x85a202803))))) (BE 1069711 0x3006c8e03f1a358477abe007a2fe6811ce8a8d1)) (NK (BE 1205134 0x50ee318ce43118c7e160f81ab17f859cb561530b39) (OU (BE 938896 0x21e97017c26314b29692cfc04080a8c412c5422111) (KA 47 (lln 0x4005e4980fc723836423df40e7f5d0d7cd411e742f1a9) (BE 1479312 0x7d01bc464462862864ba04663e04863620fc790a188d8468791))))) (Lm (llt 0x1197f04650ca1a23a3e0581f0d556650c6a8a9166514) (Lm (Kz (llt 0xbfa2344650ca1a23a3e0581f0d556650c6a8a9166514) (BE 938640 0x27d18b0184711d1af930519847142e26184)) (Lm (Sy (Mw (BE 1073808 0x5a01debe2c29c2c35c6ba5a5f82050727b3c9ec3cc) (KA 48 (OU (BE 1057424 0x2280cd1e03383d9c91dd0fc098310ee454432c3ba9) (BE 1475216 0x9e019a980678682c858950d642d2f8043662b7c5019a2cca81)) (BE 394629 0x9d680243e2))) (llt 0x2a408e2344650ca1a23a3e0581f0d52fe2cca18d5566514)) (Lm (KA 49 (Mw (KA 27 (NK (lln 0x2f003e572f5198cae6351f8b02545ed53d5ec48c53caec) (KA 40 (KA 50 (KA 41 (KA 51 (KA 52 (KM (llD 0x1c4102d8b4401309005c69025e2d70682c4471) (llD 0x4001308140868690a5c0d4d2c684c242c78)) (BE 263557 0x400025b90)) (Kz (BE 1180303 0x2e02b2d812dfe85e828d7009afd0f06f50435c3788f10443c) (BE 1606798 0x4d03ed167a5d8227e2263b324f80700e421302a884c02070))) (BE 918671 0x1e17833c1ee1cac84747e2000f8b408e07c5a0470)) (ML (BE 656016 0x220131807c284791433d407504438b1054) (BE 656014 0x2008fa0098403e0521c4298f0e4030af0))) (KA 53 (Sy (BE 664718 0x64e4a51e306fa26048220e93e0e960) (llw 0xb80bde811c5a2cd66b45d7c08141caecd6395d9e4)) (BE 529547 0x5cbe4e09c1e4728830a0)))) (ML (KA 54 (BE 938640 0x1301ffe8e4e28c8f4e9fd90f9451bcf8f84535c) (BE 938640 0x5702beb809de86461a11d1af9b079f0d87878f1)) (Kz (lln 0x49805f5f470401c1b211e8ebf5d1d411e742f1a822c) (BE 803726 0x2021dac74b0fe4034003020409d48dc8)))) (BE 132484 0x6b1042)) (BE 1204879 0xf903b86270188c46434f82c3408d3df63046ce0)) (Lm (OU (llD 0xe03f0c940c7c8d0e7c082055448c544445) (llB 0x6c03f18e8183184746be007a2fe6811ce8a8d1)) (Lm (Mw (KA 41 (KA 55 (KA 56 (llw 0x50280375a04b5f0b1c82cd66b45d7c08b968003e8094) (BE 529031 0x1412f008c6aecd0)) (KA 57 (BE 668304 0x1008be88e088c8d29f68e606de20d4) (BE 131973 0x4818f300))) (llw 0x25025af858e4166b35a2ebe040a0e576539d9e4)) (BE 1475216 0x145e1304ae098b316644d4f830044095cf3f18c1f9a56e319)) (Mw (NK (llw 0x5317c2c160b0b85c0277c08141caed72251d9e4) (OS (KA 59 (ML (KA 60 (BE 787087 0x181bcb013af0752460137d203d505c3c2c50ac) (BE 656016 0x3037c406610a14591009bd407504438b1054)) (BE 930448 0x1c1b819dc404e2f20820921a804cbee4811392204)) (BE 262794 0x11053a0231080800)) (KA 61 (KA 62 (BE 1344399 0x156086d6a81173d0ad684c04c04c7c527c160218101a4ae101b) (Qj (BE 1475471 0x2b5c588399537822f726760760762b570efc10a83290c169c1c305b) (KM (BE 787344 0x2d09043e225a0804020a86a2e8b2e050160b0e1) (BE 791183 0x8e093c6d7a2251804cf855768631d8ac1)))) (BE 938639 0x3e9604d9c1c1c5191e0137f443e594b8f96525c)))) (QD (BE 1180048 0x1450151184611a86a1804c7c160f8d55fcb350cd52a4b3003) Zu)))))))))))) (KA 17 (KA 13 (Lm (Nv (KA 65 (KA 66 (KA 67 (KM (KA 68 (KA 69 (KA 70 (BE 656017 0x305bb40261424488012057a70ca0786504c) (BE 791184 0x1f88c1666c027308c4603724fa841b4306d2c)) (llq 0x4f15c15fce01319186847022e067e781a7411c69d1)) ddb) (llx 0x5f055d0804c4511284a1020370458f06578540a11e1501e4)) ddc) ddd) (BE 1471121 0x94e13f82cc98bff098167059c120a1c2697058086db20eec21b6c9)) (BE 132739 0x1b438a)) (Lm (KA 20 (Kz (Nv (KA 65 (KA 66 (KA 67 (KM (KA 68 (OS (BE 930449 0xe013a3826f9e2ac8f185f397f4e4374c48f0dd3139c) (llq 0x3009d3c10fce01319186847022e067e781a7411c69d1)) ddb) (llx 0xbf04fd0804c4511284a1020370452f06578540a11e1501e4)) ddc) ddd) (BE 1471121 0x94e13f82aeffd26498167059c120a1c2697058086db20eec21b6c9)) dde) (BE 930449 0x37c5f180184711c2593f444c48c173123174)) (BE 132228 0x89104)) (Lm (Mw (KM (BE 1200785 0x2edba0822c088888010979d8d09fc4028d141) (OU (llj 0x27015dd00985108144235012155e115c2406a384805c) (BE 1069713 0x8e0332fc3100306b08e048cfd6057cd058c1d0e0))) ddf) (Lm (KA 49 (KA 27 (NK (KA 20 (Kz (BE 1180303 0x14357e88d11c1114a08d8f8180a02ed50abb5424a4) (BE 1598352 0x2a02bc42ec1d660fe042e1b16c42160d16c437e100081ae8fa01798)) (KM (Kz (BE 1335951 0xa588997e20701088050008d8093cec2c440cb000f) V6) (llF 0x143354bf051a8150431029bc2076578d927c))) (Kz (Nv (KA 71 (KA 72 (KA 73 (BE 1208976 0x13c131cc0cf2649859c59d85e4fc5c11047db234b11f6c9) (BE 1205136 0x1382604be9fc1674c53059c2ce577770440b792cc55616f2599)) (BE 131975 0x401c700b34)) (OS (BE 1208977 0x7fc02f8c09b2e4b884c6bc1611f0b97e670b66906bcb6690a5c) (KA 74 (BE 1069968 0x3b6a6b9ff6a045ea6b158c0c14563f15082da3982daf88) (lly 0x47c04eff805eb026d72b884c6bc2cae7f2302dd4d423c2dd4d45dc)))) dde) V6)) (KA 75 (ML (KA 77 (KA 78 (BE 1069713 0x55be06f949412c3582030525f9e2be48543cc8204) (BE 131460 0x2044803c)) (KA 20 (KA 79 (KA 80 (lly 0x870c03ae0f183a876c83c68563535934764ed011d93b5) (BE 918159 0x1c1a68c0371c0f5923a2e7e880fab0461f5615c)) (BE 799375 0x80cfe00f824c26c24dae930981d84c19c)) (BE 1065871 0x96740abd2c05fb7810a010a01180059811f136b5fc))) (BE 791184 0x5c0ce010f5804e1807e1c90e4460c9f88585b4)) (BE 131975 0x41c712d283))) (Sy (Mw (BE 1066128 0xcbd98fb5e5606b8581ae0d7050d857e0c05081bccde5ab0) (BE 1606288 0x321e1316604c598b30120bce0999f0a42180e0cd5fa7ab070600f)) (BE 1065616 0x17e02f39811ec35cb0d71ae29b2bf1828437cd70df6ac))) (Lm (Mw (KM (KA 81 (KA 46 (KA 82 (BE 656017 0x1823c20576804c24c09122085cf4e194110ca1) (BE 656017 0x1047840aed4b04b01224544f4e1940e0ca1)) (BE 664208 0xd822d702bb6e90044646024fa2444645)) (BE 131976 0x41f740b0203)) (llz 0xd52e14ac14d4d4083415bc1d9168bc9169)) ddf) (Lm (KA 33 (KA 27 (NK (BE 795537 0x3386f04e3141046317e2026139421242218) (KA 83 (OS (KA 84 (KA 85 (BE 1335952 0x1378b8207182be461378a1c441332328fc601e50afc9bc01f36c) (KA 86 (KA 87 (BE 799376 0x12c6aaf033c503db007c8c08e1180927eca801edc) (KA 88 (llj 0x949550040c58a4167535814220b6fca58a35a2984) (Kz (llx 0x4e037a5024d7d111101127ca10206b0458f91151286512a4) (BE 1610384 0xe08d2086820793f44e44e6ce02632404e67e03c007a181246430868)))) (BE 132229 0x802279ce0))) (BE 132487 0x2061e282204)) (KA 40 (KM (llz 0x1d811f90198b72013145014c4d4088c15be51d8d6d9) (BE 660113 0x2011d601386488c8c02c97c15653c8e3c7c)) (KA 89 (BE 1201552 0x16ca962e8dff0b87301d704c165c090660a7e029408681d7132e4) (lls 0x1cc1bf601bd86f2c6b9ae29b37e30411bd5f35e5f3ac)))) (BE 926351 0x10c1bf1e01fc139947104664fc81a84f23803e1c))) (ML (llz 0x62033145814d4d4088c15bd64587c68d668e4) (BE 934800 0x2346bc8b00fcc380c234238102f0627eb83c51ded8))) (KA 90 (Sy (KA 91 (BE 1610385 0x32606608d87c5ec07c41447c03c87cbfc1140e85ec4cfc4e075a4e1) (llC 0x8335c1a6c6047b022c359ae29b37e31134200fa119c)) (Qj (BE 1331857 0x17f03b94b01b9c10b0e047823c19390fe5c7810b39f96023eb1) (BE 1180305 0xa1033a9408e2317608ca194302288d8f8185762fc791439e421c))) (BE 132231 0x20e3dc115454))) (OU (Sy (NK (KA 92 (BE 918159 0x5c227ac01e2c160b888e6be060d0dd6ab75a9a4) (BE 795535 0x182278ef0c33469f88088561f84655946258)) (Mw (KA 94 (ML (llA 0xd47019e318864710be7ea50da848e1b5095c) (BE 926608 0x45071c64a5ae0238126b0c3047092133f436c6d718)) (KA 95 (QD (llj 0xea01f2f0b0582cd66b028b6be060d0dd6a5f1bad5) (KA 96 (OS (BE 938640 0xe38049cf826c6060623c470236be741abe1aab4) (Qj (BE 394634 0x44b42686474501224023) (RD (BE 398982 0x5f21a54018383) (KM (BE 263814 0x1f6085d20301) (llA 0x1283ef00ae7804f18c4323885f3f8da848e1b509f4))))) (BE 132741 0x417050584))) (KA 99 (BE 263303 0x118083afed7694) (KA 96 (Kz (KA 29 (BE 799377 0x1fc601f96b0c311c8e1003dfa44c51854c51994) (llq 0x24083bf809c6060611c47021bef940c988873262194)) (lln 0x11ae74077c601befe8e0703923c0c1977e009ea115a820c)) (BE 132741 0x417050584))))) (BE 1331855 0xb3c067dde9898992ce2434f89f82b421a2432dfb48c48600f))) (KM (KA 33 (OS (BE 938897 0x6c053afb3806f381c0e15623c0cdfcf0363808f1b1c07b8) (BE 803729 0x17814f662011fdc101010504600fc78187411861d1)) (BE 803729 0x162bcab011fdc101010504600fc78187411861d1)) (BE 918417 0x848b015fbc1605816328d602bbe0919e590d6279642e8))) (KM (BE 1340049 0x33805634013120481208d964040ed4f5204bf230b22418c238) (Mw (llj 0x37015a17bc2412093a9640800f9f240f8e83a245d1ac) (BE 1069713 0x1126f820202222200369e0a7827e2016ce141)))))))))) (KA 13 (llE 0x99131662cc04825304ccf82e058086cd3f16459821b0642c9) (KA 13 (KA 100 (Kz (Nv (KA 67 (KA 101 (KA 102 (KA 68 (ML (llA 0x6047c7019e710c8e20d997ea50da848eaf1093c) (llj 0xb047f70198b45994d6052782dbe1267ac8d6a119144)) (BE 1340047 0x8c087d6227c8c0bf2866b04443003c018668046628a00a8)) (BE 398219 0xa2049c059c23006d0adb8)) (BE 795280 0x3024ff82cf388e47559a81115a8c8ea31190c)) (BE 1344145 0x5f51fc1664648c2871438222ec11a180a02ecd0850ed28a1094c)) dde) (ML (OU (BE 1196688 0x5bc7f80af7f5cb80cc23c32e47f491b011e8be6035c) (KA 82 (llj 0x4705d9b01f87439548e270d81d7e8a0daa88eaf150ac) (lly 0x20177aa20033108808f2c32810cea5147918b0ba230f8))) (BE 1340048 0x78043ec805727d12448b22c8084499e00001eb0592e42c0434))) (KA 33 (Mw (NK (ML (BE 1336206 0x81842e8814b011d1304412002c0044f1d82c097ecb2) (BE 1061774 0x5f085cd62860239add1a480da2897c0849b6114f8)) (KA 26 (KA 103 (KM (BE 1049232 0x2ce870939eab23785704a12379920209004a9e0929001f) (BE 1073808 0x188217a80474343429146a35010d80a6f081d966007a7c)) (BE 262790 0x30ada01f20e1)) (ML (BE 1335952 0x46c216882960275d024108844002c0093cec2c12fd14013) (BE 938896 0x220d76c7720884221100030022f2605f929b68)))) (BE 1606288 0x598056c8784c898b31660240e0c1333e1484301c19abf4f56979e)) (KA 41 (NK (BE 1467023 0x50c04e50e00f8cc69104564648fca8915907e0f2c2060f2968) (QD (KA 104 (KM (KA 105 (BE 1208977 0x1f8c609fb260131a468fa3e80c0c01a77a3033f2f09650b2f1) (BE 918416 0x1c8ded6845fac05716458d63580a459be03330199e20c1)) (BE 1049489 0x3cda1822444508a10101e00898f0325e02f8501424dc281)) (BE 132743 0x1f85100800104)) (Mw (BE 132742 0x1d11011400f) (BE 799880 0x10e8e20c0602f8911c2)))) (QD (BE 1180305 0xa5015ca40562344650ca181117608d8f8180a02ec5f8a1287285) (KM (BE 529545 0x85f1154f4281f00c1) (llx 0x37021d0804c4511284a1020780458f0657817c50286501e4)))))) (KA 13 (KA 49 (Mw (Kz (Nv (BE 1180305 0x2fe0b311a2328650c0892904697c0c050176a84a18bb14a285) dde) (BE 930449 0x6b5f37d6584711c217464fd11312305cc48d)) (BE 132484 0x6b1042)) (KA 41 (NK (KA 92 (KA 106 (KA 107 (BE 787340 0x614fc6c3b2a7c04080a944aa11089) (llD 0x68780de3089a600f0d4649457d2019441c187c45)) (BE 132487 0x1081f44600000d)) (BE 795535 0x182278ef1ce18c5f88088561f84655846119)) (OU (KA 43 (KA 107 (BE 938638 0x3039d1c02e8e05f1a4711d93be04342a91ca88a) (llD 0x6839d100bc605f0d448c8c20f4457d681a8c185e)) (KA 44 (KA 108 (llA 0x181ff2c047807f9c43238801efc81313a848e2711885) (KA 109 (BE 787087 0xc206a808cb01f873a460137c101465508c643451) (KA 81 (BE 1344912 0x2d8111f569c0fffbcd8b3d4c1af02ad82f3815c3a7e0380f30062611b03301) (BE 131976 0x209380ffb02002)))) (BE 394379 0x920212b6d3a50249013))) (KA 56 (KM (BE 1335953 0x3d00dc6f80af9004c52281b66a02229bd0a13bf9b0d40a1231b1) (llq 0x1900ee1c086d631803ca4a33ccf043e0a57eb0f8d1b1d1)) (BE 529287 0x1415718657109a)))) (Mw (llj 0x5a06be70b459acd6053482dbe060d0dd6a311bad5) (llE 0x287025a53c2644c598b301244ccf82e058086cd3f1641dd8436ac9)))) (Lm (Nv (KA 112 (KM (BE 1201040 0x1e305fe7f04fdab9d1e843621b0e0e913e0468684a48d210d0c08) (llx 0xbf04fd0804c4511284a1020118bc195e150284780dc5022c)) ddh) (BE 132739 0x1b438a)) (Lm (OU (Kz (Nv (KA 110 (KA 111 (OS (KA 113 (KA 114 (BE 1598095 0xddf91928782ec8fe0b38cc6450ec6007f803ca5684c656012e8e5c) (KA 115 (lls 0x5791e381b6604db9712647ae9fd253ca285e794531c) (BE 1061521 0xff781b69704df3c36c47bd1fd2486744241c338d704243c))) (BE 132229 0x862f48420)) (KA 115 (llA 0x13832f7805df826f384e4711ac0d00cd663319acd) (BE 1344145 0xffc1c6e604d8f91f1ca11f81e07d7f84505415bb5821f8adc4ce561))) (llq 0x239f02dffc166727166478307004f03e7823cf85f3839c)) (BE 1335953 0xa182de3f82aeffb198c2871438888c00fa8a2b4f28a1c4561030f2828c)) dde) (ML (BE 1196688 0x5bc7f80af7f5cb80cc23c30e87f491b011e8be6039c) (BE 1340048 0xb2015c9f448f0048b22c80804a9e00001eb0592e42c0484))) (KA 82 (llj 0x4705d9b01f87439548e2703cfd141b5511c362f150cc) (KA 116 (BE 1192592 0x17e087e05d90e03fe0273834c23de87f419fc802fa00bc) (BE 131720 0x436640000)))) (Lm (OU (KA 117 (NK (QD (BE 795537 0x3497a1bc71410c9f880984e508413846109) (BE 1201039 0x218476302940c82032f82c100428e7c44485311)) (KA 41 (KA 118 (KA 119 (llB 0xe830d028fc00be0200f09088792500029e900972014e) (BE 669062 0x404dfe59900240ce4)) (KA 120 (BE 1073808 0x75c277b3023ee007a6186267ae121353f32160d4acdd4acd) (BE 131720 0x1414b012c023506))) (KA 88 (KM (BE 922511 0xe40e72f069ddc057e705ae0d6205a1440243e4dcf7e) (llj 0x27015dd00985108144235010165e115c2406a3848074)) (BE 1065615 0xb7039ebc176bb02bd831965ae28b4bf0aa11451cf714600f)))) (BE 131719 0x43160138510)) (KA 121 (QD (BE 1745553 0x190157e9c013b1c02b19c8ce0af73a7019819d67e00838d8b8e4af442631b35e9) (BE 1335953 0x46009b401586064818d4460101a7c16454977c6846054ad1)) (BE 664198 0x4866f008c519dde))) (Lm (KA 122 (Mw (KA 27 (KA 123 (KA 124 (RD (KA 31 (NK (BE 795279 0xcc2571c01f8c691a7e150a91d3ec7107d) (KA 40 (llx 0x1143502fb3839e54046fa02f1344c812cc0904e9f0812d6192d619) (llq 0x5f0a5c3808f7c03ea600f3939e3060e9fcb8d099d00899d1))) (BE 132230 0x38140a03)) (KA 40 (KM (KA 127 (BE 795537 0xcde85e147bf019d4aaf31c0d88e727e918e0b84639) (BE 263815 0x5cb90c0c080301)) (KA 128 (BE 1069968 0x71c3f897817f2049e878b158b5c14164bf1033f845a3f8408) (BE 799377 0x2e077221275601320821188c00a3f63c518f104))) (BE 132739 0x65ce8))) (RD (BE 795279 0x11c0ceb425e3ece6388d3f098d4873f21d24) (llz 0x1913031a012fbe0d0d8c040e7d18354c2c354cb8))) (KA 28 (KA 124 (KA 95 (OS (BE 132740 0x38934d0) (KA 40 (KA 129 (KM (BE 799633 0x2f08de3811fc02f9b6ae11207c2300091f58528a18529) (BE 934801 0x2fd37037f011bc7c31309308e040c8fd68c05868c0568)) (KA 130 (KA 131 (KA 132 (BE 1061520 0x53e63846d5204756814f9e05a23c63a3f9800f3584b8d60f4) (KA 133 (KM (BE 660113 0x82475811db01fd6013987c8c0a4e25945c242c95) (BE 791184 0x9d8357ac027309c46051304a767e1d0fafc)) (KA 118 (llA 0x1f87c06edc0b7025f9c632388d3f91ad42e235a904) (BE 1069713 0x242819c05f3b0c5cccc37cb389134fd082bc5868fb1e2c35)))) (BE 661128 0x240fc0a11f65dd7420303)) (BE 264069 0x1872888c0202))) (QD (BE 1065616 0x160a5d9c04eab015d9b02f1ae28b4bf08a2846fcd71be0a) (KA 126 (KM (BE 132996 0x55090598) (lls 0x1414b4b01fed804d4a84b1ac20a97c235c5c0d638b814c)) (BE 132228 0x441cfce0))))) (KA 134 (Kz (OS (Nv (BE 930449 0x4e845dfc02e6209ba68d31ac42a1f8b501ac2d11c004c) dde) (llj 0x4e049eb049bf45a2c6a6b0282ebf2d681ac5a4728188)) (BE 1336207 0xb8027ce0c1c8cdb3e451142e0d402014af02c103d44b2)) (BE 132229 0xc83b78c00))) (KA 55 (KA 135 (Kz (Nv (llE 0x128e0efaff011a91823e0cc1994710441a2bf09b4e8119ea91928e467952148d) dde) (BE 1336207 0x6015e3044e2140d71d7a7f90ce3004df02c1221c2321c0a0)) (llC 0x25c0568e11385035f5808cccfa8e089f8fcb04b38479c50)) (KA 136 (KA 137 (KA 138 (ML (lls 0x66037305be2c0266e01f12248c002bc918c70118c2c61) (llB 0x28cc851867d1602747c52526b040a8bed851445149c)) (KA 139 (KA 41 (KA 140 (BE 1065615 0x19e38700dcae1a3b3658e28b4bf1824401e6f596ecc) (BE 132998 0x8f5221020003)) (llC 0xce805f40a597815cc982311c1068fd3535239aab4)) (BE 263049 0x401e7c1c818128))) (BE 926352 0x13300bd1432ebf67184711a3f4d41b85c1bab4)) (BE 132995 0x8b4437)))) (BE 132995 0x5e801b))) (KA 143 (ML (KA 124 (KA 126 (Qj (BE 799376 0x8600f6075c103d9b019924411180147e88d9072b4) (BE 668305 0x303ae303db60332487c8c00a7e8611b20e2128)) (BE 132228 0x441cfce0)) (BE 934543 0x550c1e80268f19328e08347e9a9a88cd0a6b4)) (Kz (BE 1205137 0x760b3e1439effe491240eb05981009227d483d03a120f406b8) (BE 926607 0x40dddae16c2f15e5037081b82300243f42db88))) (BE 132229 0x87cf0a063))) (BE 1331854 0x2cf0c7cefa6664b3891344fce021ae7f487b1290c)) (BE 131719 0x433e4023506)) (Lm (OU (KA 43 (KA 144 (BE 1196688 0xbf864cd702fd870cb06b86b8a2d17e302841bec5c1bcace) (KA 145 (ML (llA 0xd47019e2b98864711a7ea50da848e1b17885) (Kz (Nv (BE 1180305 0x2fe0b31194d04650ca181104717c0c050176a84a18bb14a285) dde) (BE 1193104 0x801b864f20e85facfc781670e01ac08f060e21fc44d02323))) (BE 664201 0x860c9e031e6300fa817c1))) (KA 146 (KA 50 (KM (BE 939151 0x4417feaecabdd0626811d3e1e01e1e011c1e0b8381) (BE 656527 0xb8b54410406e1a4b8106a2e0d0540e0e1)) (KM (BE 803473 0x15807d780afd804c488508c002bcf063a118c2c69) (BE 664209 0x4067cc02689cc4646234f915d348c5c2c35))) (KM (BE 939151 0xc19bd5dd7ebdd0626811d3e1e01e1e011c1e0b8381) (BE 656271 0x21bb840578c0879888c7811694088682841)))) (BE 1479313 0x14300fc4620a0463ca286022046a3e00c6063bfc790a18818648791)) (Lm (Mw (KA 147 (OS (KA 82 (KA 113 (Kz (Nv (BE 1208977 0x17030dff00be3026cb8b60b884c6bd2e9f99c2d9a4197507290abc) dde) (lln 0x6c08723c0f66783bd71bfa391c15611e26075f9295417551)) (BE 132229 0x862f48420)) (ML (llj 0x5840c3831e780cc386c0e4d23a1e7ea20da988eaf1313c) (Kz (BE 664207 0x2fc6067d40567a0c02311447da452de4) (BE 1475216 0x33c10313017c6c08fc316fe8991304a65991353e02800f860a2a183b8)))) (QD (llj 0xea01f2f0b1b82cd66b0282ebe060d0dd6a5f568d5) (KM (BE 791440 0x1058f2c0df7755c82511460123e0594a52846929) (llz 0xd52e149014d4d40816bc1d9168bd3468c4)))) (ML (KA 148 (Qj (lly 0x1882a7c015e187c060dd230080d3e9f11f8d08cae1a100) (llz 0x3303de2033145814d4d40816be587cd0d58cd02c)) (KA 54 (BE 1069713 0xe0bb91c11671b0709b11e0c1d1fd209b3408f4be5041c) (lls 0x10005cccc0af1603310c04918005792318e0236c61))) (BE 1204879 0x1ae1cb22c04e47c28b80a75010155e56170cfd4400f49c))) (llE 0xa6f09824304c598b301204d4f832058090cebf164201a57e2c9)) (Mw (KA 149 (OS (KA 128 (Kz (Nv (KA 151 (lls 0xfe173b026dc3871364786007bfa5213a822784e784135c) (BE 917905 0x1f0adfe016ac13438383aea3818059c2300330ae467e30f6)) dde) (llB 0x300a67069d6e6fd1818182384702007fca1442d44194)) (llC 0x39029cd845e3c11ee8c18311e23820079fa6a6ab1aab4)) (KA 152 (KA 133 (Qj (RD (KM (BE 934542 0x1ae4e08ba026ec5340a040026e4e434c0c1a) (BE 1074830 0x4252a2a51209a1a0a608405600b024e01c029b0922026c3)) (BE 938895 0x181afb8117ca47823ef219a3cf8187a3a0d874021a1)) (KA 153 (KA 97 (RD (KA 154 (BE 264071 0x252444bc2c2c0202) (KA 155 (BE 1049487 0x4781721604baa871e16dae2f82404e1e4940c10f214c141) (BE 132740 0xf089710))) (KA 156 (BE 938894 0x8eae09012e9608f9412bbc8668f3e063d05f98b1a1) (BE 132742 0x2b2244dc183))) (RD (BE 787087 0x781821d10519f0746460137c1975686c740469) (KM (BE 795535 0x2306dcc88087e04de292ea36b17a85c87620521c9) (BE 938894 0x4404fb5823e2048f4256423d25c1a3e2a71e05d300)))) (BE 264071 0x24c8a84d48200603))) (KA 157 (BE 1344398 0x11ac132dd00fe7c0dde85a132b30b349f0580860406bb4101b) (KA 158 (KM (BE 803727 0x14a4025ec12b9810f8a40889886b17ab172202c5c9) (KA 118 (BE 664207 0x10ed85de57427c440267d941a6308b4) (lly 0x640876dc2fe7bd1824121ab28704003e3f3d306af29059068e8795))) (BE 133251 0x4002e85)))) (KA 97 (KA 159 (Sy (KA 160 (BE 1180558 0x22e12d904177a8c11f27a09a30859c4f82c04303ab3a814a) (BE 132743 0x101ebb3a08003)) (BE 1344398 0x1b5964b741bfab301dd3c84cacc2cd27c160218101a91e101b)) (KA 76 (KA 41 (KA 161 (KA 162 (Kz (RD (Nv (BE 1335953 0x14d821e7f82cfb1d8ec43721b8e801e4fc26210d217a86c86e42f35086d) dde) (Nv (BE 1340305 0x30810f9ff61b826eec1d83b043621b83a64fc6216ae594886e1ab82861949) dde)) (BE 1475984 0x8f24b012fe9c8967c1d522cf0697844c04001001b3127c01c0e1838600740)) (Qj (KA 163 (KA 164 (lls 0x17e1a72f04797d62c59b0a007df940a47f5dd7f12c772ac) (KA 165 (BE 1311376 0x1a582d97b868f5304794f0a6696696e9e013a7c3308d850e55450c6be) (BE 132487 0x10cbf9306890c0))) (KA 166 (KA 167 (Kz (BE 1475215 0x1b0a1618b22f053f4fa36bec7d8285007ef83b1780ae6fb057217a) (BE 1877390 0x4ca0264104e0c7fba44acd076d2b3c080fe109c2034059c44fc02c404348)) (BE 1344400 0x5f991831f537287810ff2025e87a23350e17cd1f84604304766b851d9ae1)) (BE 934800 0x79181f862ef723c08753025e3d19a3c3f1c04e16cb0ad961))) (QD (KA 118 (llq 0x1b057f9c03ef4707071564783003dfdc0d9e07f3613ce1) (KA 168 (KA 169 (BE 1311632 0x132803018f5042bf1d403f1f10882b715b858c4a415b706808db8e1bf4e39) (KA 170 (BE 1311888 0x2ff1071a95055e0c84cfaaea417df084c0bfc2ff06fc27a48b402537c4df11) (Kz (BE 1074064 0x1b5a119e3e4328c23058df014080905108c2402c111) (BE 1741711 0x1b3c0fc0cb882e133bec04b91fe277f23f29c808fe3667ff00e8030b447a21)))) (BE 930703 0x262055e0c2ff840c760d800828d03f1420c51))) (KM (BE 934801 0x4388e06fafdab2642020224600fc98514783048229) (KA 171 (KA 118 (BE 926352 0x43b185de85d4318670d4400f2f84e3104c1f6a4) (BE 1201297 0x35e0a057faf84cf4aa53ab82e0b85af0224d7f0b0539150c1af04e45431)) (BE 132233 0xc24217c0708c40)))))) (Kz (RD (Nv (BE 1311375 0xec1f6a0821e7f05987743643601327c27821890543486c9040a4435) dde) (Nv (BE 918415 0xb07dca821ffeeb04dc5a6a35c3e0a1ba680d62e83a281) dde)) (BE 1205902 0x7a06a0c43615311e832488f03bf043071847c00c0da06d01))) (NK (BE 795280 0x835e8c08f1c1f631a400f7e40889d46a75191c) (Sy (RD (KA 154 (KA 160 (BE 1205137 0x5def60e1c87025d3f49826098436167049a7e201a450d028522869) ddi) (KA 160 (BE 1074065 0x3ef53070f0702bd304c130958b3824e7e380ec3914a8d43914a9) ddi)) (KM (BE 791185 0x4609f9e0432604356407a22538003cfc354a2306a95) (BE 799633 0x206bc8838e5c087670830608c2304cfaa38118a38228))) (Qj (BE 1344400 0x1c20abecc067af301dc9c84c04c04c2cc2cc024e7c1582183cca638f33) (lly 0x13443855d03033b060474c4e270b38b389801e9f8f13cd4349dc3cd435))))) (KA 41 (KA 141 (KA 172 (KA 40 (KA 173 (llz 0x2e1830c08f2811d50298606061e460137c1955688c542469) (BE 796047 0x270570bffd13f02f5c0c0c09608e47e01a36a03626a1)) (BE 1065617 0x11e17fb011c560433d983029d8b165ae0135f8611162ada08f156d1)) (BE 131721 0x40f608181ce0027402)) (KA 174 (BE 1205646 0x1bfad8548214bf67c3f489f1261ace44fc07868681b090d017a0) (BE 131719 0x203b03dc167402))) (RD (KA 175 (llx 0xee1339902b89822c340ae2609826599660139f0d02c245592cc91565) (BE 132997 0x8f52390011)) (BE 1070481 0x11035fa66b9463f02cc8a11c0c819051e43f8a409ac08904813581160))))) (BE 938895 0x801b7a01378f047de433479f0381c3e320d87c640a0)))) (KA 176 (Sy (KA 133 (Qj (KA 177 (KA 161 (KA 93 (KA 178 (BE 1057679 0x2082181a88af007709a4104001180c3ee7e631d8) (KA 179 (KA 180 (KA 62 (llC 0x38e838e5209f278c18308e23820079fa4e6ab1aa7c) (KA 97 (KA 181 (KA 182 (KA 183 (BE 656017 0x8855c21370830644881007bd405504428b104c) (BE 938893 0x6b8431d2607c1cbc809fb1a19378479f559f38)) (KA 125 (llF 0x3308f06fc1c34e3a5988f009fe6c0f920461f058204fc) (KA 142 (BE 1340048 0x71c087fc1a70e087843c7223886007bf260c7f0e08e57838198) (KA 112 (BE 1061520 0x8e0972b81dcde173e38e0c623c60079fd12d815d139841c) ddh)))) (BE 132999 0x8052a1ae0b0102)) (llF 0x5bb3827ecf09b96a90d7009afde0461fe00231190061c))) (KA 41 (KA 184 (ML (KA 185 (BE 795792 0x1f867821c3f01ef4f8810214600cf9092420240a8a70) (KA 186 (lls 0x787714bb870e32c8f0c00f7f481baca2386e586523c) (BE 795536 0xacb7603a7620579102bf0c30562384dfc3222322e8))) (BE 1062032 0x500fc07e06bc4a1afc470c3ca0a0a02581ac10cbe50705150)) (BE 132231 0x26147e700c40)) (BE 930448 0x141f85221b3d02bd145096358800f5f4ec89848bbc))) (BE 133000 0x82529d2e0b010100))) (KA 187 (KA 169 (KA 183 (BE 918159 0x5a1670a1270b351a804d7a60363f0d0d436230d10c) (BE 668557 0x47ada00ff025fe08de340a82339f147c8)) (BE 787087 0x8811c3125b30746460137d20194458182844d0)) (BE 132997 0x9943550303))) (KA 188 (BE 799886 0x35d500ff6b221fbf898a823a3f2324840c840fb0) (BE 263301 0x18abf5c20c1))) (BE 132998 0xab45ae080303)) (KA 189 (ML (BE 786833 0x6607b880c8a142b56a0801ef00558fb46a591b416) (BE 791184 0x21837c0c9eb01387a220118003cfc36420d0abc4)) (BE 132997 0xa70fc52e10))) (OS (BE 799377 0x6212b36053801df4c30c55238400f7f1b5a981b5a904) (llq 0x1101aec0b5a3814ee01dbd1c1c1c3591e0c00f7fb6565d959254))) (OS (BE 1208977 0x63014d1f0239705c171098d782c00f5fd9c2d8fe2906bcb6690b1c) (Qj (KA 190 (llq 0x1401ba3870e60579414142a8d60800f5fac3e20222c60244) (BE 263302 0x3107f829f5c20c1)) (BE 799377 0xc0aba3033d00efa61862391c2007bf8dad4461b5a904)))) (BE 132484 0x74119f1c0))) (KA 191 (KA 48 (BE 1602448 0xd611dc30e067923d0b01602c3586b00a77c060500119880391c58119b) ddj) (KA 192 (KA 128 (KA 133 (BE 1467281 0xa1e0eb8a9c2ff0d9e308c23128708991f8f0030ac3bfc0ee81cb1588ee9) (QD (lly 0x28619b55c057188c4628728711003e3f182bb8bf8f28a18bb818795) Zu)) (llE 0x2bf0d3a9bc2604c098b316602400f9f0640b01219d7e2c8a10486ac9)) ddk))))))))))))) (Mw (KA 133 (KA 193 (OS (KA 149 (KA 55 (BE 938639 0x17086efe4d041bd0c8c4788e013fa19d04f7e34114) (KA 97 (Kz (BE 1208974 0xac09bc68e010ffc8b2dc2766b004ef9a01bad67f9854) (BE 1065615 0x1c1774020d5e5fd32608e11c0263f7419c0eb01f4)) (Kz (llF 0xb029d6021dfe969ae35c026bf711b97835cdc23c78664) (BE 1065614 0x3c0cf3029d00836f9ff4d11c23804c7eeac16b01f4)))) (ML (KA 112 (BE 656015 0x1613f8809cf05091220137a202a03a3103c) ddh) (BE 660878 0x2c15fc97c12be7e7548e20201302243c40a1f20))) (KA 194 (KA 150 (KA 123 (BE 1471119 0x30b845cddc32721f4330ca63804d0fcf80701074ddc34b1f8460ddd) (RD (BE 1209230 0x2f7055c980d726031dcf097d3913359e27e2c021a2195762186f2) (Qj (BE 132995 0x5f22bf) (BE 1205135 0x1f708be703bec9c49c1374c53159e27e2014c50d131963c21a090)))) (BE 1180302 0x520af6e85bece08f27c135e2acc0269f0b021880c8b01e23e)) (Kz (BE 1614479 0x231087e51e09357fa41920ca51c02683f1500840509b3884a3890b0f91389) (BE 1201038 0x2ec6c21baee08fafe2ff2b1589af0bf0002842cb27058)))) (BE 132997 0xbb74080303)) (Sy (KM (BE 795535 0x6a17f8b019e2c8606a1ac5e50361f86a4a96a30) (KA 74 (BE 791183 0x7e0c7c68fa6211804cf8557685b1b89c1) (BE 533135 0x1609300338e820b91009becac045654))) (KA 194 (KM (llF 0x1509cdd00ce36ae85228d46a009de5a0b9c05211381) (BE 656015 0xc06714f05091220137825aa068b503c)) (llF 0x880f353871cb2586b8d7009afd4c6e1fe7817159f0484)))) (KA 191 (KA 48 (BE 1336206 0x2308eff80cf2de8310c2308d1f0101a017e29f924605bb) ddj) (KA 192 (KA 133 (BE 1200783 0x4783ac4b0dd8df0c8c88e013f85048c8bfc80e8a981) (KM (BE 930447 0x4b0d9bba4f32c2388e0133f602b2fc493823525) (BE 1344143 0x164fba092121642c80269e078ca8bfe160d511620c161))) ddk))))))) h (by decide+kernel)

end P3
theorem run (ft:Frame 3 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (sp:2*w<=r+2*i∨w+e<=r+g+i)
 (va:v=1→a=1)
 (mm:Mid72 i k r e w g a M)
 (tl: -i<=t) (rt:t+2*xx=r) (xv:0<=xx)
 (yn0:0<=yn) (yn1:yn<=1) (factor:a+M=2*t+yn)
 (A3R:g=8→ r=6→w=10→k=5→i=0→a=0→e=0→3<=M)
 (floor:M-(M-w)%2<=H)
 (MO:0<u→ r+i<2*g→min (min (M+u-1) (M+g-(r+i)/2-1)) (2*r-e-a)<=H)
 :0<=29*i-27*v+9*k+13*r-6*e-5*w-9*g+9*D+(g-g%16)+H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 let G:=g/8
 let Pm:=z/8
 have gg:g=8*G:=OC gd
 have zo:z=8*Pm:=OC zd
 by_contra! KG
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,v0⟩⟩
 ·have x0 : 0 ≤ (i) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo;omega
  have x2 : 0 ≤ (-1)*(i)+(-1)*(v)+1 := by clear * - iv ii iv vn en eu rn an gg zo;omega
  have x3 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo;omega
  have x4 : 0 ≤ (r) := by clear * - rn ii iv vn en eu rn an gg zo;omega
  have x5 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo;omega
  have x6 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo;omega
  have x7 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo;omega
  have x8 : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo;omega
  have x9 : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-8)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo;omega
  have KW : 0 ≤ (k)+(-1)*(r)+(w)+8*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo;omega
  have LH : 0 ≤ (u)+(D)+(-2)*((u/2)) := by clear * - lo ii iv vn en eu rn an gg zo;omega
  have LS : 0 ≤ (-1)*(u)+2*((u/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have LU : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Kp : (0 ≤ (k)+2*(w)+(-16)*(G)+(-1)*(a) ∨ 0 ≤ 2*(k)+(-1)*(r)+2*(w)) := by clear * - sh ii iv vn en eu rn an gg zo;omega
  have KN : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo;omega
  have La : 0 ≤ (-1)*(G) := by clear * - g0 ii iv vn en eu rn an gg zo;omega
  have Ku : 0 ≤ (i)+(r)+(-1)*(w) := by clear * - wi ii iv vn en eu rn an gg zo;omega
  have KV : (0 ≤ (-1)*(v) ∨ 0 ≤ (r)+(-2)) := by clear * - z3 vn ii iv vn en eu rn an gg zo;omega
  have KL : (0 ≤ (i)+(-1) ∨ (0 ≤ (-1)*(e) ∨ (0 ≤ (r)+(-3) ∨ (0 ≤ (k)+(-1) ∨ (0 ≤ (-1)*(w)+(-1) ∨ (0 ≤ (w)+(-1) ∨ 0 ≤ (M)+(-2))))))) := by clear * - mz g0 ki ii er en eu ii iv vn en eu rn an gg zo;omega
  have MI : 0 ≤ (-1)*(w)+(H)+(-2)*(((M-w)/2)) := by clear * - floor ii iv vn en eu rn an gg zo;omega
  have MU : 0 ≤ (w)+(-1)*(M)+2*(((M-w)/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MJ : 0 ≤ (-29)*(i)+27*(v)+(-9)*(k)+(-13)*(r)+6*(e)+5*(w)+72*(G)+(-9)*(D)+(-16)*((G/2))+(-1)*(H)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo;omega
  have MD : (0 ≤ (D) ∨ 0 ≤ (-1)*(D)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Mq : (0 ≤ ((r/2)) ∨ 0 ≤ (-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have NJ : (0 ≤ ((G/2)) ∨ 0 ≤ (-1)*((G/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Ms : (0 ≤ (((M-w)/2)) ∨ 0 ≤ (-1)*(((M-w)/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Lr : (0 ≤ (k) ∨ 0 ≤ (-1)*(k)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have NP : (0 ≤ (((M-w)/2))+(-1) ∨ 0 ≤ (-1)*(((M-w)/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Nb : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Nk : (0 ≤ (k)+(-1) ∨ 0 ≤ (-1)*(k)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have OV : (0 ≤ ((r/2))+(-1) ∨ 0 ≤ (-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have PK : (0 ≤ (v) ∨ 0 ≤ (-1)*(v)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have O9 : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have RG : (0 ≤ (w) ∨ 0 ≤ (-1)*(w)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Ri : (0 ≤ (k)+(w)+4*(Pm)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(k)+(-1)*(w)+(-4)*(Pm)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have TU : (0 ≤ (w)+(-1) ∨ 0 ≤ (-1)*(w)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have TG : (0 ≤ (-1)*(G)+((G/2)) ∨ 0 ≤ (G)+(-1)*((G/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have VE : (0 ≤ (-4)*(Pm)+(u)+((r/2))+(-1)*((u/2))+(-1) ∨ 0 ≤ 4*(Pm)+(-1)*(u)+(-1)*((r/2))+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have VX : (0 ≤ (w)+(((M-w)/2))+(-1) ∨ 0 ≤ (-1)*(w)+(-1)*(((M-w)/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Xa : (0 ≤ (w)+(-8)*(G)+(-1) ∨ 0 ≤ (-1)*(w)+8*(G)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Xd : (0 ≤ (r)+(-1)*(e)+(-1)*((r/2)) ∨ 0 ≤ (-1)*(r)+(e)+((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Xk : (0 ≤ (i)+(r)+4*(Pm)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(i)+(-1)*(r)+(-4)*(Pm)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have pQ : (0 ≤ (r)+(-1) ∨ 0 ≤ (-1)*(r)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have sN : (0 ≤ (w)+4*(Pm)+(-1)*(u)+((u/2))+(-1) ∨ 0 ≤ (-1)*(w)+(-4)*(Pm)+(u)+(-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have sO : (0 ≤ (k)+(w)+(-1) ∨ 0 ≤ (-1)*(k)+(-1)*(w)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x46 : (0 ≤ (H)+(-1) ∨ 0 ≤ (-1)*(H)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x47 : (0 ≤ (-1)*(r)+((r/2)) ∨ 0 ≤ (r)+(-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  exact P0.cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (i)) (.branch 2 (.leaf (b)) (.leaf (v)))) (.branch 4 (.leaf (k)) (.branch 5 (.leaf (r)) (.leaf (e))))) (.branch 9 (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))) (.branch 10 (.leaf (Pm)) (.branch 11 (.leaf (u)) (.leaf (n)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2))))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))) (.branch 21 (.branch 19 (.leaf (H)) (.branch 20 (.leaf (t)) (.leaf (xx)))) (.branch 22 (.leaf (yn)) (.branch 23 (.leaf (((M-w)/2))) (.leaf (((r+i)/2)))))))) ⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨x9,⟨KW,LH⟩⟩⟩⟩,⟨⟨⟨LS,⟨LU,Kp⟩⟩,⟨KN,⟨La,Ku⟩⟩⟩,⟨⟨KV,⟨KL,MI⟩⟩,⟨MU,⟨MJ,MD⟩⟩⟩⟩⟩,⟨⟨⟨⟨Mq,⟨NJ,Ms⟩⟩,⟨Lr,⟨NP,Nb⟩⟩⟩,⟨⟨Nk,⟨OV,PK⟩⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩,⟨⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩,⟨⟨Xk,⟨pQ,sN⟩⟩,⟨sO,⟨x46,x47⟩⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo;omega
  have x2 : 0 ≤ (-1)*(i)+(-1)*(v)+1 := by clear * - iv ii iv vn en eu rn an gg zo;omega
  have x3 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo;omega
  have x4 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo;omega
  have x5 : 0 ≤ (D)+1 := by clear * - lo ii iv vn en eu rn an gg zo;omega
  have x6 : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x7 : (0 ≤ (i)+(r)+(-1)*(w) ∨ (0 ≤ 2*(i)+(r)+(-1)*(e)+(-2)*(w)+16*(G) ∨ 0 ≤ 10*(i)+8*(r)+(-4)*(e)+(-10)*(w)+64*(G)+4)) := by clear * - ml ii iv vn en eu rn an gg zo;omega
  have x8 : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo;omega
  have x9 : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo;omega
  have KW : 0 ≤ (r)+(-8)*(G) := by clear * - gr ii iv vn en eu rn an gg zo;omega
  have LH : 0 ≤ (-1)*(M)+(H)+1 := by clear * - floor ii iv vn en eu rn an gg zo;omega
  have LS : 0 ≤ (-29)*(i)+27*(v)+(-9)*(k)+(-13)*(r)+6*(e)+5*(w)+72*(G)+(-9)*(D)+(-16)*((G/2))+(-1)*(H)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo;omega
  exact P1.cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (i)) (.branch 2 (.leaf (b)) (.leaf (v)))) (.branch 4 (.leaf (k)) (.branch 5 (.leaf (r)) (.leaf (e))))) (.branch 9 (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))) (.branch 10 (.leaf (Pm)) (.branch 11 (.leaf (u)) (.leaf (n)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2))))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))) (.branch 21 (.branch 19 (.leaf (H)) (.branch 20 (.leaf (t)) (.leaf (xx)))) (.branch 22 (.leaf (yn)) (.branch 23 (.leaf (((M-w)/2))) (.leaf (((r+i)/2)))))))) ⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨⟨x9,KW⟩,⟨LH,LS⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo;omega
  have x2 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo;omega
  have x3 : 0 ≤ (r) := by clear * - rn ii iv vn en eu rn an gg zo;omega
  have x4 : 0 ≤ (r)+(-1)*(e)+(-2)*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo;omega
  have x5 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo;omega
  have x6 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo;omega
  have x7 : 0 ≤ (Pm) := by clear * - zn ii iv vn en eu rn an gg zo;omega
  have x8 : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-8)*(Pm)+(u) := by clear * - ord ii iv vn en eu rn an gg zo;omega
  have x9 : 0 ≤ (k)+(-1)*(r)+(w)+8*(Pm)+(-1)*(u) := by clear * - ord ii iv vn en eu rn an gg zo;omega
  have KW : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have LH : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo;omega
  have LS : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo;omega
  have LU : 0 ≤ (-1)*(v)+(e) := by clear * - ve vn ii iv vn en eu rn an gg zo;omega
  have Kp : 0 ≤ (u) := by clear * - un ii iv vn en eu rn an gg zo;omega
  have KN : 0 ≤ (-1)*(u) := by clear * - un ii iv vn en eu rn an gg zo;omega
  have La : 0 ≤ (i)+(r)+(-8)*(G)+(D) := by clear * - lg ii iv vn en eu rn an gg zo;omega
  have Ku : (0 ≤ (-1)*(v) ∨ 0 ≤ (r)+(-2)) := by clear * - vr vn ii iv vn en eu rn an gg zo;omega
  have KV : 0 ≤ (-1)*(w)+(H)+(-2)*(((M-w)/2)) := by clear * - floor ii iv vn en eu rn an gg zo;omega
  have KL : 0 ≤ (w)+(-1)*(M)+2*(((M-w)/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MI : 0 ≤ (-29)*(i)+27*(v)+(-9)*(k)+(-13)*(r)+6*(e)+5*(w)+72*(G)+(-9)*(D)+(-16)*((G/2))+(-1)*(H)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo;omega
  have MU : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MJ : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MD : (0 ≤ (k)+(-1) ∨ 0 ≤ (-1)*(k)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Mq : (0 ≤ ((r/2)) ∨ 0 ≤ (-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have NJ : (0 ≤ (w)+(-1) ∨ 0 ≤ (-1)*(w)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Ms : (0 ≤ (v) ∨ 0 ≤ (-1)*(v)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Lr : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have NP : (0 ≤ (Pm)+(-1) ∨ 0 ≤ (-1)*(Pm)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Nb : (0 ≤ (((M-w)/2)) ∨ 0 ≤ (-1)*(((M-w)/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Nk : (0 ≤ ((r/2))+(-1) ∨ 0 ≤ (-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have OV : (0 ≤ (H)+(-1) ∨ 0 ≤ (-1)*(H)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have PK : (0 ≤ (k) ∨ 0 ≤ (-1)*(k)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have O9 : (0 ≤ (((M-w)/2))+(-3) ∨ 0 ≤ (-1)*(((M-w)/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have RG : (0 ≤ (v)+(-1) ∨ 0 ≤ (-1)*(v)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  exact P2.cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (i)) (.branch 2 (.leaf (b)) (.leaf (v)))) (.branch 4 (.leaf (k)) (.branch 5 (.leaf (r)) (.leaf (e))))) (.branch 9 (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))) (.branch 10 (.leaf (Pm)) (.branch 11 (.leaf (u)) (.leaf (n)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2))))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))) (.branch 21 (.branch 19 (.leaf (H)) (.branch 20 (.leaf (t)) (.leaf (xx)))) (.branch 22 (.leaf (yn)) (.branch 23 (.leaf (((M-w)/2))) (.leaf (((r+i)/2)))))))) ⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,x7⟩⟩⟩,⟨⟨⟨x8,x9⟩,⟨KW,LH⟩⟩,⟨⟨LS,LU⟩,⟨Kp,⟨KN,La⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ku,KV⟩,⟨KL,MI⟩⟩,⟨⟨MU,MJ⟩,⟨MD,⟨Mq,NJ⟩⟩⟩⟩,⟨⟨⟨Ms,Lr⟩,⟨NP,Nb⟩⟩,⟨⟨Nk,OV⟩,⟨PK,⟨O9,RG⟩⟩⟩⟩⟩⟩
 ·have x0 : 0 ≤ (i) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x1 : 0 ≤ (b) := by clear * - bn ii iv vn en eu rn an gg zo;omega
  have x2 : 0 ≤ (-1)*(e)+1 := by clear * - eu ii iv vn en eu rn an gg zo;omega
  have x3 : 0 ≤ (a) := by clear * - an ii iv vn en eu rn an gg zo;omega
  have x4 : 0 ≤ (-1)*(r)+(e)+2*((r/2)) := by clear * - er en eu ii iv vn en eu rn an gg zo;omega
  have x5 : 0 ≤ 3*(i)+(-1)*(b)+(-4)*(v)+2*(k)+(-1)*(w) := by clear * - so ii iv vn en eu rn an gg zo;omega
  have x6 : 0 ≤ (G)+(-1) := by clear * - ge ii iv vn en eu rn an gg zo;omega
  have x7 : 0 ≤ (r)+(w)+(-16)*(G)+(-1)*(a) := by clear * - wm ii iv vn en eu rn an gg zo;omega
  have x8 : 0 ≤ (i)+(-4)*(v)+2*(r)+(-1)*(w) := by clear * - wv ii iv vn en eu rn an gg zo;omega
  have x9 : 0 ≤ 5*(i)+4*(r)+(-2)*(e)+(-5)*(w)+32*(G)+2 := by clear * - wp ii iv vn en eu rn an gg zo;omega
  have KW : 0 ≤ (-1)*(G)+2*((G/2))+1 := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have LH : 0 ≤ (-1)*(M)+(H)+1 := by clear * - floor ii iv vn en eu rn an gg zo;omega
  have LS : 0 ≤ (i)+(M) := by clear * - mr ii iv vn en eu rn an gg zo;omega
  have LU : (0 ≤ (-1)*(e) ∨ (0 ≤ (-1)*(r)+2 ∨ (0 ≤ (a)+(-1) ∨ (0 ≤ (i)+(-1) ∨ 0 ≤ (M)+(-3))))) := by clear * - mt ge en ii an ii iv vn en eu rn an gg zo;omega
  have Kp : 0 ≤ (i)+(r)+(-2)*(((r+i)/2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have KN : 0 ≤ (k)+(-1)*(e)+(w)+(D)+(-2)*((r/2))+(-2)*((u/2)) := by clear * - lo ord zz er en eu ii iv vn en eu rn an gg zo;omega
  have La : 0 ≤ (-1)*(k)+(r)+(-1)*(w)+2*((u/2))+1 := by clear * - ord zz ii iv vn en eu rn an gg zo;omega
  have Ku : (0 ≤ (-1)*(k)+(r)+(-1)*(w) ∨ (0 ≤ (i)+(r)+(-16)*(G) ∨ (0 ≤ (-1)*(k)+(r)+(-1)*(w)+(-1)*(M)+(H)+1 ∨ (0 ≤ (-8)*(G)+(-1)*(M)+(H)+(((r+i)/2))+1 ∨ 0 ≤ (-2)*(r)+(e)+(a)+(H))))) := by clear * - MO mr ord zz ii iv vn en eu rn an gg zo;omega
  have KV : (0 ≤ (G)+(-2) ∨ (0 ≤ (r)+(-7) ∨ (0 ≤ (-1)*(r)+5 ∨ (0 ≤ (k)+(-6) ∨ (0 ≤ (i)+(-1) ∨ (0 ≤ (a)+(-1) ∨ 0 ≤ (M)+(-4))))))) := by clear * - A3R wm er en eu an ii ge so vn bn rt factor yn0 yn1 ii iv vn en eu rn an gg zo;omega
  have KL : 0 ≤ (-29)*(i)+27*(v)+(-9)*(k)+(-13)*(r)+6*(e)+5*(w)+72*(G)+(-9)*(D)+(-16)*((G/2))+(-1)*(H)+(-1) := by clear * - KG ii iv vn en eu rn an gg zo;omega
  have MI : (0 ≤ ((r/2))+(-4) ∨ 0 ≤ (-1)*((r/2))+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MU : (0 ≤ (G)+(-2) ∨ 0 ≤ (-1)*(G)+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MJ : (0 ≤ ((r/2))+(-3) ∨ 0 ≤ (-1)*((r/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have MD : (0 ≤ (D) ∨ 0 ≤ (-1)*(D)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Mq : (0 ≤ (v) ∨ 0 ≤ (-1)*(v)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have NJ : (0 ≤ (H)+(-11) ∨ 0 ≤ (-1)*(H)+10) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Ms : (0 ≤ (w)+(-12) ∨ 0 ≤ (-1)*(w)+11) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Lr : (0 ≤ ((u/2))+(-6) ∨ 0 ≤ (-1)*((u/2))+5) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have NP : (0 ≤ (k)+(-7) ∨ 0 ≤ (-1)*(k)+6) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Nb : (0 ≤ (-3)*(G)+((r/2)) ∨ 0 ≤ 3*(G)+(-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Nk : (0 ≤ (i)+(-1) ∨ 0 ≤ (-1)*(i)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have OV : (0 ≤ (e)+(-8)*(G)+2*((r/2))+((u/2))+(-3) ∨ 0 ≤ (-1)*(e)+8*(G)+(-2)*((r/2))+(-1)*((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have PK : (0 ≤ (v)+(-1) ∨ 0 ≤ (-1)*(v)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have O9 : (0 ≤ (k)+(-6) ∨ 0 ≤ (-1)*(k)+5) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have RG : (0 ≤ (i)+(-2)*(v)+(r)+(-8)*(G)+((r/2))+(-1) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+8*(G)+(-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Ri : (0 ≤ ((u/2))+(-5) ∨ 0 ≤ (-1)*((u/2))+4) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have TU : (0 ≤ 2*(i)+(-2)*(r)+(-1)*(w)+8*((r/2)) ∨ 0 ≤ (-2)*(i)+2*(r)+(w)+(-8)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have TG : (0 ≤ (e) ∨ 0 ≤ (-1)*(e)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have VE : (0 ≤ (-2)*((r/2))+(H)+(-9) ∨ 0 ≤ 2*((r/2))+(-1)*(H)+8) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have VX : (0 ≤ (-9)*(i)+9*(v)+(-3)*(k)+(-6)*(r)+2*(e)+2*(w)+18*(G)+(-3)*(D)+4*((r/2))+(-4)*((G/2))+(-5) ∨ 0 ≤ 9*(i)+(-9)*(v)+3*(k)+6*(r)+(-2)*(e)+(-2)*(w)+(-18)*(G)+3*(D)+(-4)*((r/2))+4*((G/2))+4) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Xa : (0 ≤ (r)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(r)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Xd : (0 ≤ (e)+(-1) ∨ 0 ≤ (-1)*(e)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Xk : (0 ≤ (H)+(-9) ∨ 0 ≤ (-1)*(H)+8) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have pQ : (0 ≤ (k)+(-5) ∨ 0 ≤ (-1)*(k)+4) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have sN : (0 ≤ (i)+(-2) ∨ 0 ≤ (-1)*(i)+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have sO : (0 ≤ (-1)*(k)+(e)+(-8)*(G)+2*((r/2))+((u/2))+2 ∨ 0 ≤ (k)+(-1)*(e)+8*(G)+(-2)*((r/2))+(-1)*((u/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x46 : (0 ≤ (M) ∨ 0 ≤ (-1)*(M)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x47 : (0 ≤ (k)+(-3) ∨ 0 ≤ (-1)*(k)+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have yM : (0 ≤ (i)+(-2)*(e)+(-1)*(w)+7*(G)+5 ∨ 0 ≤ (-1)*(i)+2*(e)+(w)+(-7)*(G)+(-6)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x49 : (0 ≤ (r)+(-6) ∨ 0 ≤ (-1)*(r)+5) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x50 : (0 ≤ (-2)*(k)+(H)+(-2) ∨ 0 ≤ 2*(k)+(-1)*(H)+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x51 : (0 ≤ (w)+(-1)*(H)+2 ∨ 0 ≤ (-1)*(w)+(H)+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x52 : (0 ≤ (-1)*(k)+(r)+(-1) ∨ 0 ≤ (k)+(-1)*(r)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x53 : (0 ≤ (-9)*(i)+9*(v)+(-7)*(k)+(-4)*(r)+2*(e)+(-2)*(w)+18*(G)+(-3)*(D)+10*((u/2))+(-4)*((G/2))+(H)+(-4) ∨ 0 ≤ 9*(i)+(-9)*(v)+7*(k)+4*(r)+(-2)*(e)+2*(w)+(-18)*(G)+3*(D)+(-10)*((u/2))+4*((G/2))+(-1)*(H)+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x54 : (0 ≤ (k)+(-1)*((u/2))+(-3) ∨ 0 ≤ (-1)*(k)+((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x55 : (0 ≤ (-2)*(k)+(w) ∨ 0 ≤ 2*(k)+(-1)*(w)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x56 : (0 ≤ 2*(i)+(-2)*(r)+(-1)*(w)+8*((r/2))+3 ∨ 0 ≤ (-2)*(i)+2*(r)+(w)+(-8)*((r/2))+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x57 : (0 ≤ 2*(i)+(-2)*(v)+2*(k)+(-1)*(w)+(-1) ∨ 0 ≤ (-2)*(i)+2*(v)+(-2)*(k)+(w)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x58 : (0 ≤ (k)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(k)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x59 : (0 ≤ 2*(i)+(-2)*(v)+(k)+(-1)*(w)+(-8)*(G)+3*((r/2))+((u/2))+1 ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(k)+(w)+8*(G)+(-3)*((r/2))+(-1)*((u/2))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x60 : (0 ≤ (-3)*((u/2))+(H) ∨ 0 ≤ 3*((u/2))+(-1)*(H)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x61 : (0 ≤ (-3)*((r/2))+((u/2))+3 ∨ 0 ≤ 3*((r/2))+(-1)*((u/2))+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x62 : (0 ≤ (k)+(-2)*(r)+6 ∨ 0 ≤ (-1)*(k)+2*(r)+(-7)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x63 : (0 ≤ (k)+(-1)*(r) ∨ 0 ≤ (-1)*(k)+(r)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x64 : (0 ≤ ((G/2))+(-1) ∨ 0 ≤ (-1)*((G/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x65 : (0 ≤ ((r/2))+(-6) ∨ 0 ≤ (-1)*((r/2))+5) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x66 : (0 ≤ (((r+i)/2))+(-6) ∨ 0 ≤ (-1)*(((r+i)/2))+5) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x67 : (0 ≤ (G)+(-3) ∨ 0 ≤ (-1)*(G)+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x68 : (0 ≤ ((u/2))+(-16) ∨ 0 ≤ (-1)*((u/2))+15) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x69 : (0 ≤ (k)+(-17) ∨ 0 ≤ (-1)*(k)+16) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x70 : (0 ≤ ((r/2))+(-9) ∨ 0 ≤ (-1)*((r/2))+8) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x71 : (0 ≤ (w)+(-4)*((r/2))+(-1) ∨ 0 ≤ (-1)*(w)+4*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x72 : (0 ≤ 2*(i)+(-2)*(v)+(r)+(M)+(-1)*((r/2))+(-1)*(((r+i)/2))+(-1) ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(r)+(-1)*(M)+((r/2))+(((r+i)/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x73 : (0 ≤ (r)+(-4)*(G)+(-4) ∨ 0 ≤ (-1)*(r)+4*(G)+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x74 : (0 ≤ (-2)*((r/2))+((u/2)) ∨ 0 ≤ 2*((r/2))+(-1)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x75 : (0 ≤ (-8)*(G)+2*((r/2))+((u/2))+(-3) ∨ 0 ≤ 8*(G)+(-2)*((r/2))+(-1)*((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x76 : (0 ≤ (((r+i)/2))+(-2) ∨ 0 ≤ (-1)*(((r+i)/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x77 : (0 ≤ (-1)*(w)+9 ∨ 0 ≤ (w)+(-10)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x78 : (0 ≤ (i)+(-2)*(v)+(r)+(-1)*(w)+4 ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+(w)+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x79 : (0 ≤ 21*(i)+(-11)*(v)+(-3)*(k)+(-2)*(r)+12*(e)+(-6)*(w)+(-28)*(G)+(-3)*(D)+20*((r/2))+4*((u/2))+24*((G/2))+3*(H)+34 ∨ 0 ≤ (-21)*(i)+11*(v)+3*(k)+2*(r)+(-12)*(e)+6*(w)+28*(G)+3*(D)+(-20)*((r/2))+(-4)*((u/2))+(-24)*((G/2))+(-3)*(H)+(-35)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x80 : (0 ≤ (-1)*(H)+4 ∨ 0 ≤ (H)+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x81 : (0 ≤ 2*(i)+(-2)*(v)+(r)+(-8)*(G)+(M)+((r/2))+(-1) ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(r)+8*(G)+(-1)*(M)+(-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x82 : (0 ≤ (((r+i)/2))+(-4) ∨ 0 ≤ (-1)*(((r+i)/2))+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x83 : (0 ≤ (w)+(-13) ∨ 0 ≤ (-1)*(w)+12) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x84 : (0 ≤ ((r/2))+((u/2))+(-10) ∨ 0 ≤ (-1)*((r/2))+(-1)*((u/2))+9) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x85 : (0 ≤ (k)+(-1)*(r)+(-1) ∨ 0 ≤ (-1)*(k)+(r)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x86 : (0 ≤ (i)+(-2)*(v)+(-1)*(k)+2*(r)+(-1)*(w)+((u/2)) ∨ 0 ≤ (-1)*(i)+2*(v)+(k)+(-2)*(r)+(w)+(-1)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x87 : (0 ≤ (-1)*(r)+7 ∨ 0 ≤ (r)+(-8)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x88 : (0 ≤ ((r/2))+(-1)*((u/2))+2 ∨ 0 ≤ (-1)*((r/2))+((u/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x89 : (0 ≤ (e)+1 ∨ 0 ≤ (-1)*(e)+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x90 : (0 ≤ (-1)*(k)+(-8)*(G)+2*((r/2))+((u/2))+2 ∨ 0 ≤ (k)+8*(G)+(-2)*((r/2))+(-1)*((u/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x91 : (0 ≤ (-1)*(r)+5 ∨ 0 ≤ (r)+(-6)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x92 : (0 ≤ (((r+i)/2))+(-3) ∨ 0 ≤ (-1)*(((r+i)/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x93 : (0 ≤ (w)+(-1)*(H) ∨ 0 ≤ (-1)*(w)+(H)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x94 : (0 ≤ (k)+(-1)*(w)+5 ∨ 0 ≤ (-1)*(k)+(w)+(-6)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x95 : (0 ≤ (-2)*(r)+(w) ∨ 0 ≤ 2*(r)+(-1)*(w)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x96 : (0 ≤ (-1)*(k)+(e)+((r/2))+((u/2))+(-3) ∨ 0 ≤ (k)+(-1)*(e)+(-1)*((r/2))+(-1)*((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x97 : (0 ≤ (w)+(-1)*(H)+(-1) ∨ 0 ≤ (-1)*(w)+(H)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x98 : (0 ≤ (-2)*(r)+(w)+(-1) ∨ 0 ≤ 2*(r)+(-1)*(w)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have x99 : (0 ≤ (-1)*(w)+11 ∨ 0 ≤ (w)+(-12)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BWC : (0 ≤ (r)+(-7) ∨ 0 ≤ (-1)*(r)+6) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BWD : (0 ≤ (((r+i)/2))+(-7) ∨ 0 ≤ (-1)*(((r+i)/2))+6) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BZ0 : (0 ≤ (-8)*(i)+9*(v)+(-3)*(k)+(-6)*(r)+4*(e)+2*(w)+14*(G)+(-3)*(D)+4*((r/2))+(-1)*((G/2))+(((r+i)/2))+(-4) ∨ 0 ≤ 8*(i)+(-9)*(v)+3*(k)+6*(r)+(-4)*(e)+(-2)*(w)+(-14)*(G)+3*(D)+(-4)*((r/2))+((G/2))+(-1)*(((r+i)/2))+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BZ1 : (0 ≤ (i)+(-2)*(v)+(e)+(-1)*(w)+2*((r/2))+((u/2)) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(e)+(w)+(-2)*((r/2))+(-1)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeO : (0 ≤ (i)+(-2)*(v)+(r)+(e)+(-8)*(G)+((r/2))+(-2) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+(-1)*(e)+8*(G)+(-1)*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeP : (0 ≤ (-1)*(k)+4 ∨ 0 ≤ (k)+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeQ : (0 ≤ (i)+(r)+(D)+(-1)*((r/2))+(-1)*(((r+i)/2))+(-1) ∨ 0 ≤ (-1)*(i)+(-1)*(r)+(-1)*(D)+((r/2))+(((r+i)/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeR : (0 ≤ (H)+(-4) ∨ 0 ≤ (-1)*(H)+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeS : (0 ≤ (M)+1 ∨ 0 ≤ (-1)*(M)+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeT : (0 ≤ (-3)*(k)+(H)+5 ∨ 0 ≤ 3*(k)+(-1)*(H)+(-6)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeU : (0 ≤ (k)+(-11) ∨ 0 ≤ (-1)*(k)+10) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BeV : (0 ≤ ((u/2))+(-11) ∨ 0 ≤ (-1)*((u/2))+10) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Biz : (0 ≤ (i)+(-2)*(v)+(r)+(-8)*(G)+((r/2)) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+8*(G)+(-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bnv : (0 ≤ (i)+((r/2))+(-1)*(((r+i)/2)) ∨ 0 ≤ (-1)*(i)+(-1)*((r/2))+(((r+i)/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bnw : (0 ≤ (-1)*(G)+2 ∨ 0 ≤ (G)+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bnx : (0 ≤ (-3)*(G)+((r/2))+1 ∨ 0 ≤ 3*(G)+(-1)*((r/2))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bny : (0 ≤ 2*(i)+(-2)*(v)+(k)+(-8)*(G)+((r/2)) ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(k)+8*(G)+(-1)*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bnz : (0 ≤ (i)+(-2)*(v)+(e)+(-8)*(G)+2*((r/2))+2 ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(e)+8*(G)+(-2)*((r/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn0 : (0 ≤ (k)+(-1)*((u/2)) ∨ 0 ≤ (-1)*(k)+((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn1 : (0 ≤ (i)+(-4)*(r)+5*(e)+(-1)*(w)+7*(G)+8*((r/2))+2 ∨ 0 ≤ (-1)*(i)+4*(r)+(-5)*(e)+(w)+(-7)*(G)+(-8)*((r/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn2 : (0 ≤ (-1)*(k)+(-8)*(G)+2*((r/2))+2*((u/2))+(-2) ∨ 0 ≤ (k)+8*(G)+(-2)*((r/2))+(-2)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn3 : (0 ≤ (i)+(-4)*(r)+(-2)*(e)+(-1)*(w)+7*(G)+8*((r/2))+9 ∨ 0 ≤ (-1)*(i)+4*(r)+2*(e)+(w)+(-7)*(G)+(-8)*((r/2))+(-10)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn4 : (0 ≤ (-8)*(G)+2*((r/2))+((u/2))+(-2) ∨ 0 ≤ 8*(G)+(-2)*((r/2))+(-1)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn5 : (0 ≤ (-2)*(k)+((u/2))+6 ∨ 0 ≤ 2*(k)+(-1)*((u/2))+(-7)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn6 : (0 ≤ (w)+(-2)*((u/2))+(-1) ∨ 0 ≤ (-1)*(w)+2*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn7 : (0 ≤ (-2)*((u/2))+(H) ∨ 0 ≤ 2*((u/2))+(-1)*(H)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Bn8 : (0 ≤ (i)+(-2)*(v)+(r)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtQ : (0 ≤ 2*(i)+(-2)*(v)+(k)+4*(r)+(-2)*(w)+(-1)*(((r+i)/2))+(-4) ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(k)+(-4)*(r)+2*(w)+(((r+i)/2))+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtR : (0 ≤ (r)+(-2)*((r/2))+(-1) ∨ 0 ≤ (-1)*(r)+2*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtS : (0 ≤ ((r/2))+(-1)*((u/2))+3 ∨ 0 ≤ (-1)*((r/2))+((u/2))+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtT : (0 ≤ (-2)*(G)+((r/2))+(-1) ∨ 0 ≤ 2*(G)+(-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtU : (0 ≤ (r)+(w)+(-19)*(G)+6*((r/2))+(-2)*((u/2))+6*((G/2))+(-8) ∨ 0 ≤ (-1)*(r)+(-1)*(w)+19*(G)+(-6)*((r/2))+2*((u/2))+(-6)*((G/2))+7) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtV : (0 ≤ (-4)*(G)+((r/2))+2 ∨ 0 ≤ 4*(G)+(-1)*((r/2))+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtW : (0 ≤ (k)+(-2)*((r/2)) ∨ 0 ≤ (-1)*(k)+2*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have BtX : (0 ≤ 2*(i)+(-2)*(v)+(k)+(-1)*((u/2))+(-1) ∨ 0 ≤ (-2)*(i)+2*(v)+(-1)*(k)+((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have B7L : (0 ≤ (H)+(((r+i)/2))+(-13) ∨ 0 ≤ (-1)*(H)+(-1)*(((r+i)/2))+12) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have B7M : (0 ≤ (k)+(-1)*(w)+((u/2))+(-1) ∨ 0 ≤ (-1)*(k)+(w)+(-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have B7N : (0 ≤ (r)+((u/2))+(-13) ∨ 0 ≤ (-1)*(r)+(-1)*((u/2))+12) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have B7O : (0 ≤ (-1)*(k)+7 ∨ 0 ≤ (k)+(-8)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have B7P : (0 ≤ 2*(i)+(-4)*(v)+4*(r)+(-2)*(e)+(-1)*(w)+(-8)*(G)+(D)+(-2)*((r/2))+((u/2))+(-2) ∨ 0 ≤ (-2)*(i)+4*(v)+(-4)*(r)+2*(e)+(w)+8*(G)+(-1)*(D)+2*((r/2))+(-1)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have B7Q : (0 ≤ (e)+(-8)*(G)+((r/2))+((u/2))+(-1) ∨ 0 ≤ (-1)*(e)+8*(G)+(-1)*((r/2))+(-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have CFQ : (0 ≤ (w)+(-1)*(H)+(-2) ∨ 0 ≤ (-1)*(w)+(H)+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have CFR : (0 ≤ (-1)*((u/2))+4 ∨ 0 ≤ ((u/2))+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have CFS : (0 ≤ (r)+(-8)*(G)+((u/2))+(-3) ∨ 0 ≤ (-1)*(r)+8*(G)+(-1)*((u/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have CFT : (0 ≤ (r)+(-3)*((r/2))+1 ∨ 0 ≤ (-1)*(r)+3*((r/2))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have CPT : (0 ≤ 3*(i)+(-4)*(v)+(-4)*(k)+(-2)*(r)+8*(e)+(-7)*(w)+20*((r/2))+12*((u/2))+(-5) ∨ 0 ≤ (-3)*(i)+4*(v)+4*(k)+2*(r)+(-8)*(e)+7*(w)+(-20)*((r/2))+(-12)*((u/2))+4) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have CaI : (0 ≤ ((u/2))+(-1)*(H)+5 ∨ 0 ≤ (-1)*((u/2))+(H)+(-6)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Cmo : (0 ≤ (w)+(-1)*((u/2))+(-7) ∨ 0 ≤ (-1)*(w)+((u/2))+6) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Cmp : (0 ≤ (w)+(-3)*((u/2))+3 ∨ 0 ≤ (-1)*(w)+3*((u/2))+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Cmq : (0 ≤ (w)+(-4)*((r/2)) ∨ 0 ≤ (-1)*(w)+4*((r/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Cmr : (0 ≤ (-2)*(k)+(H) ∨ 0 ≤ 2*(k)+(-1)*(H)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Cms : (0 ≤ (-2)*(G)+((r/2))+(-2) ∨ 0 ≤ 2*(G)+(-1)*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Cmt : (0 ≤ (-2)*(k)+(H)+(-1) ∨ 0 ≤ 2*(k)+(-1)*(H)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have C2n : (0 ≤ (-3)*(k)+2*(r)+(-8)*(G)+(-1)*((r/2))+3*((u/2))+(-1) ∨ 0 ≤ 3*(k)+(-2)*(r)+8*(G)+((r/2))+(-3)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have C2o : (0 ≤ (w)+(-3)*((u/2))+4 ∨ 0 ≤ (-1)*(w)+3*((u/2))+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have C2p : (0 ≤ (-1)*(k)+((u/2))+(-1) ∨ 0 ≤ (k)+(-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have C2q : (0 ≤ 2*(r)+(-8)*(G)+(-1)*((r/2))+(-1) ∨ 0 ≤ (-2)*(r)+8*(G)+((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have C2r : (0 ≤ (k)+(-2)*(r)+5 ∨ 0 ≤ (-1)*(k)+2*(r)+(-6)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKU : (0 ≤ (-1)*(k)+(r)+((r/2))+(-4) ∨ 0 ≤ (k)+(-1)*(r)+(-1)*((r/2))+3) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKV : (0 ≤ (-2)*(r)+(H) ∨ 0 ≤ 2*(r)+(-1)*(H)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKW : (0 ≤ (-1)*(r)+(e)+(w)+(-8)*(G)+((r/2))+(-1) ∨ 0 ≤ (r)+(-1)*(e)+(-1)*(w)+8*(G)+(-1)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKX : (0 ≤ (r)+(-1)*(H)+4 ∨ 0 ≤ (-1)*(r)+(H)+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKY : (0 ≤ (r)+(-1)*(((r+i)/2))+(-5) ∨ 0 ≤ (-1)*(r)+(((r+i)/2))+4) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKZ : (0 ≤ (k)+(-1)*(H)+3 ∨ 0 ≤ (-1)*(k)+(H)+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKa : (0 ≤ (D)+(-1) ∨ 0 ≤ (-1)*(D)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKb : (0 ≤ (i)+(-1)*(r)+(e)+((r/2))+((u/2))+(-1)*(((r+i)/2))+(-1) ∨ 0 ≤ (-1)*(i)+(r)+(-1)*(e)+(-1)*((r/2))+(-1)*((u/2))+(((r+i)/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKc : (0 ≤ 2*(((r+i)/2))+(-6) ∨ 0 ≤ (-2)*(((r+i)/2))+5) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKd : (0 ≤ (w)+(-1)*(((r+i)/2))+(-11) ∨ 0 ≤ (-1)*(w)+(((r+i)/2))+10) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKe : (0 ≤ (-1)*(i)+(-3)*(v)+(-16)*(k)+(-9)*(r)+(-15)*(e)+4*(w)+(-2)*(G)+2*(D)+13*((r/2))+12*((u/2))+4*((G/2))+(-1)*(H)+2 ∨ 0 ≤ (i)+3*(v)+16*(k)+9*(r)+15*(e)+(-4)*(w)+2*(G)+(-2)*(D)+(-13)*((r/2))+(-12)*((u/2))+(-4)*((G/2))+(H)+(-3)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKf : (0 ≤ (r)+(-1)*(H)+3 ∨ 0 ≤ (-1)*(r)+(H)+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKg : (0 ≤ (-1)*(((r+i)/2))+3 ∨ 0 ≤ (((r+i)/2))+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKh : (0 ≤ 3*(i)+(k)+2*(r)+(-1)*(e)+(-2)*(w)+4*(G)+(((r+i)/2))+1 ∨ 0 ≤ (-3)*(i)+(-1)*(k)+(-2)*(r)+(e)+2*(w)+(-4)*(G)+(-1)*(((r+i)/2))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKi : (0 ≤ (w)+(-12)*(G)+((r/2))+(-2) ∨ 0 ≤ (-1)*(w)+12*(G)+(-1)*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKj : (0 ≤ (-4)*(G)+((u/2))+(-2) ∨ 0 ≤ 4*(G)+(-1)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKk : (0 ≤ (r)+(w)+(-8)*(G)+((r/2))+(-1)*(H)+(-1) ∨ 0 ≤ (-1)*(r)+(-1)*(w)+8*(G)+(-1)*((r/2))+(H)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKl : (0 ≤ (r)+(-4)*(G)+(-2) ∨ 0 ≤ (-1)*(r)+4*(G)+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have DKm : (0 ≤ (i)+(-2)*(v)+(r)+(-1)*(w)+2*((r/2))+(-1) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+(w)+(-2)*((r/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgt : (0 ≤ (k)+(-8)*(G)+(-1)*((r/2))+((u/2)) ∨ 0 ≤ (-1)*(k)+8*(G)+((r/2))+(-1)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgu : (0 ≤ (-1)*(k)+6 ∨ 0 ≤ (k)+(-7)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgv : (0 ≤ (i)+(-1)*(v)+2*((r/2))+((u/2))+(-1)*(H) ∨ 0 ≤ (-1)*(i)+(v)+(-2)*((r/2))+(-1)*((u/2))+(H)+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgw : (0 ≤ (k)+(-1)*(w)+3 ∨ 0 ≤ (-1)*(k)+(w)+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgx : (0 ≤ (k)+(-1)*(r)+((r/2))+((u/2))+(-1)*(H)+1 ∨ 0 ≤ (-1)*(k)+(r)+(-1)*((r/2))+(-1)*((u/2))+(H)+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgy : (0 ≤ (-3)*((u/2))+(H)+4 ∨ 0 ≤ 3*((u/2))+(-1)*(H)+(-5)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dgz : (0 ≤ (v)+(-2) ∨ 0 ≤ (-1)*(v)+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg0 : (0 ≤ (i)+(-2)*(v)+(-1)*(k)+2*(r)+(-8)*(G)+((u/2))+(-2) ∨ 0 ≤ (-1)*(i)+2*(v)+(k)+(-2)*(r)+8*(G)+(-1)*((u/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg1 : (0 ≤ (-2)*((r/2))+((u/2))+1 ∨ 0 ≤ 2*((r/2))+(-1)*((u/2))+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg2 : (0 ≤ (w)+(-3)*((r/2))+(-2) ∨ 0 ≤ (-1)*(w)+3*((r/2))+1) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg3 : (0 ≤ (r)+(-8)*(G)+1 ∨ 0 ≤ (-1)*(r)+8*(G)+(-2)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg4 : (0 ≤ (i)+(-2)*(v)+(r)+(-1)*(w)+((u/2)) ∨ 0 ≤ (-1)*(i)+2*(v)+(-1)*(r)+(w)+(-1)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg5 : (0 ≤ (r)+(-1)*(w)+((u/2))+(-1) ∨ 0 ≤ (-1)*(r)+(w)+(-1)*((u/2))) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg6 : (0 ≤ (i)+(-2)*(v)+(-1)*(k)+(r)+(-1)*(w)+2*((u/2)) ∨ 0 ≤ (-1)*(i)+2*(v)+(k)+(-1)*(r)+(w)+(-2)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have Dg7 : (0 ≤ (k)+(-1)*((r/2))+(-3) ∨ 0 ≤ (-1)*(k)+((r/2))+2) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have D9K : (0 ≤ (-1)*(k)+(-8)*(G)+2*((r/2))+((u/2))+3 ∨ 0 ≤ (k)+8*(G)+(-2)*((r/2))+(-1)*((u/2))+(-4)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have D9L : (0 ≤ (r)+(-8)*(G)+(-1)*((r/2))+((u/2)) ∨ 0 ≤ (-1)*(r)+8*(G)+((r/2))+(-1)*((u/2))+(-1)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  have D9M : (0 ≤ (-2)*(k)+(w)+(-1) ∨ 0 ≤ 2*(k)+(-1)*(w)) := by clear * - ii ii iv vn en eu rn an gg zo;omega
  exact P3.cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (i)) (.branch 2 (.leaf (b)) (.leaf (v)))) (.branch 4 (.leaf (k)) (.branch 5 (.leaf (r)) (.leaf (e))))) (.branch 9 (.branch 7 (.leaf (w)) (.branch 8 (.leaf (G)) (.leaf (a)))) (.branch 10 (.leaf (Pm)) (.branch 11 (.leaf (u)) (.leaf (n)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (D)) (.branch 14 (.leaf (M)) (.leaf ((r/2))))) (.branch 16 (.leaf ((u/2))) (.branch 17 (.leaf ((G/2))) (.leaf ((a/2)))))) (.branch 21 (.branch 19 (.leaf (H)) (.branch 20 (.leaf (t)) (.leaf (xx)))) (.branch 22 (.leaf (yn)) (.branch 23 (.leaf (((M-w)/2))) (.leaf (((r+i)/2)))))))) ⟨⟨⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨x9,⟨KW,LH⟩⟩⟩⟩,⟨⟨⟨LS,⟨LU,Kp⟩⟩,⟨KN,⟨La,Ku⟩⟩⟩,⟨⟨KV,⟨KL,MI⟩⟩,⟨MU,⟨MJ,MD⟩⟩⟩⟩⟩,⟨⟨⟨⟨Mq,⟨NJ,Ms⟩⟩,⟨Lr,⟨NP,Nb⟩⟩⟩,⟨⟨Nk,⟨OV,PK⟩⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩,⟨⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩,⟨⟨Xk,⟨pQ,sN⟩⟩,⟨sO,⟨x46,x47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨yM,⟨x49,x50⟩⟩,⟨x51,⟨x52,x53⟩⟩⟩,⟨⟨x54,⟨x55,x56⟩⟩,⟨x57,⟨x58,x59⟩⟩⟩⟩,⟨⟨⟨x60,⟨x61,x62⟩⟩,⟨x63,⟨x64,x65⟩⟩⟩,⟨⟨x66,⟨x67,x68⟩⟩,⟨x69,⟨x70,x71⟩⟩⟩⟩⟩,⟨⟨⟨⟨x72,⟨x73,x74⟩⟩,⟨x75,⟨x76,x77⟩⟩⟩,⟨⟨x78,⟨x79,x80⟩⟩,⟨x81,⟨x82,x83⟩⟩⟩⟩,⟨⟨⟨x84,⟨x85,x86⟩⟩,⟨x87,⟨x88,x89⟩⟩⟩,⟨⟨x90,⟨x91,x92⟩⟩,⟨⟨x93,x94⟩,⟨x95,x96⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨x97,⟨x98,x99⟩⟩,⟨BWC,⟨BWD,BZ0⟩⟩⟩,⟨⟨BZ1,⟨BeO,BeP⟩⟩,⟨BeQ,⟨BeR,BeS⟩⟩⟩⟩,⟨⟨⟨BeT,⟨BeU,BeV⟩⟩,⟨Biz,⟨Bnv,Bnw⟩⟩⟩,⟨⟨Bnx,⟨Bny,Bnz⟩⟩,⟨Bn0,⟨Bn1,Bn2⟩⟩⟩⟩⟩,⟨⟨⟨⟨Bn3,⟨Bn4,Bn5⟩⟩,⟨Bn6,⟨Bn7,Bn8⟩⟩⟩,⟨⟨BtQ,⟨BtR,BtS⟩⟩,⟨BtT,⟨BtU,BtV⟩⟩⟩⟩,⟨⟨⟨BtW,⟨BtX,B7L⟩⟩,⟨B7M,⟨B7N,B7O⟩⟩⟩,⟨⟨B7P,⟨B7Q,CFQ⟩⟩,⟨⟨CFR,CFS⟩,⟨CFT,CPT⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CaI,⟨Cmo,Cmp⟩⟩,⟨Cmq,⟨Cmr,Cms⟩⟩⟩,⟨⟨Cmt,⟨C2n,C2o⟩⟩,⟨C2p,⟨C2q,C2r⟩⟩⟩⟩,⟨⟨⟨DKU,⟨DKV,DKW⟩⟩,⟨DKX,⟨DKY,DKZ⟩⟩⟩,⟨⟨DKa,⟨DKb,DKc⟩⟩,⟨DKd,⟨DKe,DKf⟩⟩⟩⟩⟩,⟨⟨⟨⟨DKg,⟨DKh,DKi⟩⟩,⟨DKj,⟨DKk,DKl⟩⟩⟩,⟨⟨DKm,⟨Dgt,Dgu⟩⟩,⟨Dgv,⟨Dgw,Dgx⟩⟩⟩⟩,⟨⟨⟨Dgy,⟨Dgz,Dg0⟩⟩,⟨Dg1,⟨Dg2,Dg3⟩⟩⟩,⟨⟨Dg4,⟨Dg5,Dg6⟩⟩,⟨⟨Dg7,D9K⟩,⟨D9L,D9M⟩⟩⟩⟩⟩⟩⟩⟩
end C78x145
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
section
noncomputable def CLn (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):Finset L:=
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let d:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let ADK:=ext (KT (D.gj 2))
 (((AAa g ∪ AAa rv) ∪ (AAa k ∪ AAa d)) ∪
  (AAa y ∪ (uil D ∪ ui8 D))) ∪
  (AAa ADK ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem AG2 (data:A.AFC B r) (input:AaX A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (Aw0:(J*e).derivative≠0) (ON:Finset L) (hs:CLn A B ⊆ ON):
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let d:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let ADK:=ext (KT (D.gj 2))
 AZi (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)
  (∑ x∈ON,oM D x) (∑ x∈ON,uem D x)
  (∑ x∈ON,udQ D x) (∑ x∈ON,ord x k) (∑ x∈ON,ord x d)
  (∑ x∈ON,ord x y) (∑ x∈ON,ord x rv) (∑ x∈ON,ord x g)
  (∑ x∈ON,ord x ADK) (∑ x∈ON,ord x ADK%2) (∑ x∈ON,uf0 j J x):=by
 intro g rv k d y ADK
 have us:(((AAa g ∪ AAa rv) ∪ (AAa k ∪ AAa d)) ∪
  (AAa y ∪ (uil D ∪ ui8 D))) ∪
  (AAa ADK ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ ON:=hs
 have sg:AAa g ⊆ ON:=by intro x hx;apply us;simp[hx]
 have sr:AAa rv ⊆ ON:=by intro x hx;apply us;simp[hx]
 have sk:AAa k ⊆ ON:=by intro x hx;apply us;simp[hx]
 have sd:AAa d ⊆ ON:=by intro x hx;apply us;simp[hx]
 have sy:AAa y ⊆ ON:=by intro x hx;apply us;simp[hx]
 have sv:uil D ⊆ ON:=by intro x hx;apply us;simp[hx]
 have sb:ui8 D ⊆ ON:=by intro x hx;apply us;simp[hx]
 have av:=umP D ON
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change Mb g=_ at hg
 change 2*Mb k=_ at hk
 change Mb y=_ at hy
 change Mb rv=_ at hr
 change 2*Mb d=_ at hd
 have Ar7:(∑ x∈ON,ord x ADK%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ ON:=by
   intro x hx;apply us;simp[hx]
  have he:=unq (algebraMap K L) (D.gj 2) D.ucc ON cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[ADK]
  rw[ucj]
  omega
 have Ay7:(∑ x∈ON,ord x ADK)=((D.gj 2).natDegree:ℤ):=by
  have cover:AAa ADK⊆ON:=by intro x hx;apply us;simp[hx]
  have nz:KT (D.gj 2)≠0:=fun he=>
   D.ucc ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
  rw[yA ADK ON cover]
  dsimp only[ADK]
  rw[uec _ _ nz,AAJ]
 have ch:=u09 A B j J e Jn en Aw0 lB Zm ON
 have den:=uqq (A:=A) (B:=B) (r:=r)
 have yo:=umx (A:=A) (B:=B) (r:=r)
 have uo:=u5t (A:=A) (B:=B) (r:=r)
 rw[uo9 D input.Kw ON sv,urE D ON sb,Ay7,Ar7,
  yA k ON sk,yA d ON sd,yA y ON sy,
  yA rv ON sr,yA g ON sg,hg,hy,hr]
 constructor
 .have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [SV,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 .simp[SV]
 .simp[SV]
 .have hk':=congrArg (fun a:ℤ=>(a:ℚ)) hk
  push_cast at hk'
  exact hk'
 .have hd':=congrArg (fun a:ℤ=>(a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 .push_cast;exact yo
 .rfl
 .unfold Nc
  push_cast
  rw[den]
 .rfl
 .simp
 .have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem LJL (data:A.AFC B r) (input:AaX A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (Aw0:(J*e).derivative≠0)
  (sm:j<=1\/(j=2/\∃ f:EL,rho data=f^2)):AZl (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ):=by
 let middle:=ext (KT (D.gj 1))
 let nd:=ext (KT LY)
 let S:=(CLn A B ∪ uwH (EGB D)) ∪
    (AAa middle ∪ AAa nd)
 have ac:=AG2 data input j J e Jn en lB Zm Aw0 S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have hp:=OpB data input j J e Jn en lB Zm
 rcases sm with lo|⟨hj,sq⟩
 .have WC:j=0\/j=1:=by omega
  rcases WC with hj|hj
  .have MO:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=SV A B r 9:=by
    rw[Finset.sum_sub_distrib,yA middle S (Finset.subset_union_left.trans Finset.subset_union_right),
      yA nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
    have ByO:=ucP.udu
    have nn:LY≠0:=by intro z;rw[z,natDegree_zero] at ByO;omega
    have nz:KT (D.gj 1)≠0:=fun he=>
     input.bn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
    have nn':KT LY≠0:=fun he=>
     nn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
    unfold middle nd
    rw[uec _ _ nz,uec _ _ nn',AAJ,AAJ,ByO]
    exact le_rfl
   apply ac.sm0 MO
   have KX:=Finset.sum_le_sum (s:=S) (fun x _=>(hp x).1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
   simp only [Finset.sum_sub_distrib]
   exact KX
  .apply ac.sm1
   have KX:=Finset.sum_le_sum (s:=S) (fun x _=>(hp x).2.1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
   exact KX
 .apply ac.sp
  have KX:=Finset.sum_le_sum (s:=S) (fun x _=>(hp x).2.2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
  exact KX
theorem CRU (f:EL) (fn:f≠0) (df:Ou f≠0)
  (S:Finset L) (cover:AAa (Ou f/f) ⊆ S):
  (∑x∈S,ord x (Ou f/f))<=0:=by
 rw[yA _ S cover]
 exact (utG fn df).trans (by decide)
theorem GTT (j:ℕ) (jj:j=2\/j=3) (J:K[X]) (Jn:J≠0)
   (lB:A.WT B=J^(2^j)) (x:L):
  let g:=ord x (ext (KT (A.WT B)))
  uf0 j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=uk9 j J Jn x
 dsimp only at hp
 rw[<-lB] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:uf0 j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
local notation "jK" => algebraMap K L
theorem C2i (data:A.AFC B r) (input:AaX A r) (x:L):
 udQ D x=1 ->ord x (ext (KT (D.gj 2)))=1:=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 rw [AGx.site_values.2.2]
 intro hv
 have hk:kind=.three:=by
  clear * - hv
  cases kind<;>simp [ZR.threeCredit] at*
 exact pr.CWL hk
theorem IdO (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (f:EL) (df:Ou f≠0) (S:Finset L)
  (sub:(Bno ((ACN (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset⊆S):
 (∀x:L,(ord x (ext (A.AHp B))-ord x f)%4<=1) \/
 ∃ tw:L->ℤ,(∑x∈S,tw x)<=0/\ ∀x:L,-2<=tw x/\ -((ord x (ext (A.AHp B))-ord x f)%4)<=tw x/\
  (ord x f=0 ->0<ord x (f+1) ->4*((ord x (ext (A.AHp B))+ord x (f+1))/4)-ord x (ext (A.AHp B))<=tw x):=by
 let y:=(ACN (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=Bno y f⁻¹
 have fn:=Z5.nz df
 have fi:=inv_ne_zero fn
 have yn:y≠0:=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:ASe a y=0:=by
  have hh:y=ACN (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,ACN,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact G0e _ _ _
 have ey (x:L):ord x (ext (A.AHp B))=(y.rootMultiplicity x:ℤ):=
  ucj _ _
 have oi (x:L):ord x f⁻¹= -ord x f:=by
  have m:=Tp x fi fn
  rw[inv_mul_cancel₀ fn,ord_one] at m
  omega
 have op:f⁻¹+1=(f+1)/f:=by rw[add_div,div_self fn,one_div,add_comm]
 have pn:f⁻¹+1≠0:=by rw[op];exact div_ne_zero (add_one df) fn
 by_cases zp:ASe a P=0
 .left
  intro x
  have q:=(EXM yn fi x a).1 zp
  rw[oi x] at q
  rw[ey,sub_eq_add_neg];exact q
 right
 refine ⟨DFH a P,Im4 a P S sub,?_⟩
 intro x
 obtain ⟨lb,rb⟩:=(EXM yn fi x a).2 zp
 rw[oi x] at rb
 refine ⟨lb,?_,?_⟩
 .rw[ey,sub_eq_add_neg];exact rb
 intro hu _
 have v:=HXg yn fi pn x a (by rw[oi,hu,neg_zero]) ty zp
 rw[op,AOi x (add_one df) fn,hu,sub_zero] at v
 rw[ey]
 unfold P
 exact OC v
theorem HUT (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (r:K[X]) (S:Finset L) (hs:AAa (ext (KT B.den)) ⊆ S):
  ((∑x∈S,ord x (ext (KT B.den)):ℤ):ℚ)<=(SV A B r 18-SV A B r 19)/2:=by
 rw[<-uqq,yA _ S hs,uec _ _ (AXR B.ASI),AAJ,Int.cast_natCast]
set_option maxHeartbeats 4800000 in
theorem O4j (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^2)) (Zm:B.den=e^(2^2))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0)):AZl (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ):=by
 let m:=Axb (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let middle:=ext (KT (D.gj 1))
 let nd:=ext (KT LY)
 let S:=(((((CLn A B ∪ AAa m) ∪ AAa f) ∪ (Bno ((ACN (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ AAa (ext (KT B.den))) ∪ AAa (Ou f/f)) ∪
    (AAa middle ∪ AAa nd)
 have ac:=AG2 data input 2 J e Jn en lB Zm Aw0 S
   (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact CW2 data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=CRU f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=CWZ data input 2 0 (by decide) (.inr (by decide)) J e Jn en lB Zm f df hf
 have eq (x:L):let g:=ord x (ext (KT (A.WT B)));uf0 2 J x=g-g%8:=GTT 2 (by decide) J Jn lB x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[lB,natDegree_pow] at d
  exact d
 have AbA:=ucG.SNS A B J e Jn en lB Zm num S
 simp only[ucG.JiJ] at AbA
 obtain ⟨ht,AaP⟩:=AbA
 have MO:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=SV A B r 9:=by
  rw[Finset.sum_sub_distrib,yA middle S (Finset.subset_union_left.trans Finset.subset_union_right),
    yA nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
  have ByO:=ucP.udu
  have nn:LY≠0:=by intro z;rw[z,natDegree_zero] at ByO;omega
  have nz:KT (D.gj 1)≠0:=fun he=>
   input.bn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
  have nn':KT LY≠0:=fun he=>
   nn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
  unfold middle nd
  rw[uec _ _ nz,uec _ _ nn',AAJ,AAJ,ByO]
  exact le_rfl
 have Lg:((0<=12*((SV A B r) 10/2)+3*QY (SV A B r)-LV (SV A B r)-6*(Nc (SV A B r)-(SV A B r) 14)-3*Nc (SV A B r)+25*((SV A B r) 4+(SV A B r) 5)-7*(SV A B r) 5-18*(SV A B r) 6+(SV A B r) 8-((uby.Px (D.gj 2)).natDegree:ℚ)+2*0+2*((((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r)/4)) \/(0<=8*((SV A B r) 10/2)+5*QY (SV A B r)-3*LV (SV A B r)-4*(Nc (SV A B r)-(SV A B r) 14)-4*Nc (SV A B r)+24*((SV A B r) 4+(SV A B r) 5)-7*(SV A B r) 5-16*(SV A B r) 6+(SV A B r) 8-((uby.Px (D.gj 2)).natDegree:ℚ)+2*((((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r)/4)+6*((8*(((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r))/16)) \/(0<=6*((SV A B r) 10/2)+5*QY (SV A B r)-3*LV (SV A B r)-5*(Nc (SV A B r)-(SV A B r) 14)-2*Nc (SV A B r)+21*((SV A B r) 4+(SV A B r) 5)-6*(SV A B r) 5-16*(SV A B r) 6+(SV A B r) 8-((uby.Px (D.gj 2)).natDegree:ℚ)+2*((((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r)/4)+2*0+(SV A B r) 9))/\
  ((240:ℚ)*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S<=2097152+130*LV (SV A B r)+12*(((SV A B r) 18-(SV A B r) 19)/2) ->((0<=8*((SV A B r) 10/2)+6*QY (SV A B r)-2*LV (SV A B r)-4*(Nc (SV A B r)-(SV A B r) 14)-6*Nc (SV A B r)+19*((SV A B r) 4+(SV A B r) 5)-6*(SV A B r) 5-20*(SV A B r) 6+2*(SV A B r) 8-2*((uby.Px (D.gj 2)).natDegree:ℚ)+4*0+3*((((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r)/4)+8*((2097152+130*LV (SV A B r)+12*(((SV A B r) 18-(SV A B r) 19)/2))/240)) \/(0<=41*((SV A B r) 10/2)+41*QY (SV A B r)-82*LV (SV A B r)-11*(Nc (SV A B r)-(SV A B r) 14)-41*Nc (SV A B r)+100*((SV A B r) 4+(SV A B r) 5)+3*(SV A B r) 5-100*(SV A B r) 6+41*0+2*((((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r)/4)+85*(((SV A B r) 18-(SV A B r) 19)/2)+97*((2097152+130*LV (SV A B r)+12*(((SV A B r) 18-(SV A B r) 19)/2))/240)) \/(0<=19*((SV A B r) 10/2)+21*QY (SV A B r)-7*LV (SV A B r)-17*(Nc (SV A B r)-(SV A B r) 14)-9*Nc (SV A B r)+66*((SV A B r) 4+(SV A B r) 5)-14*(SV A B r) 5-52*(SV A B r) 6+4*(SV A B r) 8-4*((uby.Px (D.gj 2)).natDegree:ℚ)+0+8*((((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r)/4)+3*((8*(((SV A B r) 18-(SV A B r) 19)/2)+LV (SV A B r))/16)+6*((2097152+130*LV (SV A B r)+12*(((SV A B r) 18-(SV A B r) 19)/2))/240)+6*0+(SV A B r) 9)∧(0<=16*((SV A B r) 4+(SV A B r) 5)-3*(SV A B r) 5-12*(SV A B r) 6+4*((SV A B r) 10/2)+5*QY (SV A B r)-3*LV (SV A B r)-4*(Nc (SV A B r)-(SV A B r) 14)-2*Nc (SV A B r)+((SV A B r) 8-((uby.Px (D.gj 2)).natDegree:ℚ))+2*(((SV A B r) 18-(SV A B r) 19)/2+LV (SV A B r)/4)+(SV A B r) 9+((2097152+130*LV (SV A B r)+12*(((SV A B r) 18-(SV A B r) 19)/2))/240)))):=by
  have gm (x:L):ord x (ext (KT (A.WT B)))=4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[lB,map_pow,map_pow,Vj x (AWI (AXR Jn)),ucj];rfl
  have em (x:L):ord x (ext (KT B.den))=4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[Zm,map_pow,map_pow,Vj x (AWI (AXR en)),ucj];rfl
  have aux (x:L):=A4y x (J.map jK) (e.map jK)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df (2*ord x (ext (KT (A.WT B)))) (2*ord x (ext (KT B.den))) (by have:=gm x;clear * - this;omega) (by have:=em x;clear * - this;omega)
  have dz:=HUT A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  by_cases mz:m=0
  .have BqO (x:L) (gh:ord x (ext (KT (A.WT B)))=4) (eh:ord x (ext (KT B.den))=0)
       (div:ord x f%4=0):2<=ord x (Ou f/f):=by
    obtain ⟨pn,qn,WU,ofr,lr,_⟩:=utr f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have :=gm x;clear * - this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have :=em x;clear * - this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact ufC.M7f x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn WU wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gh:ord x (ext (KT (A.WT B)))=4) (eh:ord x (ext (KT B.den))=0)
     (zero:ord x f=0):2<=ord x (Ou f/f)/\ (4<=ord x (f+1) ->6<=ord x (Ou f/f)):=by
    refine ⟨BqO x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) (by rw[eh];norm_num) (by rw[gh];norm_num)).2 nn
    exact OC a0
   constructor
   .left
    apply ac.pf2wa dn
    have pt (x:L):=Owe (hp x) (uqy data input x (hp x)) (flat x)
    have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at KX
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,one_mul] at KX
    exact KX
   .intro jfee
    left
    apply ac.pf2fa dn jfee
    have pt (x:L):=Owc (hp x) (uqy data input x (hp x)) (flat x)
    have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at KX
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,one_mul] at KX
    exact KX
  have cp:=G3K A B 2 J e Jn lB Zm f fn mz S
   (((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
   ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ)<=
     4*(SV A B r 18-SV A B r 19)+LV (SV A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:ord x (ext (KT (A.WT B)))=0) (hu:ord x f%4=3):
      -1<=ord x m-|ord x f|:=by
   obtain ⟨pn,qn,WU,ofr,_⟩:=utr f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
   rw[ofr] at hu ⊢
   exact ufC.M78 x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn WU mz gj hu
  rcases IdO A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,Dgi,hua⟩
  ·
   constructor
   .right;left
    apply ac.pf2wb ym
    have pt (x:L):=Owf (hp x) (uqy data input x (hp x)) (BS3 data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at KX
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,one_mul] at KX
    exact KX
   .intro jfee
    right;left
    apply ac.pf2fb dn dz jfee
    have pt (x:L):=Owd (hp x) (uqy data input x (hp x)) (BS3 data input x) (tw4 x)
    have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at KX
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,one_mul] at KX
    exact KX
  ·
   constructor
   .right;right
    apply ac.pf2wc0 Dgi MO
    have pt (x:L):=Opw (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (C2i data input x) (DKN data input x)
    have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at KX
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,one_mul] at KX
    simp only [Finset.sum_sub_distrib]
    exact KX
   .intro jfee
    right;right
    constructor
    .apply ac.pf2fc0 dn ym jfee Dgi MO
     have pt (x:L):=Opv (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (C2i data input x) (DKN data input x)
     have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
     simp only[<-eq] at KX
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,one_mul] at KX
     simp only [Finset.sum_sub_distrib]
     exact KX
    apply ac.pf2fc78 dn ym jfee Dgi MO
    have pp78 (x:L):=C78x140.run (hp x) (uqy data input x (hp x)) (BS3 data input x) (C2i data input x) (DKN data input x) (hua x).1 (hua x).2.1 (hua x).2.2
    have Ab3:=Finset.sum_le_sum (s:=S) (fun x _=>pp78 x)
    simp only[<-eq] at Ab3
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at Ab3
    simp only [Finset.sum_sub_distrib]
    exact Ab3
 by_cases e0:120000<=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
 .have pt (x:L):=SGG (DKN data input x) (hp x)
  have K6:=Int.cast_le (R:=ℚ).mpr ht
  have K5:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at K6 K5
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at K6 K5
  apply ac.uAE6 Lg.1 dn K6 K5 MO
  have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
  simp only[<-eq] at KX
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
  simp only[Finset.sum_sub_distrib]
  exact KX
 have e0:((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=120000:=by omega
 have ImE:
     (59*((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=4194400+52*(B.den.natDegree:ℤ)/\
       239*((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=16777216+196*(B.den.natDegree:ℤ)/\
       48*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S<=2097152+8*B.den.natDegree+17*((ACN (C A.eta) B.num B.den).natDegree:ℤ)/\
       (63*((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ) \/
        128*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S<=
        4194304+65*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+12*(B.den.natDegree:ℤ))/\
       (301*((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ) \/
        2560*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S<=
        20971520+1923*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+52*(B.den.natDegree:ℤ))) \/
     (∀x:L,ord x (ext (KT (A.WT B)))=4->ord x (ext (A.AHp B))=1) \/
     240*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S<=2097152+130*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000<=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  .exact .inr (ucG.SNT A B J e Jn en lB Zm num S lo e0)
  rcases AaP with h|⟨h,w⟩|h|h
  .omega
  .omega
  .exact .inl h
  exact .inr (.inr h.2)
 rcases ImE with ⟨e0,EHV,jj,ApB,step⟩|ng|jj
 .have pt (x:L):=Ox3 (hp x) (uqy data input x (hp x))
  have K6:=Int.cast_le (R:=ℚ).mpr ht
  have K5:=Int.cast_le (R:=ℚ).mpr e0
  have L8:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at K6 K5 L8
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at K6 K5 L8
  have h76:=Int.cast_le (R:=ℚ).mpr EHV
  push_cast at h76
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at h76
  have qa:GT0 (SV A B r)
      (ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S):=by
   rcases ApB with ha | ha
   .left
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   .right
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  have qs:GT1 (SV A B r)
      (ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S):=by
   rcases step with hs | hs
   .left
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   .right
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  apply ac.uAE4 Lg.1 h76 dn K6 K5 L8 qa qs
  .have po (x:L):=SGE (hp x)
   have KX:=Finset.sum_le_sum (s:=S) (fun x _=>po x)
   simp only[<-eq] at KX
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
   exact KX
  .have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
   simp only[<-eq] at KX
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
   exact KX
  .have CjQ (x:L):=OoO (hp x) (uqy data input x (hp x)) (BS3 data input x)
   have KX:=Finset.sum_le_sum (s:=S) (fun x _=>CjQ x)
   simp only[<-eq] at KX
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
   simpa only [sub_eq_add_neg,neg_mul] using! KX
  have pp78 (x:L):=C78x132.run (hp x) (uqy data input x (hp x)) (BS3 data input x) (C2i data input x) (DKN data input x)
  have Ab3:=Finset.sum_le_sum (s:=S) (fun x _=>pp78 x)
  simp only[<-eq] at Ab3
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at Ab3
  exact Ab3
 .have pt (x:L):=SGF (ng x) (hp x)
  have K6:=Int.cast_le (R:=ℚ).mpr ht
  have K5:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at K6 K5
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at K6 K5
  apply ac.uAE5 Lg.1 dn K6 K5
  .have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
   simp only[<-eq] at KX
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
   exact KX
  have pp78 (x:L):=Ogp (ng x) (hp x)
  have Ab3:=Finset.sum_le_sum (s:=S) (fun x _=>pp78 x)
  simp only[<-eq] at Ab3
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at Ab3
  exact Ab3
 .have pt (x:L):=OoN (hp x) (uqy data input x (hp x)) (BS3 data input x) (DKN data input x) (C2i data input x)
  have K6:=Int.cast_le (R:=ℚ).mpr ht
  have K5:=Int.cast_le (R:=ℚ).mpr e0
  have L8:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at K6 K5 L8
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at K6 K5 L8
  apply ac.uAE3 (Lg.2 L8) dn K6 K5 L8 MO
  have KX:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
  simp only[<-eq] at KX
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
  simp only[Finset.sum_sub_distrib]
  simpa only [sub_eq_add_neg,neg_mul] using! KX
set_option maxHeartbeats 12000000 in
theorem O4k (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^3)) (Zm:B.den=e^(2^3))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0)):AZl (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (KT (D.gj 1)/KT LY)
 let AUl:=l*ext data.direction
 let Λ:=Ou AUl/AUl
 let χ:=Ou (ux6 A B)
 let AOG:=CLn A B ∪ AAa (Ou f/f) ∪ AAa Λ ∪ AAa l ∪ AAa χ
 have ac:=AG2 data input 3 J e Jn en lB Zm Aw0 AOG (by intro x hx;dsimp only[AOG];simp[hx])
 have fn:=Z5.nz df
 have dn:=CRU f fn df AOG (by intro x hx;dsimp only[AOG];simp[hx])
 have hp:=CWZ data input 3 0 (by decide) (.inr (by decide)) J e Jn en lB Zm f df hf
 have eq (x:L):let g:=ord x (ext (KT (A.WT B)));uf0 3 J x=g-g%16:=GTT 3 (by decide) J Jn lB x
 have lc:AAa l⊆AOG:=by dsimp only[AOG];intro x hx;simp[hx]
 have ByO:=ucP.udu
 have nn:LY≠0:=by intro z;rw[z,natDegree_zero] at ByO;omega
 have nz:=AXR input.bn
 have nn':=AXR nn
 have ql:((∑x∈AOG,ord x l:ℤ):ℚ)=SV A B r 9:=by
  rw[yA l AOG lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     AAJ,AAJ,ByO]
  rfl
 by_cases A0X:Ou AUl=0
 case neg=>
  have hΛ:=CRU AUl (Z5.nz A0X) A0X AOG (by dsimp only[AOG];intro x hx;simp[Λ,hx])
  change (∑ x∈AOG,ord x Λ)<=0 at hΛ
  have pt (x:L):
    let k:=ord x (ext A.AY2)
    let y:=ord x (ext (A.AHp B))
    let t:=2*ord x (ext (A.AZE B))+y
    let g:=ord x (ext (KT (A.WT B)))
    let w:=g-ord x (ext R)
    let i:=oM D x
    let v:=udQ D x
    let d:=ord x (Ou f/f)
    0<=159500*(i)-154033*(v)+45750*(k)+77950*(t)-32200*(y)-31350*(w)-45750*(g)+45750*(d)+4250*(g-g%16)+3600*(ord x Λ+ord x l)∧
    0<=29*i-27*v+9*k+13*t-6*y-5*w-9*g+9*d+(g-g%16)+(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.Kw x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.Kw input.ADn x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.AVK+2*N.ABa=2*N.Xq+N.RE:=by
    have h:N.AVK=2*N.Aiw+N.RE:=pr.Zd
    have d:N.Xq=N.Aiw+N.ABa:=pr.AmH
    omega
   have yu:N.AUI=0\/N.AUI=1:=pr.A1c
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=Jld data input x atx pr
   dsimp only
   rw[ai,av]
   have MO:=Mv9 data input x e Zm hf pr A0X N.middle le_rfl
   have res:=Rge ft pr.Avg pr.uiX t pr.A1b
     (show 0<=N.AUI by omega) (show N.AUI<=1 by omega) pr.A0I sp MO.1 MO.2
   have Gzl:=DKN data input x
   have Pq:=uqy data input x (hp x)
   have Q6:=BS3 data input x
   have HDd:=C2i data input x
   rw[ai] at Gzl
   rw[ai,av] at Pq
   rw[ai] at Q6
   rw[av] at HDd
   exact ⟨res,C78x145.run ft Pq Q6 HDd Gzl pr.uiX t pr.A1b
     (show 0<=N.AUI by omega) (show N.AUI<=1 by omega) pr.A0I sp MO.1 MO.2⟩
  have KX:=Finset.sum_le_sum (s:=AOG) (fun x _=>(pt x).1)
  have N4:=Finset.sum_le_sum (s:=AOG) (fun x _=>(pt x).2)
  simp only[<-eq] at KX N4
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX N4
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have np:=Int.cast_le (R:=ℚ).mpr N4
  have pp:=Int.cast_le (R:=ℚ).mpr KX
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd np
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  apply AZl.f3log73
  ·linarith only[ii,iv,ik,ir,ie,iw,ig,ic,np,pp,dd,ql,hh]
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,np,dd,ql,hh]
 by_cases bc:χ=0
 case neg=>
  apply AZl.f3flat73
  have hχ:((∑x∈AOG,ord x χ:ℤ):ℚ)<=SV A B r 16-
     (SV A B r 17-SV A B r 19)/2-1:=by
    rw[yA χ AOG (by dsimp only[AOG];intro x hx;simp[hx])]
    have bound:=ujh _ bc
    have nd:=AXR A.Ow.ASI
    have nc:A.BGx B≠0:=right_ne_zero_of_mul data.ASI
    have deg:2*Mb (ext (A.AZE B))=Mb A.P+Mb B.next:=
     (utx data input.bn input.qn input.q2 input.width).2.2.2.2
    rw[uec _ _ data.ASI,Ym.AZE,uc8 B.next_ne nc] at deg
    conv_rhs at bound=>
     rw[ux6,uec _ _ (div_ne_zero nd nc),ufz nd nc,AAJ]
    have AHl:=congrArg (fun i:ℤ=>(i:ℚ)) deg
    have AHT:=(Int.cast_le (R:=ℚ)).mpr bound
    push_cast at AHl AHT
    change (Mb (Ou (ux6 A B)):ℚ)<=(A.Ow.den.natDegree:ℤ)-
     ((Mb A.P:ℚ)-(Mb B.next:ℚ))/2-1
    push_cast
    linarith only[AHl,AHT]
  have pt (x:L):
    let k:=ord x (ext A.AY2)
    let y:=ord x (ext (A.AHp B))
    let t:=2*ord x (ext (A.AZE B))+y
    let g:=ord x (ext (KT (A.WT B)))
    let w:=g-ord x (ext R)
    let i:=oM D x
    let v:=udQ D x
    let d:=ord x (Ou f/f)
    0<=1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
   obtain ⟨kind,atx⟩:=ujT D input.Kw x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.Kw input.ADn x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.AVK+2*N.ABa=2*N.Xq+N.RE:=by
    have h:N.AVK=2*N.Aiw+N.RE:=pr.Zd
    have d:N.Xq=N.Aiw+N.ABa:=pr.AmH
    omega
   have yu:N.AUI=0\/N.AUI=1:=pr.A1c
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=Jld data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.Np-N.W4))%2=0:=by
    have vv:AUl≠0:=mul_ne_zero (AWI (div_ne_zero nz nn')) (AWI data.BDp)
    obtain ⟨y,hy⟩:=(uh9 AUl).mp A0X
    have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x AUl=N.middle+(N.W4-N.Np):=by
     unfold AUl
     rw[Tp x (AWI (div_ne_zero nz nn')) (AWI data.BDp),me,DAa data x m]
    rw[hy,Vj x ny,Nat.cast_ofNat] at mo
    omega
   have MO:=(Dtk data x J e lB Zm df hf pr A0X).2 bc
   have res:=Rgf ft pr.Avg pr.uiX t pr.A1b
     (show 0<=N.AUI by omega) (show N.AUI<=1 by omega) pr.A0I sp par MO
   rw[me]
   exact res
  have KX:=Finset.sum_le_sum (s:=AOG) (fun x _=>pt x)
  simp only[<-eq] at KX
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr KX
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hχ]
 apply AZl.f3zero73
 have pt (x:L):
   let k:=ord x (ext A.AY2)
   let y:=ord x (ext (A.AHp B))
   let t:=2*ord x (ext (A.AZE B))+y
   let g:=ord x (ext (KT (A.WT B)))
   let w:=g-ord x (ext R)
   let i:=oM D x
   let v:=udQ D x
   let d:=ord x (Ou f/f)
   0<=92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
  obtain ⟨kind,atx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.Kw input.ADn x atx
  obtain ⟨_,ai,av⟩:=atx.site_values
  let N:=data.pointNumbers x m
  have ft:=hp x
  rw[ai,av] at ft
  have t:N.AVK+2*N.ABa=2*N.Xq+N.RE:=by
   have h:N.AVK=2*N.Aiw+N.RE:=pr.Zd
   have d:N.Xq=N.Aiw+N.ABa:=pr.AmH
   omega
  have yu:N.AUI=0\/N.AUI=1:=pr.A1c
  have me:ord x l=N.middle:=u38 data input x m
  have sp:=Jld data input x atx pr
  dsimp only
  rw[ai,av]
  have par:(N.middle-(N.Np-N.W4))%2=0:=by
   have vv:AUl≠0:=mul_ne_zero (AWI (div_ne_zero nz nn')) (AWI data.BDp)
   obtain ⟨y,hy⟩:=(uh9 AUl).mp A0X
   have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
   have mo:ord x AUl=N.middle+(N.W4-N.Np):=by
    unfold AUl
    rw[Tp x (AWI (div_ne_zero nz nn')) (AWI data.BDp),me,DAa data x m]
   rw[hy,Vj x ny,Nat.cast_ofNat] at mo
   omega
  have MO:=(Dtk data x J e lB Zm df hf pr A0X).1 bc
  have res:=Rgd ft pr.Avg pr.uiX t pr.A1b
    (show 0<=N.AUI by omega) (show N.AUI<=1 by omega) pr.A0I sp par MO
  exact res
 have KX:=Finset.sum_le_sum (s:=AOG) (fun x _=>pt x)
 simp only[<-eq] at KX
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at KX
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr KX
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def L9:ueU:=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem N2 {j l:ℕ} (lj:l+3<=j) (mid:4<=l):
    L9.Afq 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have pr:=SFl node WW ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[ueU.value,L9,zero_mul,add_zero]
 linarith only[pr]
private theorem Vq {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:64*d<= -64) (high:LV x=1024) (MO:(jm:ℚ)<=1)
  (KX:169*(db:ℤ)+106*dp<=53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {O7:ℕ} {CHa:ℤ} (le:CHa<=(O7:ℤ))
  (better:166*(db:ℤ)+104*dp<=52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+CHa)
  (A8S:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*CHa)
  (AwT:14*(db:ℤ)+13*dp<=(3)*k+(10)*(2*t+y)+(2)*(g-w)+(-10)*g+(14)*i+(10)*(64*d)+(1)*CHa)
  (DnT:12149*(db:ℤ)+12146*dp<=(2135)*k+(10011)*(2*t+y)+(-9997)*y+(2132)*(g-w)+(-9997)*g+(10005)*i+(2)*v+(9999)*(64*d)+(10000)*jm+(1136)*CHa):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr DnT
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  have l75:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv AwR l75
  linarith only[cv,AwR,l75,ii,iv,ik,ir,ie,iw,ig,MO]
 refine ⟨?_,?_⟩
 .have K2:=Int.cast_le (R:=ℚ).mpr AwT
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  have Q8:=Int.cast_le (R:=ℚ).mpr le
  push_cast at K2 K3 Q8
  linear_combination K2+(3/2)*ik+(10)*ir -(8)*ig -(2)*iw+(14)*ii+(10)*K3+Q8
 refine ⟨⟨high,?_,?_⟩,?_⟩<;>(have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,MO,l]
 .have h:=Int.cast_le (R:=ℚ).mpr A8S
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,l]
private theorem LL {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:AAa (ext (KT v))⊆S):
   (∑ x∈S,ord x (ext (KT v)))=(v.natDegree:ℤ):=by
 have nz:KT v≠0:=fun he=>
  vn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
 rw[yA _ S hv,uec _ _ nz,AAJ]
theorem SRQ (data:A.AFC B r) (input:AaX A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (Aw0:(J*e).derivative≠0) (hj:9<=j)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^((2:ℕ)^6))
  (O1:LV (SV A B r)=1024):uoJ A B r:=by
 intro MG Qw tP tn cn pn AT3
 left
 let S:=((CLn A B ∪ AAa (ext (KT MG))) ∪
          AAa (ext (KT Qw))) ∪ AAa (Ou f/f)
 have ac:=AG2 data input j J e Jn en lB Zm Aw0 S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) S:ℤ):ℚ)<=1:=by
  rcases MwZ (B:=B) input j hj J e Jn en lB Zm S with ⟨_,hm⟩|⟨low,_⟩|up
  .exact hm
  .linarith only[O1,low]
  .linarith only[O1,up]
 have fn:f≠0:=by intro z;exact CW2 data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (Ou f/f))<= -1:=by
  rw[yA _ S Finset.subset_union_right]
  exact utG fn df
 have bound:64*(∑ x∈S,ord x (Ou f/f))<= -64:=OC dn
 have cs:=LL cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=LL pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have KX:=Finset.sum_le_sum (s:=S)
   (fun x _=>SRN data input MG Qw tP (AT3 data) j hj J e Jn en lB Zm f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at KX
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _=>SRO data input MG Qw tP (AT3 data) j hj J e Jn en lB Zm f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
  exact_mod_cast usT D MG Qw S
 have LC:=N2 (j:=j) (l:=6) hj (by decide)
 have DcE:=Finset.sum_le_sum (s:=S) (fun x _=>
   urc data input MG Qw tP (AT3 data) j 6 L9 2 LC (by decide) hj J e Jn en lB Zm f df hf x)
 simp only[ueU.vZ,ueU.value,L9,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at DcE
 have K9:=SPC (l:=6) hj rfl
 have K4:=Finset.sum_le_sum (s:=S) (fun x _=>
   urc data input MG Qw tP (AT3 data) j 6 ICK 1 K9 (by decide) hj J e Jn en lB Zm f df hf x)
 simp only[ueU.vZ,ueU.value,ICK,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at K4
 have SS:=Ok4 (l:=6) hj (by omega)
 have P6:=Finset.sum_le_sum (s:=S) (fun x _=>
   urc data input MG Qw tP (AT3 data) j 6 HWe 1136 SS (by decide) hj J e Jn en lB Zm f df hf x)
 simp only[ueU.vZ,ueU.value,HWe,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at P6
 exact Vq ac bound O1 mass KX le better DcE K4 P6
private def MM:ueU:=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem UR {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3):
    MM.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=MyD node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,MM,zero_mul,add_zero]
 have le:(if 0<g then e else 0)<=e:=by split<;>first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def MZ:ueU:=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem Us {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3):
    MZ.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SFi node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,MZ,zero_mul,add_zero]
 linarith only[p]
private def Md:ueU:=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem Uv {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=2):
    Md.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have p:=SFj node WW ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,Md,zero_mul,add_zero]
 linarith only[p]
private def Mo:ueU:=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem V1 {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=3):
    Mo.Afq 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have p:=SFk node WW ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,Mo,zero_mul,add_zero]
 linarith only[p]
private def Mc:ueU:=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem Ut {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3):
    Mc.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=MyD node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0<=g:=by
  rcases ft.cases with t|t
  .have:=t.1;omega
  .have:=t.1;omega
 have bound:32*(if 0<g then e else 0)<=g:=by
  have eu:=ft.st.eu
  clear * - gn gd eu
  split<;>omega
 simp only[ueU.value,Mc,zero_mul,add_zero]
 linarith only[p,bound]
private theorem Q7 {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -4) (lo:64<=LV x)
  (KX:76*(db:ℤ)+47*dp<=(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp<=31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
  (limit:1216*(db:ℤ)+752*dp<=384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
  {NB:ℤ} (ARd:(NB:ℚ)<=O7)
  (added:(11601*(db:ℤ)+7816*dp<=(3404)*k+(4412)*(2*t+y)+(-2458)*y+(-381)*(g-w)+(-4397)*g+(10005)*i+(-9382)*v+(4400)*d+1000*(NB+2*dp)/\ 192*(db:ℤ)+120*dp<=(60)*k+(60)*(2*t+y)+(-29)*y+(-12)*(g-w)+(-58)*g+(72)*i+(-240)*v+(60)*d/\ 10881*(db:ℤ)+6802*dp<=(3399)*k+(3403)*(2*t+y)+(-2230)*y+(-680)*(g-w)+(-3397)*g+(8746)*i+(-9999)*v+(3398)*d/\ 16*(db:ℤ)+10*dp<=(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*NB/\ 96*(db:ℤ)+60*dp<=30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d/\ 1272*(db:ℤ)+883*dp<=(363)*k+(520)*(2*t+y)+(-263)*y+(-26)*(g-w)+(-514)*g+(1002)*i+(-999)*v+(515)*d+(22)*(NB+2*dp)) \/d<= -8/\ 16*(db:ℤ)+13*dp<=(4)*k+(9)*(2*t+y)+(-7)*y+(1)*(g-w)+(-9)*g+(19)*i+(9)*d+(1)*NB/\ 69*(db:ℤ)+45*dp<=(21)*k+(24)*(2*t+y)+(-14)*y+(-3)*(g-w)+(-24)*g+(24)*i+(-49)*v+(24)*d+(1)*(NB+2*dp)/\ 8007*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(1)*y+(-500)*(g-w)+(-2499)*g+(3002)*i+(-9999)*v+(2500)*d/\ 7976*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-2654)*y+(-469)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d/\ 196044*(db:ℤ)+196041*dp<=(35516)*k+(160525)*(2*t+y)+(2700)*y+(35513)*(g-w)+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*d+(33334)*NB/\ 441*(db:ℤ)+285*dp<=135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*NB/\ 116577*(db:ℤ)+77514*dp<=(34946)*k+(42568)*(2*t+y)+(-23215)*y+(-4117)*(g-w)+(-42562)*g+(100002)*i+(-95795)*v+(42563)*d+(521)*(NB+2*dp))
  (AwT:41*(db:ℤ)+26*dp<=(13)*k+(13)*(2*t+y)+(15)*y+(-2)*(g-w)+(-13)*g+(28)*i+(-50)*v+(13)*d)
  (ext1:45*(db:ℤ)+28*dp<=(14)*k+(14)*(2*t+y)+(-15)*y+(-3)*(g-w)+(-13)*g+(17)*i+(-56)*v+(14)*d):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨?_,?_,?_⟩
 .have K2:=Int.cast_le (R:=ℚ).mpr AwT
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at K2 K3
  linear_combination K2+(13/2)*ik+(13)*ir+(15)*ie -(15)*ig+(2)*iw+(28)*ii -(50)*iv+(13)*K3
 .have K2:=Int.cast_le (R:=ℚ).mpr ext1
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at K2 K3
  linear_combination K2+(7)*ik+(14)*ir -(15)*ie -(16)*ig+(3)*iw+(17)*ii -(56)*iv+(14)*K3
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .rcases added with ⟨Eqt,EqA,Cp8,sa,added,l76⟩|⟨dn8,nx,FlW,C6S,DEd,D09,added,m76⟩
  .left
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr Eqt
    have AwR:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr EqA
    have AwR:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr Cp8
    have AwR:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have K2:=Int.cast_le (R:=ℚ).mpr sa
    have K3:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at K2 K3
    linear_combination K2+(5/2)*ik+(5)*ir -(6)*ie -(6)*ig+iw+(14)*ii -(2)*iv+(5)*K3+ARd
   refine ⟨?_,?_⟩
   .have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr l76
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn]
  .right
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr nx
    have AwR:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr FlW
    have AwR:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr C6S
    have AwR:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr DEd
    have AwR:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr D09
    have AwR:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv AwR
    linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
   refine ⟨?_,?_⟩
   .have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr m76
   have dn:=Int.cast_le (R:=ℚ).mpr dn8
   push_cast at h dn
   linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn]
private def MN:ueU:=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem TR {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4):
    MN.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGH node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,MN,zero_mul,add_zero]
 linarith only[p]
private def MP:ueU:=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem TT {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4):
    MP.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGI node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,MP,zero_mul,add_zero]
 linarith only[p]
private def MT:ueU:=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem Td {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4):
    MT.Afq 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have p:=SGJ node WW ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,MT,zero_mul,add_zero]
 linarith only[p]
private theorem TH {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -16) (lo:256<=LV x) (MO:2*(jm:ℚ)<=LV x+44)
  (KX:83*(db:ℤ)+52*dp<=(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp<=57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
  {NB:ℤ} (ARd:(NB:ℚ)<=O7)
  (added:62*(db:ℤ)+40*dp<=19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*NB)
  (AwT:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(58)*i+(13)*d+(2)*NB)
  (nx:11*(db:ℤ)+11*dp<=(2)*k+(9)*(2*t+y)+(9)*y+(2)*(g-w)+(-9)*g+(9)*d+(1)*NB)
  (FlX:61*(db:ℤ)+44*dp<=(17)*k+(27)*(2*t+y)+(-8)*y+(-27)*g+(75)*i+(-9)*v+(27)*d+(14)*jm+(2)*NB)
  (D1A:5441*(db:ℤ)+5438*dp<=(955)*k+(4483)*(2*t+y)+(-4574)*y+(952)*(g-w)+(-4469)*g+(10005)*i+(-6748)*v+(4471)*d+(10000)*jm+(909)*NB):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr nx
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd,MO]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr FlX
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd,MO]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr D1A
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd,MO]
 refine ⟨?_,?_⟩
 .have K2:=Int.cast_le (R:=ℚ).mpr AwT
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at K2 K3
  linear_combination K2+(3/2)*ik+(13)*ir -(10)*ig -(3)*iw+(58)*ii+(13)*K3+(2)*ARd
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
private def M5:ueU:=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem UD {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5):
    M5.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SFe node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,M5,zero_mul,add_zero]
 linarith only[p]
private def M8:ueU:=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem UE {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5):
    M8.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SFf node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,M8,zero_mul,add_zero]
 linarith only[p]
private def M9:ueU:=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem UN {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5):
    M9.Afq 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have p:=SFg node WW ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,M9,zero_mul,add_zero]
 linarith only[p]
private theorem U7 {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -32) (lo:512<=LV x) (MO:3*(jm:ℚ)<=LV x)
  (KX:67*(db:ℤ)+42*dp<=(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp<=83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
  {NB:ℤ} (ARd:(NB:ℚ)<=O7)
  (added:39*(db:ℤ)+39*dp<=7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*NB)
  (DnQ:7988*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6332)*i+(-9999)*v+(2500)*d+(7019)*jm)
  (DnR:7988*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7019)*jm):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr DnQ
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,MO]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr DnR
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,MO]
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
private def Ls:ueU:=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem U1 {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6):
    Ls.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGN node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Ls,zero_mul,add_zero]
 linarith only[p]
private def Lw:ueU:=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem U4 {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6):
    Lw.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGO node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Lw,zero_mul,add_zero]
 linarith only[p]
private def Lx:ueU:=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem U6 {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6):
    Lx.Afq 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have p:=SGP node WW ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,Lx,zero_mul,add_zero]
 linarith only[p]
private theorem Tu {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -64) (lo:2048<=LV x) (MO:4*(jm:ℚ)<=LV x)
  (KX:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp<=461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
  {NB:ℤ} (ARd:(NB:ℚ)<=O7)
  (added:78*(db:ℤ)+53*dp<=23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*NB)
  (AwT:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(13)*i+(-14)*v+(13)*d+(5)*jm+(4)*NB)
  (CxL:7978*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-472)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7029)*jm)
  (EWP:38*(db:ℤ)+24*dp<=(12)*k+(12)*(2*t+y)+(-24)*y+(-2)*(g-w)+(-12)*g+(14)*i+(-40)*v+(12)*d+(33)*jm)
  (DPe:12138*(db:ℤ)+12137*dp<=(2133)*k+(10004)*(2*t+y)+(-9999)*y+(2132)*(g-w)+(-9999)*g+(10002)*i+(-9999)*v+(10000)*d+(10001)*jm+(1135)*NB):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr CxL
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,MO]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr EWP
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd,MO]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr DPe
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd,MO]
 refine ⟨?_,?_⟩
 .have K2:=Int.cast_le (R:=ℚ).mpr AwT
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at K2 K3
  linear_combination K2+(3/2)*ik+(13)*ir -(10)*ig -(3)*iw+(13)*ii -(14)*iv+(13)*K3+(5/4)*MO+(4)*ARd
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ARd,ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
private def Mp:ueU:=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem V3 {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7):
    Mp.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SFm node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Mp,zero_mul,add_zero]
 linarith only[p]
private def Mr:ueU:=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem Ve {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7):
    Mr.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SFn node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Mr,zero_mul,add_zero]
 linarith only[p]
private def Mx:ueU:=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem Vn {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7):
    Mx.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGT node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Mx,zero_mul,add_zero]
 linarith only[p]
private theorem V2 {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -128) (lo:2048<=LV x) (MO:(jm:ℚ)<=1)
  (KX:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp<=13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
  (added:22322*(db:ℤ)+14000*dp<=7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
  {CHa:ℤ} (le:(CHa:ℚ)<=O7) (A8S:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*CHa)
  (q76:126*(db:ℤ)+125*dp<=(21)*k+(104)*(2*t+y)+(-99)*y+(20)*(g-w)+(-99)*g+(102)*i+(-99)*v+(100)*d+(100)*jm+(11)*(CHa+2*dp)):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr q76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le,MO]
 .have h:=Int.cast_le (R:=ℚ).mpr A8S
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private def Ln:ueU:=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem Tf {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l):
    Ln.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGK node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Ln,zero_mul,add_zero]
 linarith only[p]
private def Lo:ueU:=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem To {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l):
    Lo.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGL node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Lo,zero_mul,add_zero]
 linarith only[p]
private def Lq:ueU:=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem Tq {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l):
    Lq.AJK j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW
 have p:=SGM node WW ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Lq,zero_mul,add_zero]
 linarith only[p]
private theorem Te {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -16) (lo:4096<=LV x)
  (KX:35*(db:ℤ)+22*dp<=(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp<=11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
  (added:484*(db:ℤ)+304*dp<=152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
  {CHa:ℤ} (le:(CHa:ℚ)<=O7) (A8S:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*CHa)
  (AwT:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-7)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (ext1:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (nx:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(-2)*v+(13)*d+(1)*CHa)
  (FlY:76*(db:ℤ)+53*dp<=(22)*k+(31)*(2*t+y)+(-45)*y+(-1)*(g-w)+(-31)*g+(65)*i+(-60)*v+(31)*d+(2)*CHa)
  (DPd:7948*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2499)*g+(2943)*i+(-9999)*v+(2500)*d)
  (DnS:7948*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2500)*g+(6551)*i+(-9999)*v+(2500)*d)
  (lG:4232*(db:ℤ)+4231*dp<=(762)*k+(3469)*(2*t+y)+(-4224)*y+(761)*(g-w)+(-3464)*g+(10002)*i+(-3459)*v+(3464)*d+(652)*(CHa+2*dp)):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr nx
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,le]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr FlY
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,le]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr DPd
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr DnS
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_,?_⟩
 .have K2:=Int.cast_le (R:=ℚ).mpr AwT
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at K2 K3
  linear_combination K2+(7/2)*ik+(7)*ir -(7)*ie -(8)*ig+iw+(8)*ii -(28)*iv+(7)*K3
 .have K2:=Int.cast_le (R:=ℚ).mpr ext1
  have K3:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at K2 K3
  linear_combination K2+(7/2)*ik+(7)*ir -(6)*ie -(8)*ig+iw+(8)*ii -(28)*iv+(7)*K3
 refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr lG
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
 .have h:=Int.cast_le (R:=ℚ).mpr A8S
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private theorem Vv {O7:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:AZi x z i b v k t y w g a z0 c)
  (dn:d<= -2) (lo:32<=LV x)
  {NB:ℤ} (ARd:(NB:ℚ)<=O7)
  (FEp:144*(db:ℤ)+90*dp<=(45)*k+(45)*(2*t+y)+(-36)*y+(-9)*(g-w)+(-45)*g+(119)*i+(-125)*v+(45)*d)
  (FEq:27*(db:ℤ)+18*dp<=(8)*k+(10)*(2*t+y)+(-5)*y+(-1)*(g-w)+(-10)*g+(18)*i+(-14)*v+(10)*d+(1)*(NB+2*dp))
  (Fm5:15061*(db:ℤ)+10686*dp<=(4245)*k+(6441)*(2*t+y)+(-3179)*y+(-130)*(g-w)+(-6426)*g+(10005)*i+(2)*v+(6429)*d+1094*(NB+2*dp))
  (plain:0<=7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
  (KX:64*(db:ℤ)+40*dp<=20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d)
  (variation:0<=39*k+39*(2*t+y)-77*y-7*(g-w)-36*g+100*i-100*v+39*d+65*b):
  uwU x z db dp dt O7:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr FEp
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr FEq
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr Fm5
  have AwR:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv AwR
  linarith only[cv,AwR,ii,iv,ik,ir,ie,iw,ig,ARd]
 refine ⟨lo,?_,?_,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr KX
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr variation
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
theorem O4l (data:A.AFC B r) (input:AaX A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (Aw0:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^l)):AZl (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ) \/uoJ A B r:=by
 have fn:f≠0:=by intro z;exact CW2 data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=CWZ data input j l (by omega) (.inl lj) J e Jn en lB Zm f df hf
 by_cases h:l=1
 .right
  intro MG Qw tP tn cn pn AT3
  left
  let S:=((CLn A B ∪ AAa (ext (KT MG))) ∪
           AAa (ext (KT Qw))) ∪ AAa (Ou f/f)
  have ac:=AG2 data input j J e Jn en lB Zm Aw0 S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=LL cn S (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=LL pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32<=LV (SV A B r):=by
   have le:=ICW (B:=B) input j J e lB Zm (r:=r)
   have pw:(2:ℚ)^4<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (Ou f/f))<= -2:=by
   have Pe:(∑ x∈S,ord x (Ou f/f))<= -1:=by
    rw[yA _ S Finset.subset_union_right]
    exact utG fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>SFh (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at plain
  have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l ICy (ST5 lj h) hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,ICy,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
  have RK:=OI1 (l:=l) lj (by omega)
  have N7:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l FCz 0 RK hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,FCz,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at N7
  have Rh:=OI5 (l:=l) lj (by omega)
  have Nn:=Finset.sum_le_sum (s:=S) (fun x _=>
    FLx data input MG Qw tP (AT3 data) j l FC3 1 Rh hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,FC3,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Nn
  have Su:=Ok9 (l:=l) lj (by omega)
  have PR:=Finset.sum_le_sum (s:=S) (fun x _=>
    FLx data input MG Qw tP (AT3 data) j l HWj 1094 Su hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HWj,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at PR
  have QL:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
   exact_mod_cast usT D MG Qw S
  have variation:=Finset.sum_le_sum (s:=S) (fun x _=>
   ONN (hp x) lj h (u26 data input x) (Dti data input x))
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at variation
  exact Vv ac bound small QL N7 Nn PR plain RA variation
 right
 by_cases A3R:l=6/\ LV (SV A B r)=1024
 .obtain ⟨rfl,O1⟩:=A3R
  exact SRQ data input j J e Jn en lB Zm Aw0 lj f df hf O1
 intro MG Qw tP tn cn pn AT3
 left
 let S:=((CLn A B ∪ AAa (ext (KT MG))) ∪
          AAa (ext (KT Qw))) ∪ AAa (Ou f/f)
 have ac:=AG2 data input j J e Jn en lB Zm Aw0 S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=LL cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=LL pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w<=(2:ℤ)^l):
   (2:ℤ)^l*(∑ x∈S,ord x (Ou f/f))<= -w:=by
  have Pe:(∑ x∈S,ord x (Ou f/f))<= -1:=by
   rw[yA _ S Finset.subset_union_right]
   exact utG fn df
  have u:=mul_le_mul_of_nonneg_left Pe (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2<=l:=by omega
 have h2:(2:ℤ)^2<=2^l:=pow_le_pow_right₀ (by decide) two
 have small:64<=LV (SV A B r):=by
  have le:=ICW (B:=B) input j J e lB Zm (r:=r)
  have pw:(2:ℚ)^5<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l<=3
 .have gd:=UR lj two hs
  have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l MM gd hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,MM,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
  have Kj:=Us lj two hs
  have uju:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l MZ Kj hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,MZ,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at uju
  have LC:=Ut lj two hs
  have N1:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Mc LC hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Mc,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at N1
  have L5:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
   exact_mod_cast usT D MG Qw S
  rcases (show l=2 \/l=3 by omega) with atS|atS
  .have K7:=Uv lj two atS
   have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l Md 0 K7 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,Md,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
   have K9:=MrG (l:=l) lj (by omega)
   have K4:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l F9P 0 K9 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,F9P,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at K4
   have LP:=MrH (l:=l) lj (by omega)
   have L6:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l F9y 0 LP hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,F9y,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at L6
   have Sz:=SPD (l:=l) lj atS
   have Pn:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l ICL 1 Sz hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,ICL,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Pn
   have Qn:=OIz (l:=l) lj (by omega)
   have N5:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l FCx 0 Qn hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,FCx,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at N5
   have T2:=OrV (l:=l) lj (by omega)
   have Po:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l HZU 0 T2 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HZU,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Po
   have SW:=Ok5 (l:=l) lj (by omega)
   have P7:=Finset.sum_le_sum (s:=S) (fun x _=>
     FLx data input MG Qw tP (AT3 data) j l HWf 1000 SW hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HWf,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at P7
   have T4:=OrU (l:=l) lj atS
   have Q0:=Finset.sum_le_sum (s:=S) (fun x _=>
     FLx data input MG Qw tP (AT3 data) j l HZT 22 T4 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HZT,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Q0
   exact Q7 ac (bound 4 h2) small RA uju N1 L5 (Or.inl ⟨P7,N5,Po,Pn,BTj,Q0⟩) K4 L6
  have K7:=V1 lj two atS
  have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l Mo 4 K7 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Mo,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
  have K9:=MrG (l:=l) lj (by omega)
  have K4:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l F9P 0 K9 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,F9P,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at K4
  have LP:=MrH (l:=l) lj (by omega)
  have L6:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l F9y 0 LP hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,F9y,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at L6
  have Rt:=Okx (l:=l) lj (by omega)
  have Nr:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l HWX 0 Rt hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HWX,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Nr
  have Rv:=Oky (l:=l) lj (by omega)
  have Nt:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l HWY 0 Rv hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HWY,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Nt
  have Sm:=Ok6 (l:=l) lj (by omega)
  have P8:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l HWg 33334 Sm hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HWg,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at P8
  have LR:=OoE (l:=l) lj atS
  have L7:=Finset.sum_le_sum (s:=S) (fun x _=>
    IdQ data input MG Qw tP (AT3 data) j l HXG 1 LR hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HXG,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at L7
  have Rd:=OI2 (l:=l) lj atS
  have N8:=Finset.sum_le_sum (s:=S) (fun x _=>
    Os9 data input MG Qw tP (AT3 data) j l FC0 1 Rd hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,FC0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at N8
  have T7:=OrW (l:=l) lj atS
  have Q1:=Finset.sum_le_sum (s:=S) (fun x _=>
    FLx data input MG Qw tP (AT3 data) j l HZV 521 T7 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HZV,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Q1
  exact Q7 ac (bound 4 h2) small RA uju N1 L5 (Or.inr ⟨bound 8 (by rw[atS];decide),L7,N8,Nr,Nt,P8,BTj,Q1⟩) K4 L6
 have BN9:4<=l:=by omega
 have h4:(2:ℤ)^4<=2^l:=pow_le_pow_right₀ (by decide) BN9
 have Yw (h:4096<=LV (SV A B r)):uwU (SV A B r)
    ((uby.Px (D.gj 2)).natDegree:ℚ)
    MG.natDegree Qw.natDegree tP.natDegree (ujD D MG Qw):=by
  have gd:=Tf lj two BN9
  have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Ln gd hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Ln,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
  have Kj:=To lj two BN9
  have uju:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Lo Kj hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Lo,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at uju
  have K7:=Tq lj two BN9
  have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Lq K7 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Lq,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
  have N0:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
   exact_mod_cast usT D MG Qw S
  have LC:=N2 (j:=j) (l:=l) lj BN9
  have DcE:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l L9 2 LC hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,L9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at DcE
  have K9:=SPG (l:=l) lj BN9
  have K4:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l ICO 0 K9 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,ICO,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at K4
  have LP:=SPH (l:=l) lj BN9
  have L6:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l ICP 0 LP hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,ICP,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at L6
  have LR:=OoG (l:=l) lj (by omega)
  have L7:=Finset.sum_le_sum (s:=S) (fun x _=>
    IdQ data input MG Qw tP (AT3 data) j l HXI 1 LR hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HXI,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at L7
  have Rf:=OI4 (l:=l) lj (by omega)
  have NL:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l FC2 2 Rf hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,FC2,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at NL
  have SE:=Ok2 (l:=l) lj (by omega)
  have On:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l HWc 0 SE hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HWc,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at On
  have SF:=Ok3 (l:=l) lj (by omega)
  have P5:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l HWd 0 SF hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HWd,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at P5
  have T9:=OrY (l:=l) lj BN9
  have Q4:=Finset.sum_le_sum (s:=S) (fun x _=>
    FLx data input MG Qw tP (AT3 data) j l HZX 652 T9 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HZX,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Q4
  exact Te ac (bound 16 h4) h RA uju BTj N0 DcE K4 L6 L7 NL On P5 Q4
 by_cases at4:l=4
 .rcases Rr0 (B:=B) input j (by omega) J e Jn en lB Zm S with ⟨lo,hi,mass⟩|up
  .have gd:=TR lj two at4
   have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
     utD data input MG Qw tP (AT3 data) j l MN gd hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,MN,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
   have Kj:=TT lj two at4
   have uju:=Finset.sum_le_sum (s:=S) (fun x _=>
     utD data input MG Qw tP (AT3 data) j l MP Kj hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,MP,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at uju
   have L5:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
    exact_mod_cast usT D MG Qw S
   have K7:=Td lj two at4
   have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l MT 1 K7 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,MT,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
   have K9:=SPE lj at4
   have K4:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l ICM 2 K9 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,ICM,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at K4
   have LR:=OoF (l:=l) lj (by omega)
   have L7:=Finset.sum_le_sum (s:=S) (fun x _=>
     IdQ data input MG Qw tP (AT3 data) j l HXH 1 LR hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HXH,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at L7
   have Re:=OI3 (l:=l) lj (by omega)
   have N9:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l FC1 2 Re hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,FC1,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at N9
   have Sn:=Ok7 (l:=l) lj (by omega)
   have P9:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l HWh 909 Sn hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HWh,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at P9
   exact TH ac (bound 16 h4) lo mass RA uju L5 BTj K4 L7 N9 P9
  exact Yw up
 have h5:(2:ℤ)^5<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 .rcases Rr1 (B:=B) input j (by omega) J e Jn en lB Zm S with ⟨lo,hi,mass⟩|up
  .have gd:=UD lj two at5
   have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
     utD data input MG Qw tP (AT3 data) j l M5 gd hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,M5,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
   have Kj:=UE lj two at5
   have uju:=Finset.sum_le_sum (s:=S) (fun x _=>
     utD data input MG Qw tP (AT3 data) j l M8 Kj hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,M8,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at uju
   have L5:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
    exact_mod_cast usT D MG Qw S
   have K7:=UN lj two at5
   have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l M9 5 K7 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,M9,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
   have S0:=Okz (l:=l) lj (by omega)
   have Nz:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l HWZ 0 S0 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HWZ,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Nz
   have S3:=Ok0 (l:=l) lj (by omega)
   have O0:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l HWa 0 S3 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HWa,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at O0
   exact U7 ac (bound 32 h5) lo mass RA uju L5 BTj Nz O0
  exact Yw up
 have h6:(2:ℤ)^6<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 .rcases MwZ (B:=B) input j (by omega) J e Jn en lB Zm S with ⟨O1,hm⟩|⟨lo,hi,mass⟩|up
  .exact (A3R ⟨at6,O1⟩).elim
  .have gd:=U1 lj two at6
   have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
     utD data input MG Qw tP (AT3 data) j l Ls gd hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,Ls,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
   have Kj:=U4 lj two at6
   have uju:=Finset.sum_le_sum (s:=S) (fun x _=>
     utD data input MG Qw tP (AT3 data) j l Lw Kj hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,Lw,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at uju
   have L5:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
    exact_mod_cast usT D MG Qw S
   have K7:=U6 lj two at6
   have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l Lx 1 K7 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,Lx,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
   have K9:=SPF lj at6
   have K4:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l ICN 4 K9 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,ICN,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at K4
   have S5:=Ok1 (l:=l) lj (by omega)
   have O2:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l HWb 0 S5 hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HWb,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at O2
   have Qv:=OI0 (l:=l) lj (by omega)
   have N6:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l FCy 0 Qv hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,FCy,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at N6
   have Sq:=Ok8 (l:=l) lj (by omega)
   have PL:=Finset.sum_le_sum (s:=S) (fun x _=>
     urc data input MG Qw tP (AT3 data) j l HWi 1135 Sq hl lj J e Jn en lB Zm f df hf x)
   simp only[ueU.vZ,ueU.value,HWi,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at PL
   exact Tu ac (bound 64 h6) lo mass RA uju L5 BTj K4 O2 N6 PL
  exact Yw up
 have h7:(2:ℤ)^7<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases Rrx (B:=B) input j (by omega) J e Jn en lB Zm S with ⟨lo,mass⟩|up
 .have at7:l=7:=by
   have le:=ICW (B:=B) input j J e lB Zm (r:=r)
   by_contra h
   have pw:(2:ℚ)^11<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=V3 lj two at7
  have RA:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Mp gd hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Mp,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at RA
  have Kj:=Ve lj two at7
  have uju:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Mr Kj hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Mr,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at uju
  have K7:=Vn lj two at7
  have BTj:=Finset.sum_le_sum (s:=S) (fun x _=>
    utD data input MG Qw tP (AT3 data) j l Mx K7 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,Mx,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at BTj
  have N0:((∑x∈S,(uhB D MG Qw x:ℤ):ℤ):ℚ)<=(ujD D MG Qw:ℚ):=by
   exact_mod_cast usT D MG Qw S
  have LC:=N2 (j:=j) (l:=l) lj (by omega)
  have DcE:=Finset.sum_le_sum (s:=S) (fun x _=>
    urc data input MG Qw tP (AT3 data) j l L9 2 LC hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,L9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at DcE
  have T8:=OrX (l:=l) lj at7
  have Q3:=Finset.sum_le_sum (s:=S) (fun x _=>
    FLx data input MG Qw tP (AT3 data) j l HZW 11 T8 hl lj J e Jn en lB Zm f df hf x)
  simp only[ueU.vZ,ueU.value,HZW,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,cs,ps] at Q3
  exact V2 ac (bound 128 h7) lo.ge mass RA uju BTj N0 DcE Q3
 exact Yw up
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
