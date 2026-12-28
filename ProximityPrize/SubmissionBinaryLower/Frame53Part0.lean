import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
noncomputable section
private abbrev _k:=FQ.E.k
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
private abbrev _n:=FQ.E.neg
private abbrev _l:=FQ.R.le
private abbrev _c:=FQ.C.mk
private abbrev v0:=FQ.E.v 0
private abbrev v1:=FQ.E.v 1
private abbrev v2:=FQ.E.v 2
private abbrev v3:=FQ.E.v 3
private abbrev v4:=FQ.E.v 4
private abbrev v5:=FQ.E.v 5
private abbrev v6:=FQ.E.v 6
private abbrev v7:=FQ.E.v 7
private abbrev v8:=FQ.E.v 8
private abbrev v9:=FQ.E.v 9
private abbrev v10:=FQ.E.v 10
private abbrev v11:=FQ.E.v 11
private abbrev v12:=FQ.E.v 12
private abbrev v13:=FQ.E.v 13
private abbrev v14:=FQ.E.v 14
private abbrev v15:=FQ.E.v 15
private abbrev v16:=FQ.E.v 16
private abbrev v17:=FQ.E.v 17
private abbrev v18:=FQ.E.v 18
private abbrev v19:=FQ.E.v 19
local infixl:65 " ~ " => _a
private def qaa:=_l (_k 0) (_n v7~v15)
private def qab:FQ.R:=_l (_k 0) (_s (_k 1) v15)
private def qac:FQ.R:=_l (_k 0) v11
private def qad:=_l (_k 0) (_s (_k 1~_m 2 v4) v5)
private def qae:=_l (_k 0) (_s (_n v3) (_m 2 v4)~_m 3 v5~v7)
private def qaf:FQ.R:=_l (_k 0) v16
private def qag:=_l (_k 0) (_s (v0~_m 2 v7) v16)
private def qah:=_l (_k 0) (_s (_n v0~_m 2 v3) (_m 4 v11)~_m 2 v19)
private def qai:FQ.R:=_l (_k 0) (_s (_k (-2)) v19)
private def qaj:FQ.R:=_l (_k 0) (_s (_k (-1)) v4)
private def qak:=_l (_s (_s (_s (_s (_s (_m 8 v0) v1) (_m 4 v2)~_m 4 v3~_m 4 v4) (_m 3 v5)) (_m 2 v6)~_m 26 v7) (_m 8 v8)~_m 2 v9~_m 2 v10~_m 2 v13) (_k (-1))
private def qal:FQ.R:=_l (_k 0) v9
private def qam:=_l (_k 0) (_s (_n v1~_m 2 v2) v5)
private def qan:=_l (_k 0) (_m 2 v3~_m 2 v7~_m 4 v10~v16)
private def qao:=_l (_k 0) (_s (_s (v1~_m 2 v3) v5) (_m 2 v9)~_m 2 v18)
private def qap:=_l (_k 0) (_s (_s (_k 4) v10) v12~v13)
private def qaq:FQ.R:=_l (_k 0) (_n v8)
private def qar:FQ.R:=_l (_k 0) (_n v2)
private def qas:=_l (_k 0) (_s (_k (-8)~_m 2 v12) v13)
private def qat:FQ.R:=_l (_k 0) (_s (_k (-1)) v18)
private def qau:FQ.R:=_l (_k 0) v4
private def qav:FQ.R:=_l (_k 0) (_s (_k (-2)) v0)
private def qaw:FQ.R:=_l (_k 0) (_s (_n v0) (_m 2 v6))
private def qax:FQ.R:=_l (_k 0) (_n v3)
private def qay:FQ.R:=_l (_k 0) (_s v7 v8)
private def qaz:=_l (_k 0) (_k (-2)~v3)
private def qaA:=_l (_k 0) (_s (_k (-4)~_m 2 v10) v19)
private def qaB:FQ.R:=_l (_k 0) (_s (_s (_k 1) v7) v11)
private def qaC:=_l (_k 0) (_s (_k 1~_m 4 v10) v15~v17)
private def qaD:=_l (_k 0) (_s (_s v0 (_m 2 v3)~_m 4 v11) (_m 2 v19))
private def qaE:=_l (_k 0) (_s (v3~_m 3 v7) v17)
private def qaF:=_l (_k 0) (_m (-2) v10~v19)
private def qaG:=_l (_k 0) (_s (_s (_m 4 v7) v15~_m 4 v16) v17)
private def qaH:=_l (_k 0) (_s (_s (_m 2 v3~_m 2 v4) (_m 3 v5)~_m 2 v7~_m 2 v16) v17)
private def qaI:=_l (_k 0) (_k 1~v0)
private def qaJ:FQ.R:=_l (_k 0) (_s v3 v6)
private def qaK:FQ.R:=_l (_k 0) v10
private def qaL:FQ.R:=_l (_k 0) v0
private def qaM:FQ.R:=_l (_k 0) v7
private def qaN:FQ.R:=_l (_k 0) (_s (_k 1) v6)
private def qaO:=_l (_k 0) (_s (_n v4~v5) v6~v7)
private def qaP:=_l (_k 0) (_k (-4)~v0~_m 2 v6)
private def qaQ:FQ.R:=_l (_k 0) (_s v0 (_m 2 v6))
private def qaR:=_l (_k 0) (_s (_k (-4)) v0~_m 2 v6)
private def qaS:=_l (_k 0) (_s (_s (_n v1) (_m 2 v3)~v5~_m 2 v9) (_m 2 v18))
private def qaT:FQ.R:=_l (_k 0) v18
private def qaU:=_l (_k 0) (_s (_k (-1)~v2) (_m 2 v12))
private def qaV:=_l (_k 0) (_s (_s (_s (_k (-12)) (_m 12 v2)~_m 4 v4) (_m 8 v10)) (_m 2 v18))
private def qaW:=_l (_k 0) (_s v1 (_m 2 v2)~v5)
private def qaX:FQ.R:=_l (_k 0) (_s (_s (_n v2) v9) v10)
private def qaY:=_l (_k 0) (_s (_m (-4) v2) (_m 4 v9)~v17)
private def qaZ:=_l (_k 0) (_s (_k 8~_m 12 v2) (_m 4 v4)~_m 8 v10~_m 2 v18)
private def qa0:FQ.R:=_l (_k 0) (_s (_n v0) (_m 2 v12))
private def qa1:=_l (_k 0) (_n v2~_m 2 v12)
private def qa2:FQ.R:=_l (_k 0) (_s (_k 1) v12)
private def qa3:=_l (_k 0) (_k (-2)~v0~_m 2 v12)
private def qa4:=_l (_k 0) (_k (-2)~v12)
private def qa5:FQ.R:=_l (_k 0) v14
private def qa6:=_l (_k 0) (v0~_m 3 v7~v12)
private def qa7:FQ.R:=_l (_k 0) (_s (_s (_n v2) v12) v14)
private def qa8:=_l (_k 0) (_s (_s (_s (_s (_s (_m 10 v0) (_m 2 v1)) (_m 7 v2)~_m 3 v3~_m 5 v4) (_m 3 v5)) (_m 2 v6)~_m 33 v7) (_m 4 v8)~_m 2 v9~v10~_m 2 v11~v13)
private def qa9:=_l (_k 0) (_s (_k (-4)) (_m 2 v10)~v18)
private def qba:FQ.R:=_l (_k 0) (_s (_m 2 v10) v18)
private def qbb:=_l (_k 0) (v3~v7~_m 2 v10~v16)
private def qbc:=_l (_k 0) (_k (-1)~v2)
private def qbd:FQ.R:=_l (_k 0) (_n v6)
private def qbe:=_l (_k 0) (v0~_m 2 v7)
private def qbf:FQ.R:=_l (_k 0) (_n v15)
private def qbg:=_l (_k 0) (_k (-1)~v6)
private def qbh:FQ.R:=_l (_k 0) (_s (_m 2 v4) v5)
private def qbi:=_l (_k 0) (_s (_s (_k (-4)~_m 2 v0) (_m 4 v4)) (_m 8 v10)~_m 2 v18)
private def qbj:=_l (_k 0) (_s (_k (-1)) (_m 2 v4)~v5)
private def qbk:=_l (_k 0) (_s (_m (-2) v0~_m 4 v4~_m 8 v10) (_m 2 v18))
private def qbl:=_l (_k 0) (_m (-2) v4~v5)
private def qbm:=_l (_k 0) (_n v1~_m 2 v7)
private def qbn:FQ.R:=_l (_k 0) v6
private def qbo:=_l (_k 0) (_s (_s (_s (_m 17 v0) (_m 22 v2)~_m 5 v3~_m 6 v4) (_m 5 v6)~_m 58 v7) (_m 8 v8)~v9~_m 2 v10~_m 5 v11)
private def qbp:FQ.R:=_l (_k 0) (_n v5)
private def qbq:=_l (_k 0) (_k (-1)~v8)
private def qbr:FQ.R:=_l (_k 0) (_s (_n v0) (_m 2 v3))
private def qbs:=_l (_k 0) (_k (-4)~v0~_m 2 v3)
private def qbt:FQ.R:=_l (_k 0) (_n v16)
private def qbu:=_l (_k 0) (_s (_k (-1)~v0~_m 2 v7) v16)
private def qbv:=_l (_k 0) (_k (-1)~v5)
private def qbw:=_l (_k 0) (_s (_m 2 v3~_m 2 v7~_m 4 v10) v16)
private def qbx:=_l (_k 0) (_s (_s v3 v5~v7~_m 2 v10) (_m 2 v14)~v16)
private def qby:FQ.R:=_l (_k 0) (_s (_s (_k (-4)) v0) (_m 2 v6))
private def qbz:=_l (_k 0) (_s (_s (_n v1) v5~_m 2 v7) (_m 2 v14)~_m 2 v16)
private def qbA:=_l (_k 0) (_s (_m 2 v3~_m 2 v4) (_m 2 v5)~_m 2 v10~_m 2 v14)
private def qbB:=_l (_k 0) (v0~_m 2 v6)
private def qbC:=_l (_k 0) (_s (_s (_s (_k 2~_m 2 v3~_m 4 v4) (_m 2 v5)~_m 2 v7~_m 4 v10~_m 8 v14) (_m 2 v15)) v16)
private def qbD:=_l (_k 0) (_s (_s (_m (-4) v2~_m 2 v4) v5) (_m 4 v12))
private def qbE:=_l (_k 0) (_m (-2) v12~v13)
private def qbF:FQ.R:=_l (_k 0) (_n v7)
private def qbG:=_l (_k 0) (_s (_m 2 v5~_m 4 v14) v16)
private def qbH:=_l (_k 0) (_s (_s (_s (_s (_m 9 v0) v1) (_m 10 v2)~_m 2 v3~_m 4 v4) v5) (_m 3 v6)~_m 31 v7~_m 3 v11)
private def qbI:=_l (_k 0) (_k 1~_m 4 v12~v17)
private def qbJ:=_l (_k 0) (_k (-1)~v7)
private def qbK:=_l (_k 0) (_s (_n v10) v12~v13)
private def qbL:=_l (_k 0) (_s (_k (-4)) v10~v12)
private def qbM:=_l (_k 0) (_s (_k (-4)~v10) v12)
private def qbN:=_l (_k 0) (_n v10~v12)
private def qbO:=_l (_k 0) (_k (-8)~_m 8 v4)
private def qbP:FQ.R:=_l (_k 0) (_s (_m 2 v10) v19)
private def qbQ:=_l (_k 0) (_s (_m (-4) v2~v10) v12)
private def qbR:=_l (_k 0) (_n v3~v6)
private def qbS:=_l (_k 0) (_s (_k (-4)~_m 4 v2) v10~v12)
private def qbT:=_l (_k 0) (_s (_k (-2)~v3) v6)
private def qbU:=_l (_k 0) (_s (_k (-4)) (_m 2 v10)~v19)
private def qbV:FQ.R:=_l (_k 0) (_m (-8) v4)
private def qbW:FQ.R:=_l (_k 0) v8
private def qbX:FQ.R:=_l (_k 0) (_s (_s (_k (-2)) v0) (_m 2 v8))
private def qbY:FQ.R:=_l (_k 0) (_n v9)
private def qbZ:FQ.R:=_l (_k 0) (_s (_k 1) v2)
private def qb0:=_l (_k 0) (_k (-2)~v2)
private def qb1:=_l (_k 0) (v0~_m 2 v8)
private def qb2:=_l (_k 0) (_k (-1)~v9)
private def qb3:=_l (_k 0) (_k (-1)~v14)
private def qb4:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v1) v12)
private def qb5:=_l (_k 0) (v1~v12)
private def qb6:=_l (_k 0) (_s (_k (-4)~v18) v19)
private def qb7:=_l (_k 0) (_n v18~v19)
private def qb8:=_l (_k 0) (_k (-1)~v16)
private def qb9:=_l (_k 0) (_s (_s v3 v7~v15) v16)
private def qca:=_l (_k 0) (_s (_s (_k (-2)) v3~v7) v15~v16)
private def qcb:=_l (_k 0) (_s (_s v0 v6~v7~v15) v16)
private def qcc:=_l (_k 0) (_s (v3~_m 3 v7~_m 2 v16) v17)
private def qcd:=_l (_k 0) (_s (_m 2 v5~_m 4 v14) (_m 3 v16))
private def qce:=_l (_k 0) (_s (_s (_s (_n v3~v5) v7) (_m 2 v10)~_m 2 v14) v16)
private def qcf:=_l (_k 0) (_s (_s (_k 2~v3) v7~v15) v16)
private def qcg:=_l (_k 0) (_s (_s (_k (-4)) v3~v7) v15~v16)
private def qch:=_l (_k 0) (_s (_s (_m 9 v0) (_m 12 v2)~_m 2 v3~_m 4 v4) (_m 2 v6)~_m 30 v7~_m 2 v11)
private def qci:=_l (_k 0) (_s (_k (-1)) (_m 3 v4)~v5)
private def qcj:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v10)) (_m 4 v15)~v18)
private def qck:=_l (_k 0) (_s (_s (_s (_m 15 v0) (_m 20 v2)~_m 3 v3~_m 6 v4~_m 2 v5) v6~_m 50 v7) (_m 2 v8))
private def qcl:FQ.R:=_l (_k 0) (_n v4)
private def qcm:FQ.R:=_l (_k 0) (_s (_m 3 v4) v5)
private def qcn:FQ.R:=_l (_k 0) v3
private def qco:FQ.R:=_l (_k 0) v19
private def qcp:FQ.R:=_l (_k 0) (_n v11)
private def qcq:FQ.R:=_l (_k 0) (_s (_s (_m 4 v4) (_m 2 v5)) v19)
private def qcr:=_l (_k 0) (_k (-1)~v11)
private def qcs:FQ.R:=_l (_k 0) v2
private def qct:=_l (_k 0) (_s (_n v2~v5) v18)
private def qcu:=_l (_k 0) (_s (_k (-2)) (_m 4 v4)~_m 2 v5~v19)
private def qcv:=_l (_k 0) (_s (_s (_m 4 v4) (_m 4 v5)) (_m 4 v10)~_m 2 v18)
private def qcw:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v4)~_m 4 v5~_m 4 v10) (_m 2 v18))
private def qcx:=_l (_k 0) (_s (_k (-1)~v2) v5~v18)
private def qcy:=_l (_k 0) (_s (_n v2~_m 2 v4) v5)
private def qcz:FQ.R:=_l (_k 0) (_s (_k (-1)) v10)
private def qcA:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v4)) (_m 4 v10)~_m 2 v18)
private def qcB:=_l (_k 0) (_s (_k (-1)~v2) (_m 2 v4)~v5)
private def qcC:=_l (_k 0) (_s (_m 4 v4~_m 4 v10) (_m 2 v18))
private def qcD:FQ.R:=_l (_k 0) (_s (_k 4) (_m 4 v4))
private def qcE:FQ.R:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v10)) v19)
private def qcF:=_l (_k 0) (_k (-8)~_m 4 v4)
private def qcG:=_l (_k 0) (_k (-1)~v3)
private def qcH:=_l (_k 0) (_m 2 v10~v19)
private def qcI:=_l (_k 0) (_k (-1)~v4)
private def qcJ:=_l (_k 0) (_s (_m 2 v10~_m 4 v15) v18)
private def qcK:=_l (_k 0) (_s v0 (_m 4 v2)~_m 2 v6)
private def qcL:=_l (_k 0) (_m (-3) v4~v5)
private def qcM:=_l (_k 0) (_s (_s (_k (-4)) v0~_m 4 v2) (_m 2 v6))
private def qcN:=_l (_k 0) (_s (_k (-1)~_m 3 v4) v5)
private def qcO:=_l (_k 0) (_n v2~v14)
private def qcP:=_l (_k 0) (_k 1~_m 2 v4~v7)
private def qcQ:=_l (_k 0) (_s (_k (-1)~v2) v14)
private def qcR:=_l (_k 0) (_m (-4) v10~_m 6 v19)
private def qcS:=_l (_k 0) (_m (-8) v2~_m 4 v19)
private def qcT:=_l (_k 0) (_k (-8)~_m 4 v19)
private def qcU:FQ.R:=_l (_k 0) (_s (_m 4 v10) (_m 2 v19))
private def qcV:FQ.R:=_l (_k 0) (_s (_k 1) v10)
private def qcW:=_l (_k 0) (_s (_k (-8)) (_m 4 v10)~_m 2 v19)
private def qcX:=_l (_k 0) (_s (_k (-8)~_m 8 v2) (_m 4 v19))
private def qcY:FQ.R:=_l (_k 0) (_s (_m (-3) v9) v14)
private def qcZ:=_l (_k 0) (_k (-2)~v10)
private def qc0:=_l (_k 0) (_k (-4)~_m 3 v9~v14)
private def qc1:FQ.R:=_l (_k 0) (_s (_m 2 v12) v13)
private def qc2:=_l (_k 0) (_s (_k (-8)) (_m 2 v12)~v13)
private def qc3:=_l (_k 0) (_s (_k (-4)~v9) v14)
private def qc4:=_l (_k 0) (_n v9~v14)
private def qc5:=_l (_k 0) (_s (_s (_k (-2)) (_m 2 v2)~_m 2 v18) v19)
private def qc6:FQ.R:=_l (_k 0) (_m (-4) v19)
private def qc7:FQ.R:=_l (_k 0) (_s v9 v14)
private def qc8:=_l (_k 0) (_k (-8)~_m 8 v1~_m 8 v4)
private def qc9:=_l (_k 0) (_k (-8)~v18~v19)
private def qda:FQ.R:=_l (_k 0) (_n v14)
private def qdb:FQ.R:=_l (_k 0) (_s (_s (_m (-8) v4) (_m 2 v12)) (_m 7 v13))
private def qdc:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v0)) (_m 2 v10)~v18)
private def qdd:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-8)) (_m 8 v2)) (_m 6 v12)) v13)
private def qde:=_l (_k 0) (_s (_m (-4) v2) (_m 2 v10)~v18)
private def qdf:=_l (_k 0) (_s (_k (-4)~_m 2 v0~_m 4 v4) (_m 3 v18)~v19)
private def qdg:=_l (_k 0) (_k (-8)~_m 8 v4~_m 2 v12~_m 7 v13)
private def qdh:=_l (_k 0) (_m 8 v2~_m 6 v12~v13)
private def qdi:=_l (_k 0) (_s (_s (_k (-8)~_m 4 v2) (_m 4 v4)) (_m 8 v10)~_m 2 v18)
private def qdj:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v2)~v18) v19)
private def qdk:=_l (_k 0) (_s (_s (_k 4) (_m 4 v2)~_m 4 v4~_m 8 v10) (_m 2 v18))
private def qdl:=_l (_k 0) (_s (_m 4 v2) v18~v19)
private def qdm:=_l (_k 0) (_s (_s (_m (-2) v0) (_m 4 v4)~_m 3 v18) v19)
private def qdn:=_l (_k 0) (_s (_k (-4)~_m 4 v2~_m 2 v10) v18)
private def qdo:FQ.R:=_l (_k 0) (_s (_m (-8) v1) (_m 8 v4))
private def qdp:=_l (_k 0) (_s (_m 2 v0~_m 2 v10) v18)
private def qdq:=_l (_k 0) (_s (_k (-4)) v9~v14)
private def qdr:FQ.R:=_l (_k 0) (_s (_s (_k 4) v18) v19)
private def qds:=_l (_k 0) (_s (_m 2 v2) (_m 2 v18)~v19)
private def qdt:=_l (_k 0) (_s (_k (-2)) (_m 2 v2)~_m 2 v4)
private def qdu:FQ.R:=_l (_k 0) (_s (_m 2 v2) (_m 2 v4))
private def qdv:=_l (_k 0) (_s (_k (-8)~_m 4 v10) (_m 6 v19))
private def qdw:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-2)) v1) v5) (_m 2 v12))
private def qdx:=_l (_k 0) (v1~v5~_m 2 v12)
private def qdy:FQ.R:=_l (_k 0) (_n v10)
private def qdz:=_l (_k 0) (_k (-1)~v10)
private def qdA:=_l (_k 0) (_s (_s (_k 4) (_m 4 v2)~_m 4 v4) (_m 2 v18))
private def qdB:=_l (_k 0) (_s (_k (-8)~_m 4 v2) (_m 4 v4)~_m 2 v18)
private def qdC:FQ.R:=_l (_k 0) (_s v3 v16)
private def qdD:=_l (_k 0) (_s (v0~v6) v16)
private def qdE:FQ.R:=_l (_k 0) (_s (_n v2) v5)
private def qdF:=_l (_k 0) (_k (-1)~v2~v5)
private def qdG:=_l (_k 0) (_k (-8)~_m 4 v10~_m 2 v19)
private def qdH:=_l (_k 0) (_s (_s (_k 4~v3) v7~v15) v16)
private def qdI:FQ.R:=_l (_k 0) (_s (_m (-4) v10) (_m 2 v19))
private def qdJ:=_l (_k 0) (_s (_k (-2)~_m 2 v4) v19)
private def qdK:=_l (_k 0) (_m (-2) v4~v19)
private def qdL:=_l (_k 0) (v18~v19)
private def qdM:=_l (_k 0) (_k (-1)~v15)
private def qdN:=_l (_k 0) (_s (_k (-8)) (_m 8 v5)~_m 4 v19)
private def qdO:FQ.R:=_l (_k 0) (_s (_m 8 v5) (_m 4 v19))
private def qdP:FQ.R:=_l (_k 0) (_s (_s (_k (-4)) v18) v19)
private def qdQ:=_l (_k 0) (_s (_s (_k 10~v3) v7~v15) v16)
private def qdR:=_l (_k 0) (_s (_s (_k (-6)) v3~v7) v15~v16)
private def qdS:FQ.R:=_l (_k 0) (_s (_m (-3) v18) v19)
private def qdT:=_l (_k 0) (_s (_s (_k (-12)) v3~v7) v15~v16)
private def qdU:=_l (_k 0) (_k (-4)~_m 3 v18~v19)
private def qdV:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v4) v7)
private def qdW:=_l (_k 0) (v4~v7)
private def qdX:=_l (_k 0) (_s (_k 4) v10~v12)
private def qdY:=_l (_k 0) (_m 2 v10~v13~_m 2 v19)
private def qdZ:FQ.R:=_l (_k 0) (_m (-4) v10)
private def qd0:=_l (_k 0) (_s (_k (-12)~v10) v12)
private def qd1:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-8)) (_m 2 v10)) v13) (_m 2 v19))
private def qd2:=_l (_k 0) (_k (-4)~_m 4 v10)
private def qd3:FQ.R:=_l (_k 0) (_n v18)
private def qd4:FQ.R:=_l (_k 0) (_s (_n v9) v15)
private def qd5:=_l (_k 0) (_k (-1)~v9~v15)
private def qd6:FQ.R:=_l (_k 0) (_s (_m 8 v18) (_m 4 v19))
private def qd7:=_l (_k 0) (_k (-1)~v18)
private def qd8:=_l (_k 0) (_s (_k (-8)) (_m 8 v18)~_m 4 v19)
private def qd9:=_l (_k 0) (_s (_k (-4)) (_m 5 v9)~v14)
private def qea:=_l (_k 0) (_s (_s (v3~_m 2 v4) v7~_m 4 v14~v15) v16)
private def qeb:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v10) v14)
private def qec:=_l (_k 0) (v10~v14)
private def qed:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v1) v2)
private def qee:=_l (_k 0) (v1~v2)
private def qef:FQ.R:=_l (_k 0) (_s (_m 5 v9) v14)
private def qeg:=_l (_k 0) (_s (_k (-1)) v11~v14)
private def qeh:FQ.R:=_l (_k 0) (_s v11 v14)
private def qei:=_l (_k 0) (_n v4~v14)
private def qej:=_l (_k 0) (_s (_k (-1)~v4) v14)
private def qek:=_l (_k 0) (_s (_k (-1)~v4) (_m 2 v18))
private def qel:=_l (_k 0) (_n v4~_m 2 v18)
private def qem:FQ.R:=_l (_k 0) (_s (_k (-1)) v5)
private def qen:FQ.R:=_l (_k 0) v5
private def qeo:FQ.R:=_l (_k 0) (_n v0)
private def qep:FQ.R:=_l (_k 0) (_s v0 (_m 2 v4))
private def qeq:=_l (_k 0) (_s (_k (-2)) v0~_m 2 v4)
private def qer:=_l (_k 0) (_k (-2)~v0)
private def qes:=_l (_k 0) (_s (_n v1) (_m 2 v4)~v5)
private def qet:=_l (_k 0) (_s (_k (-2)~v1~_m 2 v4) v5)
private def qeu:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v0)~_m 4 v4) (_m 4 v6))
private def qev:=_l (_k 0) (_s (_m 2 v0) (_m 4 v4)~_m 4 v6)
private def qew:FQ.R:=_l (_k 0) (_s (_k 2) v0)
private def qex:=_l (_k 0) (_k (-4)~v0)
private def qey:=_l (_k 0) (_m (-2) v0~_m 2 v19)
private def qez:=_l (_k 0) (_s (_k (-4)~_m 2 v0) (_m 2 v19))
private def qeA:FQ.R:=_l (_k 0) (_s (_m 4 v4) (_m 2 v19))
private def qeB:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v10) v15)
private def qeC:=_l (_k 0) (v10~v15)
private def qeD:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v16) v18)
private def qeE:=_l (_k 0) (v16~v18)
private def qeF:=_l (_k 0) (_s (_k (-4)) (_m 4 v4)~_m 2 v19)
private def qeG:=_l (_k 0) (_n v4~v6)
private def qeH:=_l (_k 0) (_s (_k (-1)~v4) v6)
private def qeI:=_l (_k 0) (_s (_k (-8)) (_m 8 v14)~_m 4 v19)
private def qeJ:FQ.R:=_l (_k 0) (_s (_m 8 v14) (_m 4 v19))
private def qeK:=_l (_k 0) (_s (_k (-1)) v6~v7)
private def qeL:=_l (_k 0) (_m (-5) v4~_m 2 v5)
private def qeM:=_l (_k 0) (_s (_k (-1)~_m 5 v4) (_m 2 v5))
private def qeN:FQ.R:=_l (_k 0) (_s v6 v7)
private def qeO:=_l (_k 0) (_k (-4)~v18~v19)
private def qeP:=_l (_k 0) (_s (_k (-2)~_m 2 v5) v19)
private def qeQ:=_l (_k 0) (_s (_k (-1)) v6~v14)
private def qeR:FQ.R:=_l (_k 0) (_s v6 v14)
private def qeS:=_l (_k 0) (_m (-2) v5~v19)
private def qeT:=_l (_k 0) (_s (_k (-1)~v6) v15)
private def qeU:=_l (_k 0) (_s (_k (-2)~_m 2 v18) v19)
private def qeV:=_l (_k 0) (_s (_m (-2) v0) (_m 2 v10)~_m 3 v19)
private def qeW:=_l (_k 0) (_m (-2) v18~v19)
private def qeX:=_l (_k 0) (_s (_k (-4)~_m 2 v0~_m 2 v10) (_m 3 v19))
private def qeY:=_l (_k 0) (_n v6~v15)
private def qeZ:=_l (_k 0) (_m (-2) v10~v18)
private def qe0:=_l (_k 0) (_s (_k (-4)~_m 2 v10) v18)
private def qe1:=_l (_k 0) (_s (_s (_k 12~v3) v7~v15) v16)
private def qe2:=_l (_k 0) (_m 2 v10~v18)
private def qe3:=_l (_k 0) (_n v0~_m 2 v4)
private def qe4:=_l (_k 0) (_s (_k (-2)~v0) (_m 2 v4))
private def qe5:FQ.R:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v10)) v18)
private def qe6:=_l (_k 0) (_s (_s (_k (-14)) v3~v7) v15~v16)
private def qe7:FQ.R:=_l (_k 0) (_s (_n v18) v19)
private def qe8:FQ.R:=_l (_k 0) (_n v19)
private def qe9:=_l (_k 0) (_k (-2)~v19)
private def qfa:=_l (_k 0) (_s (_s (_k 14~v3) v7~v15) v16)
private def qfb:=_l (_k 0) (_s (_s (_k (-16)) v3~v7) v15~v16)
private def qfc:=_l (_k 0) (_n v8~v14)
private def qfd:=_l (_k 0) (_s (_k (-2)~v4) v6)
private def qfe:=_l (_k 0) (_s (_k (-1)~v8) v14)
private def qff:=_l (_k 0) (_s (_k 1) v4~v6)
private def qfg:=_l (_s (_s (_s (_m 13 v0) (_m 20 v2)~_m 6 v3~_m 12 v4) (_m 4 v6)~_m 52 v7) (_m 8 v8)~_m 16 v9~_m 8 v13) (_k (-1))
private def qfh:=_l (_k 0) (_s (_s (_s (_m 11 v0) (_m 16 v2)~_m 4 v3~_m 8 v4) (_m 2 v6)~_m 40 v7) (_m 4 v8)~_m 8 v9~_m 4 v13)
private def qfi:=_l (_k 0) (_s (_k 2~v9~v13) v14)
private def qfj:FQ.R:=_l (_k 0) (_s (_k (-4)) v13)
private def qfk:=_l (_k 0) (_s (_s (_s (_s (_s (_m 10 v0) (_m 7 v1)) v2~_m 4 v3~_m 9 v4) (_m 7 v5)) (_m 2 v6)~_m 39 v7) (_m 6 v8)~_m 10 v9~_m 5 v13)
private def qfl:=_l (_k 0) (_s (_s (_s (_s (_m 3 v0) v1) (_m 3 v2)~_m 2 v3~_m 2 v4) (_m 3 v6)~_m 13 v7) v8~_m 6 v9~_m 3 v13)
private def qfm:=_l (_k 0) (_k 1~_m 2 v5~v7)
private def qfn:FQ.R:=_l (_k 0) v13
private def qfo:=_l (_k 0) (_s (_k (-2)) v9~v14)
private def qfp:FQ.R:=_l (_k 0) (_s (_m (-2) v4) v19)
private def qfq:=_l (_k 0) (_s (_s (_s (_s (_s (_m 10 v0) (_m 2 v1)) (_m 10 v2)~_m 3 v3~_m 6 v4) (_m 2 v5)) v6~_m 34 v7) (_m 2 v8)~_m 4 v9~v11~_m 2 v13)
private def qfr:=_l (_k 0) (_s (_s (_k (-4)~v10) v12) (_m 2 v19))
private def qfs:=_l (_k 0) (_s (_k 2) v3~v6)
private def qft:=_l (_k 0) (_k (-2)~_m 2 v4~v19)
private def qfu:FQ.R:=_l (_k 0) (_n v13)
private def qfv:=_l (_k 0) (_n v10~v12~_m 2 v19)
private def qfw:=_l (_k 0) (_k (-2)~v3~v6)
private def qfx:FQ.R:=_l (_k 0) (_s (_s (_k (-2)) v0) (_m 2 v18))
private def qfy:=_l (_k 0) (_s (_n v0) (_m 2 v6)~_m 4 v14)
private def qfz:FQ.R:=_l (_k 0) (_s (_n v3) v6)
private def qfA:=_l (_k 0) (_s (_k (-4)~v0~_m 2 v6) (_m 4 v14))
private def qfB:=_l (_k 0) (v0~_m 2 v18)
private def qfC:=_l (_k 0) (_s (_k (-4)~v3) v6)
private def qfD:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v4)~v10) v12)
private def qfE:=_l (_k 0) (_s (_s (_k 8~v3) v7~v15) v16)
private def qfF:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v3) v10)
private def qfG:=_l (_k 0) (_s (_s (_k (-10)) v3~v7) v15~v16)
private def qfH:=_l (_k 0) (_s (_n v0~v1) v5)
private def qfI:=_l (_k 0) (_s (_k (-2)~v0) v1~v5)
private def qfJ:=_l (_k 0) (v3~v10)
private def qfK:=_l (_k 0) (_s (_s (_k 6~v3) v7~v15) v16)
private def qfL:=_l (_k 0) (_s (_s (_k (-8)) v3~v7) v15~v16)
private def qfM:=_l (_k 0) (_s v0 (_m 2 v4)~_m 2 v18)
private def qfN:FQ.R:=_l (_k 0) (_s (_n v4) v10)
private def qfO:=_l (_k 0) (_s (_s (_k (-2)) v0~_m 2 v4) (_m 2 v18))
private def qfP:=_l (_k 0) (_s (_k (-4)) (_m 4 v4)~_m 4 v14)
private def qfQ:FQ.R:=_l (_k 0) (_s (_m 4 v4) (_m 4 v14))
private def qfR:=_l (_k 0) (_s (_s (_k (-4)) v0) (_m 2 v6)~_m 4 v14)
private def qfS:=_l (_k 0) (_s (v0~_m 2 v6) (_m 4 v14))
private def qfT:FQ.R:=_l (_k 0) (_s (_s (_k (-1)) v7) v10)
private def qfU:=_l (_k 0) (v7~v10)
private def qfV:=_l (_k 0) (_k (-1)~v4~v10)
private def qfW:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v9)) v13~_m 2 v14)
private def qfX:=_l (_k 0) (_k (-4)~v13)
private def qfY:=_l (_k 0) (_s (_s (_k 16~v3) v7~v15) v16)
private def qfZ:=_l (_k 0) (_s (_s (_k (-18)) v3~v7) v15~v16)
private def qf0:FQ.R:=_l (_k 0) (_s (_s (_n v0) (_m 2 v6)) (_m 4 v10))
private def qf1:=_l (_k 0) (_k (-4)~v0~_m 2 v6~_m 4 v10)
private def qf2:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-4)) v0) (_m 2 v6)) (_m 4 v10))
private def qf3:=_l (_k 0) (v0~_m 2 v6~_m 4 v10)
private def qf4:=_l (_k 0) (_s (_k (-1)~v3) v7)
private def qf5:=_l (_k 0) (_n v3~v7)
private def qf6:=_l (_k 0) (_s (_s (_m 4 v4) (_m 5 v10)~v12) v13)
private def qf7:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v4)~_m 5 v10) v12~v13)
private def qf8:=_l (_k 0) (_s (_n v10~v12) v13~_m 2 v19)
private def qf9:=_l (_k 0) (_s (_s (_k (-4)~v10) v12~v13) (_m 2 v19))
private def qga:=_l (_k 0) (_m 4 v3~_m 4 v10~_m 4 v13)
private def qgb:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-4)) (_m 4 v3)) (_m 4 v10)) (_m 4 v13))
private def qgc:FQ.R:=_l (_k 0) (_s (_s (_m 2 v3) (_m 8 v4)) (_m 2 v6))
private def qgd:=_l (_k 0) (_s (_k (-4)) (_m 2 v3)~_m 8 v4~_m 2 v6)
private def qge:FQ.R:=_l (_k 0) (_s v7 v9)
private def qgf:FQ.R:=_l (_k 0) (_s (_k 2) v4)
private def qgg:=_l (_k 0) (_s (_s (_k (-4)) (_m 2 v9)) (_m 2 v13)~_m 2 v14)
private def qgh:=_l (_k 0) (_s (_s (_k (-2)~v0) (_m 2 v4)) (_m 2 v10)~_m 2 v18)
private def qgi:=_l (_k 0) (_s (_n v0~_m 2 v4~_m 2 v10) (_m 2 v18))
private def qgj:=_l (_k 0) (_k (-3)~v4)
private def qgk:FQ.R:=_l (_k 0) (_s v3 v4)
private def qgl:=_l (_k 0) (_s (_k (-1)) v3~v4)
private def qgm:=_l (_k 0) (_s (_k (-1)) v7~v9)
private def qgn:FQ.R:=_l (_k 0) (_s (_m (-4) v10) (_m 4 v14))
private def qgo:=_l (_k 0) (_s (_k (-1)~v4~v7) (_m 2 v9))
private def qgp:=_l (_k 0) (_k (-4)~_m 4 v10~_m 4 v14)
private def qgq:=_l (_k 0) (_s (_n v4) v7~_m 2 v9)
private def qgr:=_l (_k 0) (_s (_m 2 v9~_m 2 v13) (_m 2 v14))
private def qgs:=_l (_k 0) (_s (_s (_k (-4)~v0) (_m 2 v6)) (_m 4 v14))
private def qgt:=_l (_k 0) (_s (_s (_m (-4) v4) (_m 2 v9)) (_m 2 v13)~_m 2 v14)
private def qgu:FQ.R:=_l (_k 0) (_s v7 (_m 2 v9))
private def qgv:=_l (_k 0) (_n v0~_m 2 v6~_m 4 v14)
private def qgw:=_l (_k 0) (_s (_k (-4)~v3) (_m 3 v6))
private def qgx:=_l (_k 0) (_s (_k (-1)) v7~_m 2 v9)
private def qgy:=_l (_k 0) (_s (_k (-4)~_m 4 v4~_m 2 v9~_m 2 v13) (_m 2 v14))
private def qgz:=_l (_k 0) (_s (_k 2) v3~_m 3 v6)
private def qgA:FQ.R:=_l (_k 0) (_s (_m 2 v14) v19)
private def qgB:=_l (_k 0) (_m 4 v9~_m 4 v10~_m 4 v13)
private def qgC:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-4)) (_m 4 v9)) (_m 4 v10)) (_m 4 v13))
private def qgD:=_l (_k 0) (_s (_k (-2)) (_m 2 v14)~v19)
private def qgE:=_l (_k 0) (_s (_m 4 v4) v10~v12)
private def qgF:FQ.R:=_l (_k 0) (_s (_k (-2)) v10)
private def qgG:=_l (_k 0) (_s (_s (_n v0) (_m 2 v6)~v10) v12)
private def qgH:=_l (_k 0) (_k 1~v10)
private def qgI:=_l (_k 0) (_s (_k (-4)~v0~_m 2 v6) v10~v12)
private def qgJ:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v4)~_m 4 v10) (_m 4 v14)~_m 4 v19)
private def qgK:=_l (_k 0) (_s (_s (_m 4 v4) (_m 4 v10)~_m 4 v14) (_m 4 v19))
private def qgL:=_l (_k 0) (_s (_m (-2) v0) (_m 4 v6)~_m 4 v14~_m 2 v19)
private def qgM:=_l (_k 0) (_s (_s (_k (-4)~_m 2 v0~_m 4 v6) (_m 4 v14)) (_m 2 v19))
private def qgN:=_l (_k 0) (_s (_m 2 v9~v13) (_m 2 v14))
private def qgO:FQ.R:=_l (_k 0) (_s (_m (-4) v4) v13)
private def qgP:=_l (_k 0) (_m (-5) v10~v12)
private def qgQ:=_l (_k 0) (_s (_k (-4)~_m 5 v10) v12)
private def qgR:=_l (_k 0) (_k (-4)~_m 4 v4~v13)
private def qgS:=_l (_k 0) (_s (_k (-4)~_m 4 v14) (_m 2 v19))
private def qgT:=_l (_k 0) (_m (-4) v14~_m 2 v19)
private def qgU:FQ.R:=_l (_k 0) (_s (_n v3) v10)
private def qgV:=_l (_k 0) (_k (-1)~v3~v10)
private def qgW:FQ.R:=_l (_k 0) (_s (_m (-2) v3) v10)
private def qgX:FQ.R:=_l (_k 0) (_s (_s v10 v12) (_m 4 v14))
private def qgY:=_l (_k 0) (_s (_k (-4)) v10~v12~_m 4 v14)
private def qgZ:=_l (_k 0) (_k (-1)~_m 2 v3~v10)
private def qg0:FQ.R:=_l (_k 0) (_s (_m (-4) v7) v13)
private def qg1:=_l (_k 0) (_s (_m (-4) v4) v13~_m 4 v14)
private def qg2:=_l (_k 0) (_s (_k (-4)~_m 4 v4~v13) (_m 4 v14))
private def qg3:FQ.R:=_l (_k 0) (_s (_s (_s (_k (-4)) (_m 4 v4)) (_m 3 v10)) v12)
private def qg4:=_l (_k 0) (_m 4 v4~_m 3 v10~v12)
private def qg5:=_l (_k 0) (_n v9~v15)
private def qg6:=_l (_k 0) (_k (-2)~v0~_m 2 v18)
private def qg7:FQ.R:=_l (_k 0) (_s (_n v0) (_m 2 v18))
private def qg8:=_l (_k 0) (_s (_k (-1)~v9) v15)
private def qg9:=_l (_k 0) (_s (_k (-1)~v4) v9)
private def qha:=_l (_k 0) (_n v10~v12~_m 4 v14)
private def qhb:=_l (_k 0) (_s (_s (_k (-4)~v10) v12) (_m 4 v14))
private def qhc:=_l (_k 0) (_n v4~v9)
private def qhd:FQ.R:=_l (_k 0) (_s (_m 4 v13) (_m 2 v19))
private def qhe:=_l (_k 0) (_s (_k (-4)) (_m 4 v13)~_m 2 v19)
private def qhf:=_l (_k 0) (_s (_s (_k (-4)) (_m 6 v9)) (_m 2 v13)~_m 2 v14)
private def qhg:=_l (_k 0) (_s (_m 6 v9~_m 2 v13) (_m 2 v14))
private def qhh:=_l (_k 0) (_s (_n v0) (_m 2 v6)~_m 2 v19)
private def qhi:FQ.R:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v10)) (_m 2 v19))
private def qhj:=_l (_k 0) (_s (_k (-4)~v0~_m 2 v6) (_m 2 v19))
private def qhk:=_l (_k 0) (_m (-4) v4~_m 4 v11)
private def qhl:=_l (_k 0) (_s (_k (-4)~_m 4 v5~_m 4 v13) (_m 2 v19))
private def qhm:=_l (_k 0) (_s (_m (-4) v5) (_m 4 v13)~_m 2 v19)
private def qhn:=_l (_k 0) (_s (_k (-4)~_m 4 v4) (_m 4 v11))
private def qho:=_l (_k 0) (_m 4 v10~_m 2 v19)
private def qhp:=_l (_k 0) (_k (-4)~_m 4 v7~v13)
private def qhq:FQ.R:=_l (_k 0) (_s (_n v4) v11)
private def qhr:=_l (_k 0) (_n v3~v6~_m 2 v11)
private def qhs:=_l (_k 0) (_k (-1)~v4~v11)
private def qht:=_l (_k 0) (_s (_s (_k (-2)~v3) v6) (_m 2 v11))
private def qhu:=_l (_k 0) (_s (_k (-4)~_m 4 v4~_m 4 v13) (_m 2 v19))
private def qhv:=_l (_k 0) (_s (_m (-4) v4) (_m 4 v13)~_m 2 v19)
private def qhw:=_l (_k 0) (_m (-4) v4~_m 4 v10~_m 2 v19)
private def qhx:=_l (_k 0) (_s (_s (_k (-4)~_m 4 v4) (_m 4 v10)) (_m 2 v19))
private def qhy:=_l (_k 0) (_m 4 v10~_m 4 v13)
private def qhz:FQ.R:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v10)) (_m 4 v13))
private def qhA:=_l (_k 0) (_s (_k (-2)~_m 3 v4) v5)
private def qhB:=_l (_k 0) (_s (_k 1) (_m 3 v4)~v5)
private def qhC:=_l (_k 0) (_s (_m (-4) v4~v10) v12)
private def qhD:=_l (_k 0) (_s (_k (-4)~_m 4 v4) v10~v12)
private def qhE:=_l (_k 0) (_s (_s (_k (-4)) (_m 4 v4)) (_m 4 v18)~_m 2 v19)
private def qhF:=_l (_k 0) (_s (_m (-4) v10) (_m 8 v14)~_m 2 v19)
private def qhG:=_l (_k 0) (_s (_m 4 v4~_m 4 v18) (_m 2 v19))
private def qhH:FQ.R:=_l (_k 0) (_s (_s (_m (-3) v10) v12) (_m 8 v14))
private def qhI:=_l (_k 0) (_k (-4)~_m 3 v10~v12~_m 8 v14)
private def qhJ:=_l (_k 0) (_s (_k (-4)~_m 4 v10~_m 8 v14) (_m 2 v19))
private def qhK:=_l (_s (_s (_s (_s (_m 22 v0) (_m 9 v1)) (_m 10 v2)~_m 9 v3~_m 14 v4) (_m 12 v5)~_m 69 v7) (_m 30 v8)~v9~_m 4 v10~_m 4 v11) (_k (-1))
private def qhL:=_l (_k 0) (_s (_k (-8)~v10) v12)
private def qhM:=_l (_k 0) (_s (_s (_k (-8)) (_m 6 v9)) (_m 2 v10)~_m 2 v12~_m 6 v14)
private def qhN:=_l (_k 0) (_s (_s (_m 6 v9~_m 2 v10) (_m 2 v12)) (_m 6 v14))
private def qhO:=_l (_k 0) (_s (_s (_s (_s (_s (_m 17 v0) v1) (_m 20 v2)~_m 5 v3~_m 10 v4) (_m 3 v5)) (_m 3 v6)~_m 56 v7) (_m 8 v8)~v9~_m 2 v10~_m 4 v11)
private def qhP:=_l (_k 0) (_s (_s (_s (_s (_m 7 v0) (_m 2 v1)) (_m 5 v2)~_m 2 v3) (_m 2 v6)~_m 24 v7) (_m 8 v8)~v10)
private def qhQ:=_l (_k 0) (_s (_m (-4) v5~v9) v14)
private def qhR:FQ.R:=_l (_k 0) (_s (_s (_s (_n v1) v5) (_m 2 v9)) (_m 2 v10))
private def qhS:FQ.R:=_l (_k 0) (_s (_s (_s (_n v1) v5) (_m 2 v12)) (_m 2 v14))
private def qhT:=_l (_k 0) (_s (_k (-4)~_m 4 v5) v9~v14)
private def qhU:FQ.R:=_l (_k 0) (_s v4 v5)
private def qhV:=_l (_k 0) (_s (_s v0 (_m 2 v3)) (_m 4 v10)~_m 4 v11)
private def qhW:FQ.R:=_l (_k 0) (_s (_s (_k (-2)) (_m 2 v8)) v19)
private def qhX:FQ.R:=_l (_k 0) (_s (_n v0) (_m 2 v8))
private def qhY:=_l (_k 0) (_s (_s (v0~v1) v5~_m 4 v11) (_m 2 v14))
private def qhZ:FQ.R:=_l (_k 0) (_s (_s (_k (-2)) (_m 2 v5)) v19)
private def qh0:=_l (_k 0) (_k (-2)~v0~_m 2 v8)
private def qh1:=_l (_k 0) (_s (_k (-1)) v4~v5)
private def qh2:=_l (_k 0) (_m 2 v5~v19)
private def qh3:=_l (_k 0) (_m 2 v8~v19)
private def qh4:=_l (_k 0) (_s (_m (-8) v2~v10) v12)
private def qh5:=_l (_k 0) (_s (_k (-8)~_m 8 v2) v10~v12)
private def qh6:=_l (_k 0) (_s (_k (-8)) v10~v12)
private def qh7:FQ.R:=_l (_k 0) (_s v10 v12)
private def qh8:=_l (_k 0) (_n v7~v8)
private def qh9:=_l (_k 0) (_n v1~v5)
private def qia:=_l (_k 0) (_s (_k (-2)~v1) v5)
private def qib:=_l (_k 0) (_s (_k (-1)~v7) v8)
private def qic:=_l (_k 0) (_m (-9) v10~v12)
private def qid:FQ.R:=_l (_k 0) (_s (_m 2 v9) (_m 2 v14))
private def qie:=_l (_k 0) (_s (_s (_k (-8)) (_m 8 v7)~v10) v12)
private def qif:=_l (_k 0) (_s (_k (-8)) (_m 2 v9)~_m 2 v14)
private def qig:FQ.R:=_l (_k 0) (_s (_m (-2) v10) v19)
private def qih:=_l (_k 0) (_s (_m 8 v7) v10~v12)
private def qii:=_l (_k 0) (_k (-4)~_m 2 v10~v19)
private def qij:=_l (_k 0) (_s (_k (-8)~_m 9 v10) v12)
private def qik:=_l (_k 0) (_s (_s (_m (-4) v2~_m 2 v10) (_m 4 v12)) v19)
private def qil:=_l (_k 0) (_s (_k (-4)~_m 4 v2) (_m 2 v10)~_m 4 v12~v19)
private def qim:FQ.R:=_l (_k 0) (_s (_s (_m (-4) v8) (_m 2 v10)) v19)
private def qin:=_l (_k 0) (_n v4~v8)
private def qio:=_l (_k 0) (_k (-4)~_m 4 v8~_m 2 v10~v19)
private def qip:=_l (_k 0) (_s (_k (-1)~v4) v8)
private def qiq:=_l (_s (_s (_s (_s (_m 41 v0) (_m 8 v1)) (_m 39 v2)~_m 8 v3~_m 19 v4) (_m 5 v5)~_m 6 v6~_m 137 v7) (_m 14 v8)~_m 6 v9~_m 3 v13) (_k (-1))
private def qir:=_l (_k 0) (_s (_s (_s (_s (_m 7 v0) (_m 4 v1)) (_m 2 v2)~_m 2 v3~_m 4 v4) (_m 3 v5)~_m 25 v7) (_m 3 v8)~_m 4 v9~_m 2 v13)
private def qis:=_l (_k 0) (_s (_k 1~v9~v13) v14)
private def qit:=_l (_k 0) (_s (_k (-1)~v9) v14)
private def qiu:=_l (_k 0) (_s (_k (-1)) v9~v14)
private def qiv:=_l (_k 0) (_n v2~v4)
private def qiw:=_l (_k 0) (_s (_k (-1)~v2) v4)
private def qix:=_l (_k 0) (_s (_s (_s v0 (_m 2 v2)~v3~_m 2 v4) v6~_m 6 v7) (_m 2 v8)~_m 4 v9~_m 2 v13)
private def qiy:=_l (_k 0) (_s (v9~v13) v14)
private def qiz:FQ.R:=_l (_k 0) (_s (_k (-2)) v13)
private def qiA:=_l (_k 0) (_s (_m (-2) v2~v3) v6)
private def qiB:=_l (_k 0) (_s (_k (-2)~_m 2 v2) v3~v6)
private def qiC:=_l (_k 0) (_n v3~_m 2 v5~v6)
private def qiD:=_l (_k 0) (_s (_s (_k (-2)~v3) (_m 2 v5)) v6)
private def qiE:FQ.R:=_l (_k 0) (_s (_s (_k (-2)) v0) (_m 2 v12))
private def qiF:=_l (_k 0) (v0~_m 2 v12)
private def qiG:FQ.R:=_l (_k 0) (_s (_n v0) (_m 2 v7))
private def qiH:=_l (_k 0) (_s (_k (-2)~_m 2 v3) v13)
private def qiI:=_l (_k 0) (_m (-2) v3~v13)
private def qiJ:=_l (_k 0) (_k (-2)~v0~_m 2 v7)
private def qiK:=_l (_k 0) (v1~v5~_m 2 v12~_m 2 v14)
private def qiL:=_l (_k 0) (_k (-1)~v19)
private def qiM:FQ.R:=_l (_k 0) (_m (-2) v4)
private def qiN:=_l (_k 0) (_k (-2)~_m 2 v4)
private def qiO:=_l (_k 0) (_s (_k (-2)~v0) (_m 2 v7))
private def qiP:=_l (_k 0) (_n v0~_m 2 v7)
private def qiQ:=_l (_k 0) (_s (_m (-2) v9) (_m 2 v10)~_m 2 v12~_m 2 v14)
private def qiR:=_l (_k 0) (_k (-2)~v13)
@[reducible] private noncomputable def _c0:List FQ.C:=[_c [qaa,qab,qac,qad,qae,qaf,qag,qah,qai,qaj] [4,4,4,6,2,1,1,1,2,8],_c [qak,qad,qaf,qag,qal,qam,qan,qao,qap,qaq,qar,qas,qat,qau,qav,qaw] [2,2,20,23,6,3,3,1,8,16,14,4,2,4,5,2],_c [qaa,qab,qac,qaf,qag,qah,qax,qai] [2,2,4,1,1,1,2,2],_c [qak,qay,qaa,qab,qac,qad,qaf,qag,qal,qam,qah,qap,qaz,qar,qaA,qas,qaw] [2,16,6,6,12,4,21,21,4,2,3,8,2,12,6,4,2],_c [qaa,qaB,qaf,qag,qaC,qaD,qaE,qaz,qaF,qav] [1,4,1,1,1,1,1,1,2,2],_c [qak,qay,qaa,qab,qaf,qag,qal,qaC,qam,qao,qap,qaG,qaz,qar,qas,qat,qau,qaw] [2,16,12,6,6,18,8,3,4,2,8,3,4,16,4,4,8,2],_c [qak,qay,qaa,qac,qaB,qae,qaf,qag,qal,qaC,qam,qap,qaH,qaz,qar,qas,qau,qaw] [6,48,9,14,14,5,36,54,12,9,6,24,9,11,36,12,16,6],_c [qaI,qav] [1,1],_c [qak,qay,qac,qaJ,qaf,qag,qal,qam,qao,qah,qap,qaK,qar,qas,qai,qat,qau,qaw] [2,16,4,2,18,18,8,4,2,1,8,12,16,4,2,4,8,1],_c [qak,qay,qad,qaf,qag,qal,qam,qan,qao,qap,qar,qas,qat,qau,qaL,qaw] [2,16,2,12,15,6,3,3,1,8,14,4,2,4,3,2],_c [qak,qaM,qay,qad,qaN,qag,qal,qam,qan,qaO,qao,qap,qar,qas,qat,qaP] [2,20,16,6,26,3,6,3,3,4,1,8,14,4,2,13],_c [qak,qay,qac,qad,qaf,qag,qal,qam,qan,qah,qap,qar,qas,qai,qaQ] [2,16,4,4,12,15,4,2,3,1,8,12,4,2,2],_c [qak,qac,qad,qaN,qaf,qag,qal,qam,qan,qah,qap,qaq,qar,qas,qai,qaR] [2,4,4,16,20,23,4,2,3,1,8,16,12,4,2,6],_c [qaa,qab,qac,qaf,qag,qah,qax,qai] [2,2,4,1,1,1,2,2],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qam,qah,qap,qaz,qar,qaA,qas] [2,16,2,2,12,4,4,19,19,4,2,3,8,2,12,6,4],_c [qaa,qaB,qaN,qaf,qag,qaC,qaD,qaE,qaz,qaF,qaR] [1,4,4,1,1,1,1,1,1,2,2],_c [qak,qay,qaa,qab,qad,qaN,qaf,qag,qal,qaC,qam,qap,qaG,qaz,qar,qas] [2,16,8,2,4,4,4,16,4,3,2,8,3,8,12,4],_c [qak,qay,qaa,qaN,qaf,qag,qaC,qaO,qaS,qap,qaH,qaz,qar,qas,qaT,qau] [2,16,3,3,10,16,3,1,2,8,3,6,8,4,4,3],_c [qaN,qaI,qaR] [2,1,1],_c [qak,qay,qac,qad,qaJ,qaf,qag,qal,qam,qah,qap,qaK,qar,qas,qai] [1,8,4,2,2,9,9,2,1,1,4,6,6,2,2],_c [qak,qay,qaa,qab,qac,qad,qaN,qaJ,qaf,qag,qal,qam,qah,qap,qar,qaA,qas] [2,16,2,2,12,4,2,2,19,19,4,2,3,8,12,6,4],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qam,qah,qap,qar,qaA,qas,qaU] [1,8,2,2,8,2,2,10,10,2,1,2,6,7,4,4,1],_c [qak,qay,qaa,qab,qad,qaN,qaf,qag,qal,qaC,qam,qao,qap,qaE,qas,qaU,qaV] [18,144,114,64,14,36,144,144,58,50,29,11,76,50,40,2,11],_c [qaa,qab,qad,qal,qaS,qap,qaW,qaE,qaX,qaY,qas,qaU,qaZ] [6,6,2,10,1,4,1,2,4,2,4,2,1],_c [qak,qay,qac,qaB,qad,qaN,qaf,qag,qal,qam,qah,qap,qaA,qas,qa0,qa1] [1,8,24,16,2,2,17,17,2,1,2,6,4,4,7,6],_c [qak,qay,qac,qad,qaN,qaf,qag,qal,qam,qah,qap,qaE,qaY,qaA,qas,qa2,qa3] [4,32,20,8,8,27,27,32,4,5,12,6,6,10,4,16,10],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qam,qah,qap,qaE,qaX,qaY,qaA,qa4] [2,16,8,8,12,4,4,19,19,16,2,3,4,2,4,2,6,4],_c [qak,qay,qaa,qab,qac,qad,qa5,qaN,qaf,qag,qal,qa6,qam,qah,qap,qa7,qaA,qas] [1,8,6,6,8,2,6,2,6,6,2,4,1,2,6,6,4,4],_c [qak,qay,qaa,qab,qac,qad,qaN,qaJ,qaf,qag,qal,qam,qah,qap,qaG,qaY,qaA,qas] [2,16,14,11,12,4,2,2,7,19,16,2,3,8,3,3,6,4],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qaC,qah,qa8,qap,qaH,qaY,qaA,qas] [8,48,40,38,20,3,8,25,31,12,2,7,4,24,3,1,14,12],_c [qak,qay,qaa,qaB,qad,qaN,qaf,qag,qal,qaC,qam,qaD,qap,qaE,qaF,qas,qat,qa9,qar] [1,8,10,12,2,2,5,5,2,10,1,3,4,10,6,2,11,11,6],_c [qak,qay,qaa,qab,qad,qaN,qag,qal,qaC,qam,qan,qap,qaG,qas,qat,qa9,qar] [2,16,16,10,4,4,16,4,3,2,4,8,3,4,8,8,12],_c [qak,qay,qaa,qab,qae,qag,qaC,qaO,qaS,qap,qaH,qas,qat,qau,qa9,qar] [1,8,10,6,2,8,4,2,1,4,4,2,3,2,5,4],_c [qak,qay,qaf,qag,qal,qam,qaO,qao,qap,qaF,qas,qai,qau,qba,qar] [1,8,8,8,6,3,2,2,4,1,2,1,6,4,10],_c [qak,qay,qac,qad,qaf,qag,qal,qam,qan,qah,qap,qas,qai,qaQ,qar] [2,16,4,4,12,15,4,2,3,1,8,4,2,2,12],_c [qak,qac,qad,qaN,qaf,qag,qal,qam,qbb,qah,qap,qaq,qas,qai,qaR,qar] [2,4,4,16,17,23,4,2,6,1,8,16,4,2,6,12],_c [qaa,qab,qaJ,qaf,qag,qax,qaR] [2,2,2,1,1,2,1],_c [qaa,qaB,qaN,qaf,qag,qaC,qaD,qaE,qaz,qaF,qaR] [1,4,4,1,1,1,1,1,1,2,2],_c [qak,qay,qaa,qaB,qad,qaN,qag,qal,qaC,qam,qaD,qap,qaG,qaz,qaF,qas,qai,qar] [13,104,50,16,26,26,100,26,25,13,4,52,25,60,11,26,3,78],_c [qak,qay,qaa,qaN,qaf,qag,qaC,qaO,qaS,qap,qaH,qaz,qas,qaT,qau,qar] [2,16,3,3,10,16,3,1,2,8,3,6,4,4,3,8],_c [qaN,qaI,qaR] [2,1,1],_c [qaK,qaF,qai] [2,1,1],_c [qar,qbc] [1,1],_c [qar,qbc] [1,1],_c [qak,qaa,qac,qad,qaf,qag,qal,qaC,qam,qah,qap,qaE,qaY,qas,qai,qaq,qbd,qbc] [8,12,4,16,65,65,88,12,8,1,32,30,18,16,2,64,16,24],_c [qaa,qbe,qbf,qaw,qbg] [2,1,2,1,2],_c [qak,qaa,qaJ,qaf,qag,qal,qaC,qam,qap,qaE,qbh,qaY,qas,qaq,qaw,qbg] [4,6,4,37,37,32,6,4,16,12,8,6,8,32,5,6],_c [qak,qaa,qab,qad,qaC,qaS,qap,qaW,qaE,qaX,qas,qaq,qaw,qbg,qbc,qbi] [1,22,6,14,16,6,4,5,16,10,2,8,4,6,16,6],_c [qaB,qaf,qag,qal,qam,qao,qaD,qbj,qaX,qaF,qaw,qbg,qbc,qbk] [4,2,2,6,1,1,1,2,4,2,1,2,2,1],_c [qak,qaM,qaa,qac,qad,qaN,qal,qaC,qam,qah,qap,qaE,qaY,qas,qai,qaq,qaP] [2,37,3,4,4,38,16,3,2,1,8,6,3,4,2,16,17],_c [qak,qaM,qaa,qac,qad,qaN,qag,qal,qaC,qam,qan,qah,qap,qaG,qaY,qas,qai,qaq] [2,1,5,8,4,4,18,16,1,2,2,2,8,4,3,4,4,16],_c [qak,qaa,qbl,qae,qag,qaC,qan,qaO,qaS,qap,qaW,qaH,qbm,qaY,qas,qaq,qa9,qbc] [32,92,7,10,256,92,30,64,74,128,68,113,26,21,64,256,148,92],_c [qak,qad,qa5,qaN,qag,qal,qa6,qam,qan,qap,qa7,qas,qaq,qbc] [1,2,8,2,2,2,6,1,2,6,8,4,8,2],_c [qak,qaM,qaB,qad,qae,qaN,qal,qam,qao,qa8,qap,qbm,qas,qaq,qba,qbc] [10,6,16,2,2,4,22,1,9,8,24,2,12,48,18,14],_c [qak,qaa,qab,qac,qae,qbn,qag,qam,qan,qah,qbo,qap,qas,qai,qau,qbp,qbq,qbc] [2,304,304,192,120,16,1,2,1,53,4,8,4,106,224,364,16,76],_c [qaq,qbq] [1,1],_c [qaa,qab,qac,qaf,qag,qah,qax,qai] [2,2,4,1,1,1,2,2],_c [qaa,qab,qaf,qag,qaz,qbr] [2,2,1,1,2,1],_c [qak,qay,qaa,qaB,qad,qaN,qal,qaC,qam,qaD,qap,qaE,qaY,qaF,qas,qbq,qbs] [2,57,13,40,4,4,16,13,2,10,8,16,3,20,4,41,6],_c [qaq,qbq] [1,1],_c [qaa,qab,qal,qaG,qbt,qaY,qbc] [4,3,4,1,4,1,4],_c [qak,qay,qaa,qab,qad,qaN,qal,qam,qan,qap,qaG,qbu,qaY,qas,qbs] [2,16,12,9,4,4,16,2,3,8,3,15,3,4,1],_c [qaq,qbq] [1,1],_c [qak,qay,qaa,qaB,qbl,qae,qaN,qal,qaC,qaD,qap,qaH,qbm,qbt,qaY,qaF,qas,qbv,qbq] [2,87,19,64,15,2,4,12,19,16,8,21,2,42,2,32,4,36,71],_c [qak,qay,qaa,qaB,qbl,qae,qaN,qal,qaC,qam,qaD,qap,qaH,qbm,qbu,qaY,qaF,qas,qbv] [20,160,48,72,5,26,40,132,48,6,18,80,71,14,142,23,36,40,76],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qac,qad,qbn,qal,qaC,qam,qah,qap,qaE,qaY,qas,qai,qbq,qaQ] [2,37,3,4,4,30,16,3,2,1,8,6,3,4,2,21,17],_c [qak,qay,qaa,qad,qbn,qag,qal,qam,qap,qaG,qbw,qaX,qaY,qas,qbq,qaQ] [1,15,1,2,10,2,8,1,4,1,2,2,1,2,7,6],_c [qak,qay,qaa,qbn,qag,qal,qaC,qap,qaW,qaH,qbm,qbw,qaY,qas,qau,qbq,qaQ] [6,89,5,60,12,24,5,24,6,8,12,4,3,12,8,41,36],_c [qak,qay,qa5,qbn,qag,qal,qap,qaW,qbm,qbx,qaX,qas,qau,qbq,qaQ] [1,10,8,6,4,4,4,1,2,4,2,2,4,2,4],_c [qak,qay,qaa,qab,qad,qa5,qbn,qag,qal,qa6,qam,qan,qap,qa7,qas,qaQ] [1,8,2,2,2,6,2,2,2,4,1,2,6,6,4,2],_c [qaN,qaI,qaR] [2,1,1],_c [qaK,qaF,qai] [2,1,1],_c [qaa,qab,qbn,qaf,qag,qby] [2,2,2,1,1,1],_c [qak,qad,qa5,qaN,qag,qal,qan,qah,qa8,qap,qaW,qbz,qaq,qbA,qas,qai,qau,qbc] [10,8,40,16,61,16,11,1,2,36,19,25,72,5,18,2,4,12],_c [qak,qa5,qaN,qag,qal,qan,qap,qaW,qbz,qbt,qaq,qbA,qas,qau,qbc] [1,6,2,8,2,1,4,3,4,1,8,1,2,2,2],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qak,qay,qaa,qaB,qa5,qaN,qal,qaC,qaD,qap,qaW,qaE,qbz,qbt,qaz,qbA,qaF,qas,qau,qbc] [1,8,9,32,30,2,2,9,8,4,15,9,16,32,9,1,16,2,2,26],_c [qak,qay,qaa,qaB,qa5,qaN,qal,qaC,qaD,qap,qaW,qaG,qbz,qbt,qaz,qbA,qaF,qas,qau,qbc] [1,8,18,32,30,2,2,9,8,4,15,9,16,68,18,1,16,2,2,26],_c [qak,qay,qaa,qaB,qa5,qae,qaN,qal,qaC,qaD,qap,qaW,qaH,qbz,qbt,qaz,qaF,qas,qau,qbc] [6,48,57,192,190,53,12,12,57,48,24,89,57,95,304,59,96,12,16,154]]
private theorem _k0:FQ.YKv 22 _c0=true:=by decide +kernel
@[reducible] private noncomputable def _c1:List FQ.C:=[_c [qak,qay,qa5,qaN,qal,qan,qap,qaW,qbz,qbt,qaI,qbA,qas,qau,qbc] [1,8,14,2,2,1,4,7,8,17,8,1,2,2,10],_c [qaK,qaF,qai] [2,1,1],_c [qak,qay,qaa,qab,qa5,qaN,qal,qan,qap,qaW,qbz,qbu,qbA,qas,qau,qbc] [2,16,14,14,10,4,4,2,8,5,7,16,2,4,4,2],_c [qak,qaa,qac,qaN,qag,qal,qan,qbe,qah,qap,qaW,qbz,qaq,qbC,qas,qai,qbc] [2,4,4,4,15,4,1,2,1,8,6,8,16,2,4,2,4],_c [qak,qaa,qac,qaN,qaf,qag,qal,qan,qah,qap,qaW,qbz,qaq,qbC,qas,qai,qbc] [2,4,4,4,2,17,4,1,1,8,6,8,16,2,4,2,4],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qak,qay,qaa,qaB,qa5,qaN,qal,qaC,qaD,qap,qaW,qaE,qbz,qbt,qaz,qbC,qaF,qas,qbc] [2,16,21,64,50,4,4,17,16,8,31,17,33,64,19,2,32,4,54],_c [qak,qay,qaa,qaB,qad,qaN,qal,qaC,qam,qaD,qap,qaG,qbt,qaz,qaY,qaF,qas,qbc] [6,48,176,192,12,12,260,57,6,48,24,119,476,120,62,96,12,212],_c [qak,qay,qaa,qaB,qa5,qae,qaN,qal,qaC,qaD,qap,qaW,qaH,qbz,qbt,qaz,qaF,qas,qau,qbc] [6,48,57,192,190,53,12,12,57,48,24,89,57,95,304,59,96,12,16,154],_c [qak,qay,qaa,qac,qa5,qaN,qal,qan,qah,qap,qaW,qbz,qbt,qaI,qbC,qas,qai,qbc] [2,16,4,4,18,4,4,1,1,8,15,17,33,17,2,4,2,22],_c [qaK,qaF,qai] [2,1,1],_c [qak,qay,qaa,qab,qac,qaN,qaf,qal,qan,qah,qap,qaW,qbz,qbu,qbC,qas,qai,qbc] [2,16,20,16,4,4,2,4,1,1,8,6,8,17,2,4,2,4],_c [qak,qay,qaa,qab,qad,qaN,qaf,qag,qal,qa6,qam,qan,qap,qbD,qas] [2,16,12,12,1,4,4,8,4,8,2,4,12,3,8],_c [qak,qay,qac,qad,qaN,qaf,qag,qal,qa6,qam,qan,qah,qbE,qai,qbF,qar] [2,16,12,4,4,10,11,4,8,2,1,3,4,6,12,12],_c [qar,qbc] [1,1],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qad,qaN,qaf,qag,qal,qa6,qaC,qam,qaE,qaY,qbE,qbF,qbc] [2,16,1,4,4,8,8,32,8,1,2,8,7,4,27,16],_c [qak,qay,qaa,qac,qad,qaN,qag,qal,qa6,qam,qah,qaG,qbw,qaY,qbE,qai,qbF] [2,16,3,12,4,4,11,16,8,2,3,3,1,3,4,6,21],_c [qak,qay,qac,qad,qaN,qbG,qag,qal,qa6,qah,qa8,qap,qaW,qbx,qbA,qbE,qai,qbF] [88,512,100,20,80,1,37,80,236,49,48,20,8,38,36,108,98,628],_c [qak,qay,qaa,qac,qad,qaN,qag,qal,qa6,qam,qah,qbH,qap,qaG,qbx,qaY,qbC,qbE,qai,qbF] [10,80,7,28,8,8,18,32,36,6,10,4,4,3,8,3,2,16,20,105],_c [qak,qay,qaa,qaN,qag,qal,qa6,qaC,qbI,qan,qah,qa8,qaW,qaH,qbE,qai,qau,qbF,qbc] [146,816,3,116,184,116,148,3,65,48,44,88,30,68,204,88,8,965,92],_c [qak,qay,qac,qad,qaN,qaf,qal,qa6,qam,qah,qap,qbw,qbD,qbE,qai,qbF] [6,48,32,3,12,4,12,56,6,8,4,4,9,8,16,68],_c [qak,qay,qac,qad,qaN,qbG,qag,qal,qa6,qah,qa8,qap,qaW,qbx,qbA,qbE,qai,qbF] [88,512,100,20,80,1,37,80,236,49,48,20,8,38,36,108,98,628],_c [qak,qay,qaa,qac,qad,qaN,qag,qal,qa6,qam,qah,qa8,qap,qbx,qbD,qbC,qbE,qai,qbF] [38,240,12,104,11,44,18,44,160,6,34,16,12,24,13,6,48,68,320],_c [qak,qac,qad,qaJ,qaf,qag,qal,qa6,qam,qan,qah,qaq,qbE,qai,qbJ,qar] [2,4,4,4,8,9,4,8,2,1,1,16,4,2,8,12],_c [qaa,qab,qac,qaf,qag,qah,qax,qai] [2,2,4,1,1,1,2,2],_c [qak,qay,qaa,qab,qad,qaN,qaf,qag,qal,qa6,qaC,qam,qaE,qaz,qbE,qar] [2,16,7,6,4,4,8,8,4,8,1,2,1,7,4,12],_c [qak,qay,qaa,qab,qad,qaN,qaf,qag,qal,qaC,qbI,qam,qaG,qaz,qbE,qar] [2,16,8,4,4,4,4,16,4,1,2,2,3,8,4,12],_c [qak,qay,qaa,qab,qaN,qaf,qag,qal,qa6,qaC,qbI,qam,qaH,qaz,qbE,qau,qar] [6,48,16,13,12,20,28,12,20,3,1,6,4,16,12,16,36],_c [qak,qay,qac,qad,qaN,qag,qal,qa6,qam,qan,qah,qaI,qbE,qai,qbJ,qar] [2,16,12,4,4,1,4,8,2,1,3,10,4,6,8,12],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qa6,qam,qah,qaK,qbK,qai,qar] [1,8,4,4,8,2,2,8,8,2,2,1,2,4,2,4,6],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qam,qah,qaK,qbL,qbE,qai,qar] [1,8,2,2,8,2,2,10,10,2,1,2,6,4,2,4,6],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qa6,qam,qah,qbM,qbE,qai,qar] [1,8,8,8,8,2,2,4,4,2,6,1,2,2,2,4,6],_c [qar,qbc] [1,1],_c [qaa,qab,qbn,qaf,qag,qby] [2,2,2,1,1,1],_c [qak,qaa,qab,qac,qae,qa6,qah,qbo,qa8,qaW,qbE,qai,qbB,qau,qbp,qbc] [3,216,216,154,88,8,42,2,2,1,4,84,4,166,268,48],_c [qaa,qbf,qbJ] [1,1,1],_c [qar,qbc] [1,1],_c [qak,qaN,qaf,qag,qal,qa6,qam,qan,qbh,qaX,qbE,qbJ,qaq] [1,2,2,4,8,4,1,2,2,6,2,2,8],_c [qaq,qbq] [1,1],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qak,qay,qaa,qaB,qaN,qal,qaC,qam,qaD,qaE,qbh,qaz,qaX,qbN,qbE,qaF,qbJ] [1,8,11,32,2,8,11,1,8,11,2,9,6,4,2,16,28],_c [qak,qay,qaa,qab,qac,qaN,qaf,qag,qal,qa6,qam,qah,qbh,qaX,qbE,qaA] [1,8,6,6,8,2,6,6,8,4,1,2,2,6,2,4],_c [qaa,qab,qal,qaC,qaG,qaX,qbc,qbt] [4,2,4,1,1,4,4,4],_c [qak,qay,qaa,qab,qbl,qaN,qag,qal,qa6,qaC,qam,qaH,qaX,qbE,qbO] [1,8,6,4,4,2,4,8,4,2,1,2,6,2,1],_c [qak,qay,qaa,qac,qaN,qal,qaC,qam,qah,qaE,qbh,qaI,qaX,qbN,qbE,qbJ,qbP] [1,8,2,4,2,8,2,1,1,2,2,9,6,4,2,14,2],_c [qak,qay,qaa,qac,qaN,qal,qaC,qbI,qam,qah,qaG,qbh,qaI,qaX,qbE,qai,qbJ,qbt] [1,8,5,8,2,8,2,1,1,2,3,2,10,6,2,4,11,12],_c [qak,qay,qaa,qbl,qaN,qal,qa6,qaC,qam,qaH,qaI,qaX,qbE,qbJ,qbO,qbt] [1,8,2,4,2,8,4,2,1,2,4,6,2,4,1,4],_c [qal,qaK,qaX,qbc] [1,1,1,1],_c [qak,qay,qaa,qab,qac,qaN,qal,qa6,qam,qah,qap,qbh,qaX,qbM,qai,qbP] [1,8,12,12,8,2,8,10,1,2,2,2,6,8,3,1],_c [qak,qay,qaa,qab,qaJ,qaf,qag,qal,qa6,qam,qbh,qbE,qbB,qbc,qbQ] [1,8,2,2,4,1,1,2,6,1,2,2,1,2,2],_c [qak,qaa,qab,qac,qa5,qaN,qal,qa6,qam,qah,qbh,qa7,qbE,qai,qaq,qbP] [1,4,4,8,6,2,2,10,1,2,2,6,2,3,8,1],_c [qaq,qbq] [1,1],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qaN,qaz,qbR] [1,1,1],_c [qac,qaN,qah,qaI,qai,qbR] [4,2,1,1,2,2],_c [qaa,qab,qac,qa5,qaN,qa6,qah,qaK,qa7,qai,qbR,qbS] [9,9,12,4,6,3,3,1,4,6,6,1],_c [qak,qay,qaa,qaB,qa5,qal,qaC,qbI,qam,qaD,qaE,qbh,qa7,qbE,qbB,qaF,qbT,qbJ] [6,48,37,136,36,12,37,15,6,34,52,12,36,12,14,68,40,125],_c [qak,qay,qaa,qab,qac,qa5,qal,qa6,qbI,qam,qah,qaE,qbh,qa7,qbE,qbB,qaA,qbT] [18,144,144,144,36,108,36,148,8,18,9,8,36,108,36,5,18,46],_c [qak,qay,qaa,qab,qa5,qal,qa6,qaC,qbI,qam,qaG,qbh,qa7,qbE,qbB,qbT,qbt] [4,32,32,25,24,8,28,2,3,4,5,8,24,8,4,16,20],_c [qak,qay,qaa,qab,qbl,qa5,qal,qa6,qaC,qbI,qam,qaH,qa7,qbE,qbT,qbO,qbt] [2,16,16,15,2,12,4,16,1,1,2,2,12,4,4,1,4],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qaB,qaN,qal,qaC,qbI,qam,qaD,qaE,qbh,qaX,qbE,qai,qbJ,qbU] [1,8,19,32,2,8,19,1,1,8,20,2,6,2,18,9,34],_c [qak,qay,qaB,qa5,qaN,qal,qbI,qam,qan,qaD,qaE,qbh,qa7,qbE,qai,qbJ,qbt,qbU] [4,32,128,24,8,8,10,4,35,32,10,8,24,8,2,100,35,66],_c [qaa,qab,qaC,qaG,qai,qbt,qbU] [4,2,1,1,2,4,2],_c [qak,qay,qaa,qaB,qbl,qae,qaN,qal,qaC,qbI,qam,qaD,qbo,qaH,qbE,qbJ,qbO,qbt,qbU] [44,256,164,652,524,4,28,76,164,44,44,148,12,208,88,588,93,416,296],_c [qbh,qbv,qbV] [4,4,1],_c [qar,qbc] [1,1],_c [qbW,qaa,qab,qad,qaC,qaS,qaW,qaE,qbX,qbc,qbi,qbY] [4,6,4,2,2,1,1,2,2,2,1,2],_c [qaB,qaf,qag,qal,qam,qao,qaD,qbj,qaX,qaF,qbJ,qbc,qbk] [4,1,1,6,1,1,1,2,4,2,2,2,1],_c [qak,qaa,qab,qac,qad,qaN,qaf,qag,qal,qam,qah,qaX,qbN,qbE,qaA,qbZ,qbX] [1,2,2,8,2,2,14,14,4,1,2,2,4,2,4,4,4],_c [qak,qaa,qab,qad,qaN,qaf,qag,qal,qa6,qaC,qam,qaE,qaX,qbE,qb0,qbX] [1,14,10,2,2,8,8,16,4,4,1,4,14,2,8,4],_c [qaq,qav,qb1] [2,1,1],_c [qaJ,qax,qbB,qav] [2,2,1,1],_c [qaa,qaB,qaC,qaD,qaE,qaz,qaF,qav,qbJ] [1,4,1,1,1,1,2,1,2],_c [qak,qay,qaa,qab,qac,qad,qaN,qaf,qag,qal,qa6,qam,qah,qaX,qbE,qaA] [1,8,6,6,8,2,2,6,6,8,4,1,2,6,2,4],_c [qaI,qav] [1,1],_c [qal,qaK,qaX,qbc] [1,1,1,1],_c [qak,qay,qaa,qac,qad,qaN,qal,qaC,qbI,qam,qah,qaE,qaX,qbE,qaL,qbJ,qbP] [1,8,1,4,2,2,8,1,1,1,1,2,6,2,9,13,2],_c [qak,qay,qaa,qaB,qad,qaN,qal,qaC,qbI,qam,qan,qaD,qaE,qaX,qbE,qbJ,qbt,qbU] [1,8,1,32,2,2,8,1,1,1,9,8,2,6,2,27,9,16]]
private theorem _k1:FQ.YKv 22 _c1=true:=by decide +kernel
@[reducible] private noncomputable def _c2:List FQ.C:=[_c [qak,qay,qaa,qab,qad,qaN,qaf,qag,qa6,qaC,qam,qaE,qaX,qbE,qbc,qb2] [1,8,14,10,2,2,4,4,4,4,1,4,14,2,8,16],_c [qaa,qab,qal,qaC,qaG,qaX,qbc,qbt] [4,2,4,1,1,4,4,4],_c [qak,qay,qaa,qab,qaN,qag,qal,qa6,qaC,qam,qaH,qbj,qaX,qbE,qbO] [1,8,6,4,2,4,8,4,2,1,2,4,6,2,1],_c [qak,qay,qaa,qab,qad,qaN,qal,qa6,qam,qan,qb3,qa7,qbN,qbE,qbc,qbt] [1,8,10,10,2,2,2,8,1,2,10,10,6,2,4,2],_c [qak,qay,qaa,qab,qad,qaN,qal,qa6,qan,qaW,qbN,qbE,qbV,qb4,qbc,qbt] [2,16,20,20,24,4,4,16,4,18,12,4,5,20,28,4],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qab,qaB,qad,qag,qam,qan,qaS,qah,qbo,qaX,qbE,qai,qbB,qb5,qa9,qbt] [17,72,140,140,20,10,2,63,31,22,5,8,18,34,10,3,68,44,29],_c [qak,qay,qaa,qab,qaN,qa6,qam,qan,qaS,qb3,qa7,qbN,qbE,qau,qbv,qb5,qa9,qbt] [1,8,12,12,2,8,6,3,1,16,16,6,2,4,2,6,2,3],_c [qak,qay,qaa,qab,qac,qad,qaf,qag,qam,qaS,qah,qbo,qbN,qbE,qai,qbB,qb5,qba,qb6] [17,72,142,142,68,10,24,24,54,13,27,8,18,34,10,3,50,18,44],_c [qak,qaa,qab,qaB,qae,qal,qa6,qam,qao,qaD,qbo,qbE,qbB,qbv,qav,qb7] [2,16,16,74,2,34,8,18,16,16,2,4,3,22,45,32],_c [qak,qay,qaB,qad,qaN,qal,qao,qaD,qaW,qbm,qbN,qbE,qai,qaL,qbJ,qba,qb7] [1,8,4,2,2,8,3,1,2,6,4,2,1,7,10,3,3],_c [qaa,qab,qaW,qbz,qb3,qbc,qbt] [2,2,1,1,2,2,2],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qab,qac,qad,qaN,qal,qa6,qam,qan,qah,qaX,qbM,qbE,qai,qbt] [3,24,34,34,16,6,6,24,28,3,2,4,18,16,6,8,2],_c [qak,qay,qaa,qab,qad,qaN,qal,qa6,qbI,qam,qaE,qb3,qa7,qbM,qbE,qbc] [1,8,18,18,2,2,2,8,4,1,4,18,18,2,2,12],_c [qaa,qab,qbI,qaG,qb3,qa7,qbc,qbt] [4,3,1,1,4,4,4,4],_c [qak,qay,qaa,qab,qaN,qal,qa6,qbI,qam,qaH,qb3,qa7,qbM,qbE,qbv,qbc,qbt] [1,8,10,10,2,2,8,2,1,2,10,10,2,2,4,4,4],_c [qaa,qab,qag,qav,qb8] [2,2,1,1,1],_c [qar,qbc] [1,1],_c [qak,qad,qaN,qag,qal,qa6,qam,qan,qaq,qaX,qbE,qaL,qbJ] [1,2,2,2,8,4,1,2,8,6,2,2,6],_c [qak,qad,qa5,qaN,qag,qal,qa6,qam,qan,qaq,qa7,qbN,qbE,qaL,qbJ] [1,2,6,2,2,2,4,1,2,8,6,6,2,2,6],_c [qar,qbc] [1,1],_c [qak,qaa,qab,qac,qad,qaN,qag,qal,qa6,qam,qan,qah,qap,qaq,qaX,qbM,qai] [1,2,2,4,2,2,1,8,8,1,1,1,2,8,6,6,2],_c [qak,qac,qad,qa5,qaN,qal,qbI,qam,qah,qaE,qaq,qa7,qbM,qbE,qai,qaL,qbJ] [2,4,4,12,4,4,6,2,1,6,16,12,4,4,2,17,34],_c [qak,qab,qad,qa5,qaN,qal,qa6,qbI,qam,qaG,qaq,qb9,qa7,qbM,qbE,qbJ] [1,3,2,6,2,2,8,1,1,1,8,4,6,2,2,2],_c [qca,qb9] [1,1],_c [qak,qab,qac,qad,qal,qa6,qbI,qam,qan,qah,qa8,qap,qaG,qaq,qa7,qbA,qcb,qbE,qai] [28,25,40,8,32,88,7,4,4,16,12,8,7,176,36,18,32,36,32],_c [qak,qaa,qab,qac,qad,qaN,qag,qal,qa6,qam,qah,qap,qaq,qca,qa7,qbC,qbM,qai] [4,28,14,36,2,8,5,8,36,4,9,8,32,8,24,3,4,18],_c [qak,qac,qae,qaN,qag,qal,qbI,qah,qa8,qap,qaW,qaH,qaq,qbM,qai,qbv,qaL,qbJ] [22,4,10,20,48,20,24,7,12,32,2,24,128,64,14,10,15,22],_c [qbt,qb8] [1,1],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qab,qac,qad,qaN,qal,qbI,qam,qan,qah,qcc,qbu,qaY,qbE,qai,qaL] [4,32,6,6,4,8,8,32,4,4,2,1,10,22,6,8,2,11],_c [qak,qay,qaa,qab,qac,qad,qaN,qal,qbI,qam,qan,qah,qcc,qbu,qbD,qbE,qai,qaL] [4,32,6,6,4,2,8,8,10,4,2,1,10,22,6,8,2,11],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qab,qad,qaN,qal,qbI,qam,qan,qaG,qbu,qaX,qbE,qaL] [1,8,2,1,2,2,8,1,1,2,1,6,6,2,2],_c [qak,qay,qaa,qab,qa5,qaN,qal,qbI,qam,qaG,qbu,qa7,qbA,qbK,qbv] [1,8,6,4,2,2,2,2,1,2,8,6,2,2,2],_c [qak,qay,qaa,qab,qad,qa5,qaN,qal,qaC,qam,qan,qaG,qbu,qa7,qbL,qbE,qbc] [2,16,16,10,4,16,4,4,3,2,4,3,16,16,24,4,4],_c [qak,qay,qaa,qab,qac,qad,qa5,qaN,qal,qbI,qam,qah,qaG,qcd,qbu,qa7,qbA,qbM,qbE,qai] [5,40,54,41,24,6,14,10,10,13,5,6,13,2,46,30,4,2,10,12],_c [qak,qay,qaa,qac,qaB,qad,qaN,qal,qbI,qam,qaG,qce,qbu,qa7,qbA,qbM,qbE,qcf] [2,16,1,11,11,1,4,4,6,2,6,3,16,12,3,4,4,5],_c [qak,qay,qaa,qab,qac,qad,qaN,qbG,qal,qbI,qam,qan,qah,qap,qaG,qbu,qa7,qbA,qai,qcg] [4,32,40,26,16,2,8,3,8,8,4,1,4,8,8,36,24,6,8,6],_c [qak,qay,qaa,qab,qac,qad,qa5,qaN,qal,qbI,qam,qah,qaG,qbu,qa7,qbC,qbE,qai] [2,16,24,17,12,2,4,4,4,5,2,3,5,19,12,1,4,6],_c [qak,qaM,qay,qaa,qaB,qad,qaN,qaJ,qaf,qag,qan,qaS,qch,qap,qas,qci,qcj] [6,10,48,48,4,56,6,2,15,30,15,6,2,24,12,32,12],_c [qak,qay,qaa,qaJ,qaf,qag,qan,qaO,qck,qaS,qap,qas,qcl,qcm,qcj] [10,76,80,4,25,50,25,14,2,10,40,20,132,58,20],_c [qak,qaM,qay,qcn,qaJ,qag,qal,qam,qan,qaD,qap,qar,qas,qco,qcp,qcq] [2,24,16,24,4,3,4,2,3,13,8,12,4,28,52,2],_c [qak,qay,qaB,qaN,qaf,qag,qal,qam,qan,qah,qap,qar,qas,qcr,qcq] [2,16,4,4,14,17,4,2,3,1,8,12,4,8,2],_c [qcs,qco,qct,qbP,qcu,qcv] [2,1,2,2,1,1],_c [qak,qaM,qay,qaB,qaN,qaJ,qag,qan,qaS,qaD,qap,qar,qas,qbU,qcv] [4,32,32,44,4,4,21,21,4,11,16,16,8,22,4],_c [qak,qaM,qay,qad,qaN,qaJ,qaf,qag,qal,qam,qao,qap,qar,qas,qcw] [2,4,16,10,2,2,16,16,10,5,3,8,18,4,3],_c [qak,qay,qaB,qad,qbn,qaJ,qaf,qag,qan,qaS,qaD,qap,qar,qas,qco,qcx] [6,48,4,12,8,20,38,47,9,6,1,24,36,12,2,12],_c [qak,qay,qaa,qaB,qbl,qaN,qaf,qag,qal,qaC,qam,qaD,qap,qaE,qas,qco,qcy,qcz] [1,8,10,12,4,2,5,5,2,10,1,3,4,10,2,6,6,34],_c [qak,qay,qbl,qcn,qaJ,qaf,qag,qal,qam,qap,qaE,qaY,qas,qcy,qaK] [3,24,4,4,6,24,24,14,3,12,2,2,6,10,18],_c [qak,qay,qaa,qaB,qad,qaN,qaf,qag,qal,qaC,qaS,qaD,qap,qaE,qaY,qas,qco,qcz,qcA] [2,16,32,44,8,4,5,5,8,32,2,11,8,34,2,4,22,108,2],_c [qak,qay,qaB,qad,qcn,qaJ,qaf,qag,qal,qaS,qaD,qap,qaE,qaY,qas,qco,qaK,qcA] [6,48,4,24,20,12,47,47,24,6,1,24,6,6,12,2,60,6],_c [qak,qaM,qay,qaN,qaJ,qaf,qag,qal,qam,qao,qap,qas,qar,qcB,qcC] [2,4,16,2,2,16,16,10,5,3,8,4,20,2,3],_c [qak,qay,qaB,qaN,qaJ,qal,qam,qao,qaD,qap,qaE,qaY,qas,qco,qbc,qcB,qcC] [6,48,192,10,2,430,15,9,48,24,100,100,12,96,340,6,9],_c [qak,qaM,qay,qaa,qad,qaJ,qag,qal,qaC,qan,qaS,qap,qaG,qaY,qas,qcj,qcD] [2,4,16,20,8,4,16,8,1,4,2,8,3,2,4,4,2],_c [qak,qaM,qay,qaa,qaB,qad,qaN,qal,qaC,qam,qaD,qap,qaG,qbw,qaY,qas,qco,qcE] [2,47,16,7,64,4,4,16,2,2,16,8,5,20,3,4,70,38],_c [qak,qaM,qay,qaa,qaB,qa5,qaN,qag,qan,qaO,qaS,qah,qbo,qap,qaG,qbx,qaY,qas,qcE,qcj,qcF] [92,148,608,740,52,904,20,471,3,84,92,7,16,368,4,452,4,184,14,184,89],_c [qak,qaM,qaa,qaJ,qag,qal,qaC,qan,qaS,qap,qaG,qaq,qaY,qas,qcv] [2,4,4,4,16,8,1,4,2,8,3,16,2,4,2],_c [qak,qaM,qay,qaa,qaB,qaJ,qag,qal,qaC,qaS,qaD,qap,qaG,qcG,qaY,qas,qcH,qcv] [2,20,16,4,16,4,12,8,1,2,4,8,3,16,2,4,8,2],_c [qak,qay,qaa,qaB,qcn,qaJ,qal,qaC,qan,qaS,qaD,qap,qaG,qbu,qaY,qas,qcH,qcv] [4,32,8,12,12,8,16,2,5,4,3,16,6,29,4,8,6,4],_c [qak,qaM,qay,qad,qaN,qaJ,qaf,qag,qal,qam,qao,qap,qar,qas,qcw] [2,4,16,10,2,2,16,16,10,5,3,8,18,4,3],_c [qak,qay,qaa,qaB,qad,qaN,qaf,qag,qal,qam,qao,qaD,qap,qaG,qaX,qaY,qas,qcH,qcw] [21,168,30,32,142,42,40,160,368,71,50,8,84,30,106,30,42,16,50],_c [qak,qaM,qay,qaB,qad,qa5,qaJ,qag,qcs,qal,qam,qan,qaD,qap,qa7,qas,qcH] [2,28,16,28,4,52,4,9,40,4,2,9,7,60,52,56,14],_c [qak,qaM,qay,qaa,qaf,qag,qal,qaC,qan,qaO,qck,qaS,qap,qaH,qaY,qas,qcI,qcj] [42,74,324,410,43,246,48,74,31,78,6,42,168,86,12,84,38,84],_c [qak,qaM,qay,qaB,qbl,qaN,qag,qcs,qal,qam,qan,qaD,qap,qbD,qas,qco] [2,20,16,24,3,4,10,16,4,2,10,6,36,7,32,12],_c [qaB,qbn,qaJ,qaf,qag,qaD,qco,qav] [4,2,2,2,2,1,2,3],_c [qbf,qa9,qcJ] [4,1,1],_c [qak,qay,qcn,qaJ,qaf,qag,qal,qaC,qam,qap,qaE,qbh,qar,qas,qbF,qa9,qcJ] [8,64,4,16,64,64,16,12,8,32,12,16,48,16,20,3,3],_c [qak,qay,qcn,qaJ,qaf,qag,qal,qaC,qam,qap,qaG,qbh,qar,qas,qbF,qa9,qcJ] [4,32,8,8,8,32,8,6,4,16,6,8,24,8,16,3,3],_c [qak,qay,qaJ,qaf,qag,qaC,qan,qaO,qaS,qap,qaH,qbh,qar,qas,qbF,qa9,qcJ] [16,128,16,68,128,20,20,16,16,64,20,20,64,32,64,37,5],_c [qak,qay,qaJ,qaf,qag,qal,qaC,qam,qan,qap,qaE,qbh,qas,qbF,qa9,qcJ,qar] [4,32,8,30,32,8,4,4,2,16,4,8,8,8,1,1,24],_c [qak,qay,qaB,qaN,qal,qaC,qam,qaD,qap,qaE,qbh,qaX,qas,qco,qbF,qa9,qcJ,qbc] [1,8,32,2,76,20,1,8,4,20,2,74,2,16,10,5,5,68],_c [qak,qay,qaN,qaJ,qag,qal,qaC,qam,qan,qap,qaG,qbh,qaX,qas,qbF,qa9,qcJ] [6,48,4,8,48,48,10,6,8,24,10,12,36,12,44,5,5],_c [qak,qay,qaJ,qag,qaC,qbb,qaO,qck,qaS,qap,qaH,qbh,qas,qbF,qa9,qcJ] [80,608,32,400,148,104,112,16,80,320,148,20,160,640,197,37],_c [qak,qaM,qay,qaB,qa5,qaN,qag,qcs,qal,qam,qan,qaD,qap,qbh,qa7,qas,qco] [1,10,8,12,14,2,5,8,2,1,5,3,18,2,14,16,6],_c [qak,qay,qad,qaN,qaJ,qaf,qag,qaC,qaS,qap,qaE,qas,qbF,qa9,qcJ,qcK,qcL] [8,64,64,4,28,56,56,20,8,32,20,16,28,21,5,8,32],_c [qak,qay,qad,qaJ,qag,qaC,qan,qaS,qap,qaG,qas,qbF,qa9,qcJ,qcK,qcL] [4,32,32,16,28,6,4,4,16,6,8,16,11,3,4,16],_c [qak,qay,qad,qaJ,qaf,qag,qaC,qan,qaO,qck,qaS,qap,qaH,qas,qbF,qa9,qcJ] [80,608,20,32,52,400,148,52,112,16,80,320,148,160,640,197,37],_c [qak,qay,qaB,qad,qbn,qag,qan,qaS,qaD,qch,qap,qas,qco,qbF,qa9,qcM,qcL] [14,112,32,152,24,35,35,14,3,10,56,28,6,156,28,16,96]]
private theorem _k2:FQ.YKv 22 _c2=true:=by decide +kernel
@[reducible] private noncomputable def _c3:List FQ.C:=[_c [qak,qaM,qay,qab,qaN,qaJ,qaf,qag,qal,qam,qao,qap,qbj,qar,qas,qcJ,qcN] [2,4,16,24,2,2,16,16,10,5,3,8,14,18,4,6,12],_c [qak,qaM,qay,qab,qaJ,qal,qam,qao,qap,qbj,qaX,qas,qco,qaL,qcJ,qbP,qcN] [1,18,8,8,2,12,2,1,4,4,8,2,5,8,2,5,4],_c [qak,qaM,qay,qaB,qad,qaN,qag,qal,qam,qan,qaD,qap,qaX,qas,qco,qbU] [1,10,8,12,2,2,5,8,1,5,3,4,6,2,2,4],_c [qak,qaM,qay,qaB,qad,qaN,qag,qcs,qal,qam,qan,qaD,qap,qb3,qa7,qas,qco] [1,10,8,12,2,2,5,8,2,1,5,3,18,14,14,16,6],_c [qak,qay,qad,qcs,qal,qam,qao,qah,qbH,qa8,qap,qas,qco,qaL,qbF,qba,qbP] [22,160,10,26,66,17,15,11,12,4,80,40,8,39,92,30,30],_c [qak,qay,qaB,qad,qag,qal,qam,qan,qaO,qao,qaD,qa8,qap,qas,qbF,qba,qbU] [6,32,20,4,5,12,2,5,4,4,3,4,16,8,12,8,6],_c [qak,qay,qaB,qad,qaJ,qag,qal,qam,qan,qaD,qap,qar,qas,qco,qaL,qbJ] [2,16,4,4,4,3,4,2,3,1,8,12,4,2,12,28],_c [qak,qay,qaB,qad,qaJ,qag,qal,qam,qan,qaD,qap,qaX,qas,qco,qaL,qbJ] [1,8,8,2,2,3,8,1,3,2,4,6,2,4,3,14],_c [qak,qay,qaB,qad,qa5,qaJ,qag,qal,qam,qan,qaD,qap,qa7,qas,qco,qaL,qbJ] [1,8,8,2,6,2,3,2,1,3,2,10,6,8,4,3,14],_c [qak,qaM,qad,qbn,qaJ,qaf,qag,qa6,qan,qaS,qaq,qbE,qar,qcA] [2,6,8,2,6,5,8,8,3,2,16,4,8,2],_c [qak,qay,qaB,qad,qaJ,qaf,qag,qa6,qan,qaS,qaD,qcG,qbE,qco,qar,qcA] [6,48,20,24,12,10,19,24,9,6,5,16,12,10,24,6],_c [qak,qay,qaB,qad,qbn,qaJ,qaf,qa6,qan,qaS,qaD,qbu,qbE,qco,qar,qcA] [6,48,20,24,16,28,10,24,9,6,5,19,12,10,24,6],_c [qak,qay,qaJ,qaf,qag,qal,qa6,qam,qao,qbK,qar,qcC] [1,8,2,6,6,4,2,2,1,2,8,1],_c [qak,qaM,qay,qaN,qaJ,qaf,qag,qal,qam,qan,qao,qbL,qbE,qar,qcC] [2,2,16,2,2,15,16,8,4,1,2,8,4,16,2],_c [qak,qay,qaB,qad,qbn,qaJ,qaf,qag,qal,qa6,qam,qaD,qbM,qbE,qco,qar] [3,24,8,6,10,16,4,4,6,18,3,2,6,6,4,18],_c [qar,qbc] [1,1],_c [qar,qbc] [1,1],_c [qak,qay,qaa,qaB,qad,qaN,qal,qa6,qaC,qbI,qam,qaD,qaE,qaX,qbE,qco,qbc] [11,88,146,208,22,22,584,36,146,2,11,52,148,562,22,104,496],_c [qak,qay,qaa,qaB,qad,qaN,qag,qal,qa6,qaC,qam,qaD,qaG,qbw,qaX,qbE,qco,qbc] [4,32,12,36,8,8,7,92,16,6,4,9,6,17,84,8,18,60],_c [qak,qay,qaa,qaB,qbl,qaJ,qag,qaC,qbI,qaO,qaS,qaD,qaW,qaH,qbw,qaX,qbE,qco,qa9,qbc] [31,248,112,216,67,34,194,112,31,28,136,54,105,143,92,210,62,108,272,296],_c [qak,qay,qaB,qad,qcn,qaJ,qal,qbI,qam,qan,qaD,qaE,qbw,qa7,qbE,qco,qbc,qcO] [12,96,384,24,8,24,24,196,12,3,96,196,3,736,24,192,1400,736],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qan,qbw,qaq,qa7,qbE,qbc,qcO] [4,4,8,4,8,8,32,4,1,1,32,16,8,8,16],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qaG,qbw,qbt,qa7,qbE,qco,qbc,qcO] [6,48,98,192,12,102,12,12,98,6,48,98,3,389,368,12,96,700,368],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qaG,qbw,qbu,qa7,qbE,qco,qbc,qcO] [54,432,104,172,108,140,108,108,104,54,43,104,27,389,200,108,86,76,200],_c [qak,qay,qaB,qcn,qaJ,qag,qa6,qbI,qck,qaS,qaD,qaH,qbw,qa7,qbE,qco,qa9,qbc,qcO] [154,1176,972,136,280,217,352,224,28,154,243,224,231,632,308,486,308,1208,632],_c [qak,qay,qaB,qad,qbn,qaJ,qag,qa6,qcP,qaS,qaD,qbx,qbE,qco,qa9,qbc,qcO] [1,8,4,1,3,5,3,4,1,1,1,3,2,2,2,2,6],_c [qa5,qar,qcQ] [1,1,1],_c [qa5,qar,qcQ] [1,1,1],_c [qak,qay,qaa,qaB,qad,qa5,qaN,qal,qa6,qaC,qam,qaD,qaE,qaX,qbK,qbE,qco,qcQ] [3,24,40,56,6,134,6,158,10,40,3,14,40,152,2,4,28,134],_c [qak,qay,qaa,qaB,qad,qa5,qaN,qag,qal,qa6,qaC,qam,qaD,qaG,qbw,qaX,qbE,qco,qcQ] [4,32,12,36,8,60,8,7,92,16,6,4,9,6,17,84,8,18,60],_c [qak,qay,qaa,qaB,qbl,qa5,qaN,qaJ,qag,qaC,qbI,qaS,qaD,qaW,qaH,qbw,qaX,qbK,qco,qa9,qcQ] [44,352,192,300,126,504,64,24,277,192,22,214,75,170,214,151,340,88,150,428,504],_c [qak,qay,qaa,qab,qaB,qad,qa5,qaJ,qag,qa6,qan,qaS,qaD,qaW,qbx,qaX,qbK,qco,qa9] [2,16,8,8,4,4,16,4,11,4,3,4,1,2,8,4,4,2,8],_c [qak,qaM,qay,qaB,qad,qaN,qag,qal,qam,qan,qbe,qaD,qaX,qbL,qbE,qco] [1,2,8,4,2,2,3,8,1,3,4,1,6,4,2,2],_c [qak,qay,qac,qaB,qad,qaN,qaJ,qag,qal,qa6,qam,qan,qaX,qbM,qbE] [3,24,22,22,6,2,4,4,24,20,3,4,18,8,6],_c [qak,qay,qaa,qaB,qad,qa5,qcn,qaJ,qal,qaC,qbI,qam,qaD,qaE,qa7,qbE,qco,qcQ] [6,48,3,192,12,700,7,12,12,3,98,6,48,101,368,12,96,332],_c [qa5,qar,qcQ] [1,1,1],_c [qak,qaa,qaB,qad,qa5,qaN,qag,qal,qa6,qam,qaD,qaG,qbw,qaq,qaY,qbK,qco,qcQ,qcz] [2,4,4,4,4,4,11,20,4,2,1,4,5,16,4,4,2,4,12],_c [qak,qaM,qad,qa5,qaJ,qag,qal,qa6,qam,qaG,qaq,qb9,qaY,qbK,qcQ,qaK] [1,2,2,2,2,6,10,2,1,2,8,2,2,2,2,4],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qam,qaG,qbw,qaq,qca,qaY,qbK] [2,3,5,4,2,4,12,16,4,2,3,2,16,2,3,4],_c [qak,qaa,qaB,qad,qa5,qcn,qaJ,qal,qa6,qbI,qam,qaD,qaG,qbw,qaq,qbD,qbK,qco,qcQ] [112,28,48,31,100,24,224,224,884,28,112,12,28,112,896,193,224,24,100],_c [qak,qaM,qaB,qad,qa5,qcn,qaJ,qag,qal,qa6,qam,qan,qaS,qbo,qbx,qaq,qbK,qa9] [4,4,5,5,10,1,3,7,5,8,3,2,1,1,5,24,8,2],_c [qak,qay,qaa,qaB,qad,qa5,qcn,qaJ,qal,qbI,qam,qan,qaD,qaG,qbt,qa7,qbK,qco,qcQ] [1,8,16,32,2,118,16,2,2,16,1,1,8,16,65,62,2,16,56],_c [qak,qay,qaa,qaB,qaJ,qbI,qan,qaO,qaS,qaD,qaG,qbu,qa7,qbA,qbK,qco,qa9,qcQ] [19,152,30,64,26,30,16,12,19,16,30,136,82,44,38,32,38,6],_c [qak,qay,qaa,qab,qaB,qad,qcn,qaJ,qal,qbI,qam,qan,qaD,qaG,qbu,qa7,qbC,qbK,qco] [4,32,20,6,8,2,4,8,8,8,4,1,2,8,30,24,3,8,4],_c [qak,qay,qaa,qaB,qad,qa5,qaJ,qag,qcs,qal,qaC,qam,qan,qaD,qaG,qa7,qbL,qbE,qco] [10,80,28,28,20,64,20,73,4,20,14,10,17,7,14,64,104,20,14],_c [qak,qaM,qab,qad,qa5,qaN,qag,qal,qbI,qam,qaG,qaq,qa7,qb9,qbM,qbE] [1,2,1,2,6,2,8,2,3,1,3,8,6,4,2,2],_c [qak,qaM,qab,qad,qa5,qag,qal,qbI,qam,qaG,qaq,qb9,qa7,qcb,qbM,qbE] [1,4,3,2,6,6,2,3,1,3,8,4,6,2,2,2],_c [qak,qaM,qad,qa5,qcn,qaJ,qal,qa6,qam,qap,qaq,qa7,qaA,qcR] [2,4,4,12,4,4,4,16,2,4,16,12,6,1],_c [qa5,qar,qcQ] [1,1,1],_c [qak,qaM,qaB,qad,qcn,qaJ,qal,qa6,qam,qaD,qaq,qbM,qaF,qbE,qcS] [20,264,128,40,104,40,40,128,20,32,160,48,4,40,15],_c [qak,qaM,qab,qad,qcn,qaJ,qal,qbI,qam,qaD,qaG,qaq,qaY,qbM,qbE,qcp,qcf,qcT] [2,52,18,4,12,4,16,3,2,16,6,16,3,4,4,64,24,8],_c [qak,qaB,qad,qbn,qag,qal,qa6,qam,qah,qap,qaG,qaq,qca,qaY,qcb,qcr,qcU,qcV] [2,9,4,7,9,16,4,2,8,4,3,16,8,3,11,41,8,24],_c [qak,qaM,qaa,qaB,qad,qaJ,qal,qbI,qam,qaD,qap,qaG,qbw,qaq,qaY,qbM,qcW,qcX] [16,532,36,512,32,32,136,10,16,128,32,36,144,128,26,8,130,1],_c [qak,qaM,qab,qad,qa5,qaN,qag,qa6,qaS,qaW,qbx,qaq,qbM,qbE,qa9,qcY,qcf] [3,6,12,6,40,6,6,18,9,6,18,24,6,6,18,4,12],_c [qak,qaM,qab,qaB,qad,qaJ,qal,qbI,qam,qaD,qap,qaG,qaq,qaY,qaF,qcf,qcZ,qcX] [4,232,54,128,8,8,72,2,4,32,8,18,32,16,84,72,184,5],_c [qak,qaM,qab,qad,qaN,qa6,qam,qaG,qaq,qa7,qaY,qbM,qbE,qc0,qcf] [1,2,3,2,2,8,1,1,8,2,1,2,2,2,4],_c [qak,qaM,qcn,qaJ,qag,qbI,qan,qaS,qap,qaG,qaq,qa7,qbA,qcb,qbE,qa9] [6,19,3,1,37,11,4,6,4,11,48,24,12,11,8,12],_c [qak,qaM,qaa,qad,qcn,qag,qal,qam,qap,qbw,qaq,qa7,qbC,qcb,qc1,qcg] [4,22,42,2,36,24,8,4,40,9,32,24,3,8,32,44],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qa6,qam,qap,qaG,qbw,qaq,qa7,qaY,qbC,qc2] [20,22,30,14,8,40,56,160,20,24,4,3,160,104,4,13,16],_c [qak,qaM,qaa,qcn,qag,qbI,qaS,qap,qaW,qaG,qbx,qaq,qaY,qbC,qcb,qa9,qcg] [2,6,4,6,12,1,4,4,2,2,8,16,1,2,4,8,2],_c [qak,qaM,qaB,qad,qcn,qaJ,qal,qa6,qam,qaD,qaq,qca,qcb,qbM,qbE,qcS] [4,52,24,8,24,6,8,24,4,6,32,2,2,8,8,3],_c [qak,qaM,qab,qad,qcn,qaJ,qal,qbI,qam,qaD,qaG,qaq,qbD,qbM,qbE,qcp,qcf,qcT] [2,52,18,1,12,4,4,6,2,16,6,16,3,4,4,64,24,8],_c [qak,qaM,qaN,qaJ,qag,qa6,qan,qaS,qap,qaq,qa7,qbA,qbE,qa9] [3,4,4,2,2,22,2,3,2,24,12,6,4,6],_c [qak,qaM,qaa,qad,qcn,qbn,qal,qam,qap,qbw,qaq,qbD,qcb,qc1,qcg] [2,8,6,1,18,12,4,2,20,6,16,3,16,16,22],_c [qak,qaM,qcn,qbn,qag,qa6,qaS,qch,qap,qbx,qaq,qbC,qcb,qa9,qcp,qcg] [3,4,7,3,2,6,3,1,6,8,24,2,7,6,2,3],_c [qak,qad,qcn,qaJ,qag,qal,qa6,qbI,qam,qap,qaG,qbw,qaq,qbD,qcb,qc2] [10,5,8,16,4,20,72,4,10,12,4,8,80,15,4,8],_c [qak,qaM,qad,qcn,qbn,qag,qbI,qam,qaS,qaD,qbo,qap,qaG,qbx,qaq,qbC,qcb,qaF,qa9,qcp,qc2] [210,273,50,344,177,566,147,20,190,37,40,252,147,500,1360,125,397,74,380,348,168],_c [qak,qaM,qab,qad,qa5,qa6,qbI,qam,qaG,qaq,qbD,qcb,qbM,qbE,qc3,qcf] [2,8,9,1,4,12,3,2,3,16,3,4,4,4,4,8],_c [qak,qaB,qad,qal,qa6,qam,qah,qap,qaq,qca,qbD,qcb,qbE,qcr,qcU,qcV] [2,10,1,4,18,2,6,2,16,4,3,4,2,34,6,18],_c [qak,qaM,qaa,qaB,qad,qaJ,qal,qbI,qam,qaD,qap,qaG,qbw,qaq,qbD,qbM,qcW,qcX] [16,532,36,512,6,32,32,36,16,128,32,36,144,128,26,8,130,1],_c [qak,qaM,qab,qad,qa5,qaN,qag,qa6,qaS,qaW,qbx,qaq,qbM,qbE,qa9,qbY,qcf] [1,2,4,2,12,2,2,6,3,2,6,8,2,2,6,4,4],_c [qak,qaM,qab,qaB,qcn,qaJ,qal,qbI,qam,qaD,qap,qaG,qaq,qbD,qaF,qcf,qcZ,qcX] [4,232,30,128,32,8,8,10,4,32,8,10,32,8,68,40,152,1],_c [qak,qaM,qab,qad,qa6,qbI,qam,qaG,qaq,qa7,qcb,qbM,qbE,qc4,qb2,qcf] [2,8,9,4,12,3,2,3,16,12,4,4,4,12,16,8],_c [qak,qaM,qcn,qaJ,qag,qbI,qan,qaS,qap,qaG,qaq,qa7,qbA,qcb,qbE,qa9] [6,19,3,1,37,11,4,6,4,11,48,24,12,11,8,12],_c [qak,qaM,qaa,qad,qcn,qbn,qal,qam,qap,qbw,qaq,qbD,qcb,qc1,qcg] [2,8,6,1,18,12,4,2,20,6,16,3,16,16,22],_c [qak,qaa,qaB,qad,qcn,qaJ,qal,qa6,qbI,qam,qap,qaG,qbw,qaq,qbD,qcr,qc2] [10,2,2,5,4,20,20,80,2,10,12,2,8,80,15,2,8],_c [qak,qaM,qaB,qcn,qbn,qag,qbI,qaS,qch,qap,qaG,qbx,qaq,qbC,qcb,qa9,qcg] [6,15,4,14,9,13,3,6,2,12,3,16,48,4,17,12,6],_c [qak,qab,qac,qa6,qbI,qaS,qah,qaG,qaq,qca,qa7,qbA,qcb,qbM,qbE,qa9,qc5,qcQ,qc6] [15,15,80,110,5,15,20,5,120,10,56,30,30,14,30,22,4,4,9],_c [qak,qaa,qa6,qbI,qam,qaG,qaq,qa7,qbC,qbM,qc7,qbE,qbF,qbd,qcz,qcf] [4,3,32,3,4,3,32,24,4,4,8,8,1,8,12,8],_c [qa5,qar,qcQ] [1,1,1]]
private theorem _k3:FQ.YKv 22 _c3=true:=by decide +kernel
@[reducible] private noncomputable def _c4:List FQ.C:=[_c [qak,qac,qag,qal,qa6,qam,qaS,qah,qap,qaG,qaq,qaY,qbC,qc7,qbF,qbd,qc8,qaK,qcf,qc9,qc6] [14,48,96,120,28,44,10,12,28,36,112,36,4,32,20,28,5,40,44,20,11],_c [qak,qac,qal,qa6,qam,qaS,qah,qap,qaq,qbD,qbE,qbF,qbd,qc8,qaK,qc9,qc6] [14,120,24,142,20,2,30,10,112,24,18,62,28,1,38,4,16],_c [qak,qab,qaB,qbI,qam,qaD,qaG,qaq,qa7,qbC,qbM,qc7,qbE,qbJ,qbd,qcR,qcf,qc6] [8,90,256,38,8,64,38,64,48,8,72,16,16,440,16,22,144,1],_c [qak,qac,qaB,qbn,qa6,qbI,qam,qah,qap,qaG,qaq,qa7,qbC,qcb,qc7,qcg,qc6] [2,30,6,10,8,2,2,6,4,2,16,12,2,14,4,8,3],_c [qak,qaa,qac,qa6,qaS,qah,qap,qaq,qca,qa7,qbC,qbM,qda,qbF,qbd,qdb,qdc,qc6] [2,12,16,28,2,4,11,16,4,8,4,7,24,32,4,1,4,2],_c [qak,qaa,qac,qad,qal,qa6,qbI,qam,qah,qaG,qaq,qbC,qbE,qda,qbF,qbd,qc6,qdd] [8,9,48,8,16,76,1,8,12,1,64,4,22,32,23,16,6,6],_c [qak,qaM,qaa,qac,qa5,qal,qa6,qam,qao,qah,qap,qbw,qaq,qca,qa7,qbE,qbd,qde,qdf,qc6] [28,120,40,32,112,112,176,56,28,8,48,40,224,40,112,8,56,28,28,11],_c [qbl,qa5,qbn,qag,qaS,qaW,qbx,qca,qcb,qbM,qbF,qc1,qdg,qcR,qbY,qdc,qc6,qdh] [4,24,4,12,4,4,12,4,4,24,44,8,1,8,8,8,12,1],_c [qak,qaa,qag,qaS,qap,qaW,qbw,qaq,qca,qa7,qbC,qda,qbF,qbd,qc1,qbY,qdi] [1,94,8,18,46,17,29,8,56,42,19,110,48,2,44,34,18],_c [qa5,qag,qaS,qaW,qbx,qbM,qbF,qdj,qc1,qcR,qbY,qdc,qc6,qdh] [16,8,4,4,8,24,24,4,3,8,8,4,11,3],_c [qak,qac,qa5,qal,qa6,qam,qao,qah,qaq,qa7,qbM,qbE,qbF,qbd,qcR,qdk,qc6] [8,32,32,32,72,16,8,8,64,32,8,16,8,16,14,8,25],_c [qac,qad,qa5,qa6,qaS,qah,qaW,qa7,qbM,qbF,qdl,qdm,qcR,qbY,qc6] [32,16,16,24,8,8,8,16,8,72,8,8,2,16,7],_c [qak,qaa,qac,qad,qa5,qa6,qbI,qam,qah,qaG,qaq,qa7,qbC,qbE,qbF,qbd,qb2,qc6] [8,9,48,8,16,76,1,8,12,1,64,48,4,16,23,16,16,6],_c [qak,qaM,qbl,qa5,qal,qa6,qam,qao,qap,qaq,qa7,qbd,qdn,qc1,qdg] [1,2,2,26,6,8,3,2,6,8,26,2,4,11,1],_c [qak,qaa,qac,qad,qa5,qal,qa6,qbI,qam,qah,qaG,qaq,qa7,qbC,qbF,qbd,qc2,qc6] [8,9,48,8,16,16,76,1,8,12,1,64,48,4,23,16,16,6],_c [qak,qab,qaB,qal,qbI,qam,qaD,qaG,qaq,qa7,qbC,qbM,qbE,qda,qbJ,qbd,qcR,qcf,qc6] [8,90,256,16,38,8,64,38,64,48,8,72,16,16,440,16,22,144,1],_c [qak,qaM,qaa,qal,qa6,qao,qaW,qaq,qca,qbC,qbE,qda,qbd,qcR,qdo,qdp,qc6] [4,56,24,16,16,4,8,32,8,8,8,64,8,10,2,8,15],_c [qak,qac,qad,qag,qa6,qbI,qam,qah,qaG,qaq,qa7,qbC,qbM,qc7,qbE,qb3,qbd,qcf,qc6] [12,24,20,78,24,28,12,6,28,96,72,2,16,24,24,80,24,32,3],_c [qak,qac,qaB,qbn,qa6,qbI,qam,qah,qap,qaG,qaq,qa7,qbC,qcb,qc7,qcg,qc6] [2,30,6,10,8,2,2,6,4,2,16,12,2,14,4,8,3],_c [qak,qab,qac,qad,qal,qa6,qbI,qam,qan,qah,qap,qaG,qaq,qa7,qcb,qdq,qc6] [4,7,16,8,32,28,1,4,4,4,8,1,32,24,8,24,2],_c [qak,qac,qaB,qad,qal,qa6,qam,qah,qaq,qbM,qbE,qbd,qc5,qcR,qdr,qc6] [4,48,16,8,8,40,4,8,32,24,8,8,12,4,24,1],_c [qak,qab,qac,qad,qal,qa6,qbI,qam,qah,qap,qaG,qaq,qca,qa7,qbC,qcb,qbE,qbg,qc6] [16,33,144,8,32,52,23,16,36,16,23,128,32,96,12,112,16,80,18],_c [qak,qac,qbl,qa5,qag,qal,qa6,qbI,qam,qao,qah,qap,qaG,qbw,qaq,qca,qa7,qcb,qds,qc6,qdt] [6,8,4,36,6,28,32,4,14,8,2,12,4,6,48,8,36,12,8,3,16],_c [qak,qaa,qac,qad,qa5,qa6,qbI,qaS,qah,qap,qaG,qbw,qbf,qaq,qca,qa7,qcb,qa9,qc6,qdu] [2,16,16,8,16,16,1,2,4,4,1,4,15,16,4,16,4,4,2,4],_c [qak,qac,qa5,qa6,qbI,qaS,qah,qap,qaG,qbw,qbh,qaq,qca,qa7,qcb,qbE,qbF,qa9,qc6,qdu] [25,176,200,194,16,25,44,42,16,48,100,200,34,200,50,8,176,50,22,50],_c [qak,qab,qaB,qa5,qbI,qaS,qaD,qaG,qbh,qaq,qa7,qcb,qbM,qbE,qco,qbJ,qa9,qds,qcf,qdu] [3,45,72,26,15,3,18,15,12,24,26,6,22,6,35,138,8,1,54,6],_c [qak,qac,qaB,qa5,qbn,qal,qa6,qbI,qam,qap,qaG,qbw,qbh,qaq,qa7,qcb,qcR,qcg,qc6] [6,28,28,36,20,12,16,8,6,12,8,24,12,48,36,32,18,24,27],_c [qak,qac,qaB,qad,qag,qal,qa6,qbI,qam,qap,qaG,qbw,qb3,qaq,qa7,qcb,qa9,qds,qc6] [4,8,8,8,16,8,8,8,4,8,8,8,32,32,32,8,8,4,1],_c [qak,qab,qac,qaB,qad,qa5,qag,qbI,qan,qaS,qah,qch,qap,qaG,qbx,qaq,qcb,qbE,qa9,qc6] [12,8,40,8,16,64,54,8,6,12,10,4,16,8,32,96,16,8,24,5],_c [qak,qac,qad,qa5,qcn,qag,qal,qa6,qbI,qam,qah,qap,qaG,qaq,qca,qa7,qcb,qco,qdv] [3,16,6,18,8,6,6,16,2,3,4,6,2,24,4,18,6,10,3],_c [qak,qay,qaa,qaB,qad,qa5,qcn,qaJ,qal,qbI,qam,qaD,qaG,qbt,qa7,qbM,qbE,qco,qcQ] [3,24,50,96,6,346,54,6,6,50,3,24,50,200,182,6,6,48,164],_c [qak,qay,qab,qaB,qad,qa5,qaN,qaJ,qal,qbI,qam,qaD,qaG,qbu,qb9,qa7,qbM,qbE,qco] [7,56,13,24,14,42,8,6,14,21,7,6,21,50,34,42,14,14,12],_c [qak,qay,qaa,qab,qaN,qaJ,qbI,qan,qaS,qap,qaG,qbu,qa7,qbA,qbM,qa9] [6,48,40,29,8,4,11,4,6,12,11,48,24,12,8,12],_c [qaa,qab,qcn,qbn,qbu,qca,qaw] [3,2,1,2,1,1,1],_c [qa5,qar,qcQ] [1,1,1],_c [qak,qay,qaa,qad,qcn,qaJ,qal,qbI,qam,qap,qaG,qbw,qbf,qbu,qaY,qbE] [10,80,84,20,4,20,80,7,10,12,22,8,62,80,15,8],_c [qak,qay,qab,qaB,qaN,qaJ,qal,qbI,qaD,qaW,qaG,qbh,qbu,qbM,qbE,qco,qdw,qcf] [7,56,13,24,8,6,14,21,6,14,21,14,50,14,14,12,21,34],_c [qak,qay,qab,qaB,qaN,qal,qam,qaD,qaG,qbh,qbu,qaY,qbM,qbE,qco,qdx,qdy,qcf] [14,112,35,48,28,208,62,12,45,28,100,45,40,28,24,48,12,80],_c [qak,qay,qaa,qaB,qaJ,qal,qbI,qam,qaD,qap,qaG,qbh,qbu,qaY,qco,qaP,qdz,qcf] [10,80,8,16,36,80,5,10,4,20,20,20,68,15,8,8,40,12],_c [qak,qay,qaa,qab,qaN,qal,qbI,qam,qap,qaG,qbw,qbh,qbu,qaY,qdy,qcg] [2,16,36,24,4,16,1,2,4,4,8,4,16,3,24,8],_c [qak,qay,qaa,qab,qcn,qaJ,qal,qbI,qam,qap,qaG,qbh,qbu,qaY,qdz] [2,16,12,8,4,4,16,1,2,4,4,4,16,3,8],_c [qak,qay,qaa,qab,qad,qaJ,qal,qbI,qam,qap,qaG,qbw,qb3,qbu,qa7,qbE,qaP] [6,48,48,35,12,14,12,13,6,8,13,5,36,47,36,4,1],_c [qak,qay,qaa,qab,qaB,qaJ,qbI,qaS,qaD,qap,qaW,qaG,qbx,qbu,qaY,qbC,qco,qaP,qa9] [2,16,8,2,4,6,1,4,1,4,2,2,8,14,1,2,2,1,8],_c [qak,qay,qaa,qad,qcn,qaJ,qal,qbI,qam,qap,qaG,qbw,qbf,qbu,qbD,qbE] [10,80,84,5,4,20,20,22,10,12,22,8,62,80,15,8],_c [qak,qay,qaa,qa5,qcn,qaJ,qal,qbI,qam,qap,qaG,qbw,qbh,qbu,qa7,qbE,qbF] [5,40,11,30,2,10,10,11,5,6,11,4,10,40,30,4,31],_c [qak,qay,qaB,qa5,qaJ,qbI,qam,qaD,qap,qaG,qbw,qbh,qbu,qa7,qbE,qco,qaP,qc3,qcf] [9,72,36,72,22,22,9,9,2,22,5,18,61,54,16,18,2,18,22],_c [qak,qay,qaB,qaJ,qal,qbI,qaD,qaW,qaG,qbw,qda,qbh,qbu,qbC,qbE,qco,qaP,qdw,qcf] [12,96,48,28,24,30,12,24,30,5,8,22,82,1,24,24,2,36,32],_c [qak,qay,qaa,qbl,qaN,qal,qam,qao,qbu,qca,qbM,qbE,qbJ,qdx,qdA] [1,8,8,10,2,14,10,6,8,8,2,2,2,3,6],_c [qab,qbI,qaS,qaW,qaG,qbh,qa7,qc4,qcf,qdB] [3,1,2,2,1,4,4,4,4,2],_c [qak,qay,qaa,qab,qa5,qaN,qal,qbI,qam,qap,qaG,qbw,qbh,qbu,qa7,qdy,qcg] [1,8,18,12,6,2,2,2,1,2,2,4,2,8,6,12,4],_c [qak,qaa,qa5,qcn,qaJ,qal,qbI,qam,qap,qaG,qbw,qbh,qbu,qa7,qaq,qbJ,qcg] [1,3,6,1,2,2,2,1,2,2,1,2,8,6,8,2,1],_c [qaa,qdC,qcg] [1,1,1],_c [qak,qay,qaa,qa5,qaJ,qal,qbI,qam,qap,qaG,qbh,qbu,qa7,qdD,qdz] [1,8,2,6,4,2,2,1,2,2,2,6,6,2,4],_c [qak,qay,qaa,qac,qaB,qad,qaJ,qal,qbI,qam,qap,qaG,qbw,qb3,qbu,qa7,qbE,qaP] [6,48,13,35,35,12,14,12,13,6,8,13,5,36,47,36,4,1],_c [qak,qay,qaa,qab,qaJ,qbI,qaS,qap,qaG,qbx,qbu,qa7,qbD,qbC,qbE,qaP,qa9] [6,48,48,28,14,10,6,8,10,12,47,16,2,5,4,1,12],_c [qak,qay,qaB,qa5,qcn,qaJ,qbG,qag,qbI,qam,qan,qaS,qaD,qbo,qaH,qa7,qbE,qco,qa9,qcQ] [174,1136,804,416,24,188,46,687,252,16,229,158,161,32,252,312,348,322,316,288],_c [qaB,qbn,qaJ,qaf,qag,qaD,qco,qav] [4,2,2,2,2,1,2,3],_c [qak,qad,qcn,qal,qa6,qam,qck,qao,qaq,qbK,qbd,qba] [5,4,4,20,10,10,2,5,36,10,8,10],_c [qak,qay,qad,qag,qal,qa6,qam,qan,qck,qao,qcG,qbE,qaL,qbd,qba,qar] [38,296,64,9,96,152,48,9,4,10,102,76,83,72,20,168],_c [qak,qay,qad,qcn,qaf,qal,qa6,qam,qan,qbu,qbK,qaL,qbd,qar] [1,8,2,2,4,2,2,1,1,5,2,1,2,6],_c [qak,qaM,qay,qad,qaJ,qal,qa6,qam,qaO,qao,qbE,qaL,qbg,qba,qar] [2,8,16,6,6,6,8,3,4,1,4,8,6,2,14],_c [qar,qbc] [1,1],_c [qak,qaa,qaB,qad,qaN,qaJ,qal,qaC,qbI,qam,qao,qbH,qa8,qaE,qbK,qaq,qba,qbc] [82,3,160,6,3,1,190,3,30,27,57,24,44,33,120,480,114,166],_c [qak,qaM,qaB,qad,qaJ,qal,qbI,qam,qck,qao,qaD,qch,qaG,qbf,qb9,qbK,qaq,qba,qbc,qcT] [26,244,148,16,32,104,13,52,8,26,34,6,13,39,52,52,192,52,24,17],_c [qak,qaB,qaJ,qal,qa6,qam,qaO,qck,qao,qch,qbh,qbK,qaq,qba] [4,2,3,16,8,8,2,1,4,1,4,8,30,8],_c [qak,qaB,qad,qaJ,qal,qa6,qam,qao,qch,qbm,qbK,qaq,qba,qbc] [3,4,2,2,12,6,4,3,2,2,6,24,6,4],_c [qak,qab,qaB,qad,qag,qal,qbI,qan,qaO,qao,qaD,qaW,qaG,qbz,qb3,qb9,qbK,qaq,qba,qbc,qcT] [28,46,8,84,222,84,14,14,56,14,2,64,14,106,212,60,56,224,28,16,1],_c [qak,qad,qaN,qaJ,qag,qal,qa6,qam,qan,qao,qah,qa8,qbK,qaL,qaq,qba,qbc,qc6] [25,10,16,2,5,42,34,5,5,12,8,16,34,9,136,24,2,4],_c [qak,qaB,qad,qag,qal,qa6,qbI,qam,qan,qaO,qck,qao,qa8,qaH,qbK,qaq,qba,qbc] [83,92,35,64,166,20,25,37,14,66,8,46,46,25,120,464,92,76],_c [qak,qay,qaB,qad,qaJ,qal,qbI,qam,qao,qaD,qbo,qaE,qbm,qbK,qco,qaL,qbq,qba] [60,538,108,72,40,208,30,56,52,7,16,30,56,120,14,201,186,104],_c [qak,qay,qab,qaB,qad,qaJ,qal,qbI,qam,qao,qaD,qbo,qaG,qbm,qb9,qbK,qco,qaL,qbq,qba] [30,404,45,144,36,20,104,15,28,26,26,8,15,28,60,60,52,78,228,52],_c [qak,qay,qab,qaB,qad,qaJ,qal,qaC,qbI,qaD,qaW,qaH,qbm,qb9,qbK,qco,qaL,qbq] [2,56,4,16,1,4,4,2,1,4,4,3,6,6,4,8,12,40],_c [qak,qay,qab,qaB,qad,qa5,qaJ,qbG,qal,qa6,qao,qaD,qaW,qbz,qb9,qbK,qco,qaL,qbq,qba] [2,66,14,28,4,8,4,2,8,4,2,7,4,8,14,4,14,5,50,4],_c [qak,qay,qaa,qae,qbn,qaJ,qag,qal,qa6,qam,qan,qcP,qca,qbK,qaL,qdE] [3,24,5,4,9,15,8,6,6,3,3,10,5,6,10,18],_c [qak,qay,qaa,qad,qbn,qaJ,qag,qal,qa6,qam,qao,qca,qar,qbK,qba,qdF] [1,8,6,2,6,8,6,4,2,2,1,6,10,2,2,2],_c [qak,qay,qaa,qaB,qad,qaJ,qag,qal,qa6,qam,qan,qao,qaD,qca,qaX,qbK,qco,qba,qdF] [6,48,16,20,12,12,31,72,12,10,15,4,5,16,52,12,10,8,8],_c [qak,qaa,qad,qaJ,qag,qal,qa6,qam,qan,qcP,qaO,qck,qaq,qca,qa7,qbA,qbK] [36,18,16,17,25,72,188,36,7,8,50,5,278,18,116,58,72],_c [qak,qaM,qaa,qad,qaJ,qal,qa6,qam,qan,qck,qao,qaq,qca,qa7,qbC,qbK,qba] [13,12,16,8,24,36,74,18,2,2,5,100,4,48,6,26,10],_c [qaa,qbn,qaJ,qbt,qca] [1,1,1,1,1],_c [qak,qay,qaa,qad,qa5,qcn,qaJ,qal,qbI,qam,qan,qaE,qbu,qca,qa7,qbE,qaL] [4,32,17,8,24,11,8,8,10,4,2,10,19,17,24,8,13]]
private theorem _k4:FQ.YKv 22 _c4=true:=by decide +kernel
@[reducible] private noncomputable def _c5:List FQ.C:=[_c [qak,qay,qaa,qab,qaB,qad,qaN,qaJ,qbG,qal,qbI,qam,qan,qaD,qaG,qbu,qa7,qbA,qbK,qco] [4,32,14,6,8,2,2,6,3,8,8,4,1,2,8,30,24,6,8,4],_c [qak,qay,qaa,qab,qad,qbn,qaJ,qal,qbI,qam,qan,qaG,qbu,qca,qa7,qbC,qbK] [4,32,34,18,2,2,10,8,8,4,1,8,32,2,24,3,8],_c [qak,qay,qaa,qab,qcn,qae,qaJ,qbG,qal,qbI,qam,qan,qaH,qbu,qca,qa7,qbK,qdF] [6,48,53,27,1,1,12,10,12,13,6,6,13,48,26,40,12,4],_c [qak,qay,qaB,qbn,qaJ,qaf,qag,qal,qam,qan,qcP,qao,qaD,qa8,qbL,qbE,qco,qba] [18,96,68,10,22,7,13,36,6,6,6,12,11,12,48,24,22,24],_c [qak,qay,qaB,qad,qcn,qaJ,qaf,qag,qal,qa6,qam,qaD,qap,qar,qbM,qco] [3,24,8,6,10,6,4,4,6,18,3,2,6,18,12,4],_c [qak,qay,qaa,qab,qaB,qad,qaJ,qal,qa6,qam,qan,qaD,qap,qb9,qaX,qbM,qco] [5,40,8,14,16,10,10,40,36,5,6,4,10,6,30,26,8],_c [qak,qay,qaa,qad,qa5,qcn,qaJ,qal,qa6,qbI,qam,qaE,qbf,qa7,qbM,qbE] [1,8,9,2,6,1,2,2,8,1,1,1,9,6,2,2],_c [qak,qay,qaB,qa5,qcn,qaJ,qal,qa6,qbI,qam,qaD,qaE,qbh,qa7,qbM,qbE,qco] [25,200,144,150,88,50,50,164,34,25,36,34,50,150,50,50,72],_c [qak,qay,qaB,qad,qcn,qaJ,qal,qa6,qbI,qam,qaD,qaE,qb3,qa7,qbM,qbE,qco] [25,200,144,50,88,50,50,164,34,25,36,34,150,150,50,50,72],_c [qak,qay,qab,qad,qa5,qaJ,qal,qa6,qbI,qam,qaD,qap,qaG,qb9,qa7,qbM,qco,qcp] [2,16,9,4,12,4,4,12,3,2,4,4,3,12,12,8,8,16],_c [qak,qay,qab,qaB,qad,qa5,qaN,qal,qa6,qbI,qam,qap,qaG,qb9,qa7,qbM,qcr] [1,8,3,6,2,6,2,2,8,1,1,2,1,4,6,4,6],_c [qak,qay,qab,qaB,qcn,qae,qaJ,qag,qal,qbI,qam,qcP,qck,qaD,qap,qaH,qb9,qbM,qco] [210,1554,128,932,135,133,357,502,420,315,210,49,63,233,420,315,128,840,466],_c [qak,qay,qaa,qab,qad,qbn,qaJ,qag,qal,qa6,qam,qap,qca,qar,qbM] [1,8,6,4,2,4,6,2,2,6,1,2,2,6,4],_c [qak,qaa,qab,qad,qcn,qaJ,qal,qa6,qam,qao,qah,qbH,qap,qaq,qba,qcp,qbP,qc2] [5,5,5,4,5,1,16,14,5,3,1,3,6,40,6,5,2,4],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qaD,qaq,qar,qbE,qcp,qbP,qcT] [4,56,8,40,8,8,16,4,16,32,24,8,64,4,9],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qaD,qaq,qaX,qbE,qcp,qbP,qcT] [1,14,2,10,2,8,4,1,4,8,6,2,16,4,3],_c [qak,qaM,qad,qa5,qcn,qaJ,qal,qam,qaD,qap,qaq,qa7,qcp,qbP,qc1,qcT] [2,52,4,12,36,4,4,2,16,20,16,12,64,12,16,11],_c [qak,qcn,qaJ,qal,qbI,qam,qcP,qao,qaD,qaE,qaq,qaY,qbM,qbE,qba,qcp,qbU,qcT] [4,32,8,48,24,8,8,4,32,32,32,8,80,8,8,128,44,5],_c [qak,qaM,qab,qad,qcn,qaJ,qal,qbI,qam,qaD,qaG,qaq,qaY,qbE,qcp,qdG,qcz,qdH] [2,52,15,4,16,4,16,2,2,16,5,16,3,4,64,16,60,20],_c [qak,qab,qad,qcn,qaJ,qal,qbI,qcP,qck,qaD,qa8,qaG,qaq,qbM,qbE,qaj,qcp,qcT,qdH] [80,270,124,176,78,80,90,660,2,210,40,90,476,120,120,1460,920,105,360],_c [qaa,qac,qa6,qbI,qah,qaG,qbM,qbR,qbf,qbd,qdI,qdH] [12,16,4,3,4,3,16,20,21,20,4,12],_c [qak,qaM,qad,qaJ,qal,qa6,qam,qao,qaD,qar,qaq,qbE,qau,qbg,qba,qcp,qcT] [2,28,2,22,6,8,3,1,8,14,16,4,4,18,2,32,4],_c [qak,qaa,qaJ,qal,qa6,qao,qaD,qaW,qbm,qaq,qbE,qdJ,qbf,qba,qcp,qdI,qcT] [4,8,8,48,16,20,16,8,32,32,8,8,8,40,64,18,19],_c [qak,qaM,qbl,qaJ,qal,qaD,qap,qaW,qbz,qaq,qbA,qdJ,qbf,qbg,qcp,qc1,qcT,qdH] [4,104,16,32,8,32,16,8,12,32,12,12,24,24,128,8,19,24],_c [qak,qaa,qaJ,qal,qa6,qao,qaD,qaW,qbm,qaq,qbE,qdJ,qbf,qba,qcp,qdI,qcT] [4,8,8,48,16,20,16,8,32,32,8,8,8,40,64,18,19],_c [qak,qaM,qbl,qaJ,qal,qao,qaD,qap,qaW,qbz,qaq,qbC,qdJ,qbf,qbg,qba,qcp,qc1,qcT,qdH] [10,233,10,107,32,6,80,40,20,36,80,9,12,45,87,12,320,20,43,63],_c [qak,qaM,qad,qaJ,qaS,qaD,qap,qaW,qaG,qaq,qaY,qdK,qbf,qbg,qba,qcp,qc1,qdL,qcT,qdH] [4,104,24,88,8,32,16,4,2,32,2,16,6,80,12,128,8,28,5,8],_c [qak,qaa,qad,qaN,qaJ,qal,qa6,qbI,qam,qao,qah,qbH,qaG,qaq,qbf,qba,qcp,qc2,qdI,qdH] [40,28,32,4,4,128,108,13,40,24,4,24,13,320,67,48,56,80,4,52],_c [qak,qaM,qab,qad,qaJ,qal,qbI,qam,qaD,qaG,qaq,qaY,qbM,qbE,qcp,qbU,qcf,qcT] [4,104,54,8,8,32,12,4,32,18,32,6,32,8,128,12,72,13],_c [qbf,qdM] [1,1],_c [qak,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qcd,qda,qbh,qaq,qaY,qbE,qdM,qba,qcp,qbU,qdH] [6,12,256,5,58,52,48,4,40,52,208,12,48,35,8,36,104,192,96,4],_c [qal,qam,qao,qaG,qce,qda,qaY,qdM,qba] [8,2,2,1,4,8,1,1,4],_c [qak,qaM,qab,qaJ,qbI,qan,qaS,qaD,qch,qaG,qbj,qaq,qbE,qau,qcp,qdI,qdL,qdH,qdN] [12,152,76,16,12,40,12,60,4,12,280,96,24,592,248,34,24,88,41],_c [qab,qac,qa6,qbI,qah,qaG,qbM,qbR,qbF,qbd,qdI,qdH] [9,16,4,3,4,3,16,20,12,20,4,12],_c [qak,qaM,qaJ,qag,qal,qa6,qam,qao,qaD,qaq,qar,qbE,qau,qdM,qbg,qba,qcp,qbU,qcg] [2,7,13,7,8,8,4,2,1,16,16,4,8,7,9,4,4,2,7],_c [qak,qac,qaN,qag,qal,qa6,qam,qao,qah,qaq,qaX,qbE,qau,qbR,qbF,qdM,qba,qcg,qdO] [4,24,14,22,96,16,20,16,6,32,56,8,16,6,10,22,32,22,3],_c [qak,qaM,qad,qaJ,qag,qal,qam,qaD,qap,qb3,qaq,qa7,qdM,qbg,qba,qcp,qc1,qcg,qdL] [1,11,2,15,5,2,1,3,10,6,8,6,5,13,6,12,8,5,6],_c [qak,qab,qad,qaN,qaJ,qal,qa6,qbI,qam,qao,qah,qbH,qaG,qaq,qbF,qba,qcp,qc2,qdI,qdH] [40,39,32,4,4,128,108,13,40,24,4,24,13,320,28,48,56,80,4,52],_c [qak,qab,qad,qcn,qaJ,qal,qbI,qam,qaD,qap,qaG,qaq,qaY,qbJ,qba,qcp,qdL,qcT,qdH] [2,12,4,20,4,16,1,2,16,4,4,16,3,52,4,64,4,7,16],_c [qak,qab,qaN,qal,qbI,qam,qaO,qao,qaD,qa8,qaG,qaq,qbM,qbE,qau,qbR,qcp,qdP,qcT,qdH] [45,126,128,126,42,29,48,52,20,34,42,224,56,56,58,154,148,104,36,168],_c [qak,qaM,qad,qcn,qal,qa6,qam,qaD,qaq,qar,qbM,qbE,qbT,qcp,qcT] [1,8,2,6,2,6,1,2,8,6,2,2,2,8,1],_c [qak,qaM,qag,qal,qa6,qam,qan,qao,qaD,qaq,qaX,qbM,qbE,qau,qbT,qba,qcp,qcT] [2,8,2,24,12,4,2,2,2,16,16,4,4,8,4,4,8,1],_c [qak,qaM,qab,qbn,qbG,qal,qbI,qam,qan,qaD,qap,qaG,qaq,qa7,qbA,qau,qbT,qcp,qcT,qdH] [6,151,33,41,4,12,12,6,1,48,12,12,48,36,10,4,53,192,24,45],_c [qak,qaM,qab,qad,qbn,qal,qbI,qam,qan,qaD,qap,qaG,qaq,qa7,qbC,qbT,qcp,qcT,qdH] [4,94,16,2,34,8,8,4,1,32,8,8,32,24,3,42,128,16,30],_c [qak,qcn,qae,qag,qal,qbI,qam,qcP,qaO,qaD,qaH,qaq,qaY,qbM,qbE,qcp,qbU,qcT] [42,74,86,284,336,79,42,70,84,52,142,336,63,148,84,208,32,18],_c [qak,qad,qcn,qaJ,qal,qbI,qam,qaD,qaE,qaq,qaY,qbM,qbE,qco,qcp,qbU] [6,12,56,12,48,43,6,48,52,48,9,148,12,28,192,68],_c [qak,qab,qad,qaN,qaJ,qal,qa6,qbI,qam,qao,qbo,qch,qaG,qaq,qba,qcp,qc2,qcz,qdQ] [26,27,24,12,4,76,68,9,40,14,4,8,9,176,28,36,52,12,36],_c [qak,qaa,qcn,qae,qag,qal,qbI,qam,qan,qcP,qaO,qaD,qbo,qaH,qaq,qcp,qc2,qcT,qdR] [264,178,358,32,802,456,264,264,96,164,168,86,72,264,1536,704,528,43,178],_c [qak,qaa,qac,qad,qaJ,qag,qal,qa6,qao,qah,qch,qap,qbm,qaq,qbF,qba,qc2,qdS,qdT] [3,6,2,4,4,6,16,10,5,1,1,2,8,24,10,4,4,2,6],_c [qak,qaa,qac,qad,qaJ,qag,qal,qa6,qao,qah,qbo,qap,qbz,qcd,qaq,qbF,qba,qc2,qdS,qdT] [143,224,6,208,156,406,702,330,221,34,26,242,364,182,936,320,238,44,68,224],_c [qak,qaJ,qag,qal,qa6,qcP,qaO,qch,qa8,qap,qbx,qaq,qbA,qbF,qcp,qc2] [48,26,30,48,96,11,18,2,24,48,30,288,30,11,52,24],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qch,qa8,qap,qbx,qaq,qbC,qcp,qc2] [24,4,10,6,6,22,15,24,48,1,12,24,20,144,5,26,12],_c [qak,qaa,qab,qad,qcn,qaJ,qbG,qag,qa6,qam,qan,qbo,qap,qaq,qbA,qc7,qcp,qc2] [264,14,14,90,14,168,3,32,856,264,35,72,200,1536,222,456,360,328],_c [qak,qaa,qcn,qaJ,qa6,qam,qao,qah,qch,qap,qaq,qbC,qc7,qbJ,qba,qcp,qc2,qdS,qdT] [55,66,16,44,146,88,33,3,33,74,440,22,176,2,48,54,36,6,22],_c [qak,qaa,qab,qad,qaN,qal,qa6,qam,qao,qaD,qbH,qap,qbw,qaq,qcp,qbU,qdS,qcz,qdT] [5,35,21,4,1,16,10,5,3,3,3,10,14,40,21,8,2,20,14],_c [qak,qaa,qab,qad,qcn,qaJ,qbG,qag,qal,qa6,qam,qbo,qa8,qap,qbx,qaq,qdq,qcp] [11,1,1,9,1,9,4,13,31,18,3,1,4,18,17,64,18,13],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qao,qaD,qbo,qap,qaq,qba,qcp,qdU,qcz] [19,32,20,44,8,50,38,28,9,12,6,38,104,90,78,24,116],_c [qaM,qcP,qdV] [1,1,2],_c [qak,qaM,qaa,qbl,qbG,qal,qam,qaO,qaD,qbH,qap,qaq,qbA,qcp,qbU,qc1,qcY,qcT,qdR] [16,160,40,80,40,1112,8,8,56,8,64,128,100,248,52,32,360,15,40],_c [qak,qaM,qaa,qbl,qaJ,qal,qam,qao,qaD,qbH,qap,qaq,qbC,qba,qcp,qbU,qc1,qcY,qcz,qdR] [5,37,99,62,1,808,5,3,13,3,20,40,33,6,61,26,10,264,62,33],_c [qak,qaM,qaa,qcn,qaJ,qag,qal,qa6,qam,qcP,qao,qaD,qaq,qar,qbE,qba,qcp,qbU,qdR] [2,10,7,9,4,7,8,8,4,4,2,1,16,16,4,4,4,2,7],_c [qak,qaa,qae,qaJ,qag,qal,qa6,qam,qcP,qao,qaq,qaX,qbE,qba,qdR] [1,4,2,2,4,24,4,5,4,4,8,14,2,8,4],_c [qak,qaM,qaa,qcn,qaJ,qbG,qag,qam,qan,qao,qap,qaq,qa7,qba,qc1,qc0,qdW,qdR] [4,14,37,7,8,10,32,18,5,14,68,32,52,28,60,12,16,37],_c [qak,qaM,qad,qcn,qaJ,qal,qam,qao,qaD,qbH,qaq,qbE,qba,qcp,qbU,qaK,qdX] [5,37,4,33,1,16,5,3,13,3,40,10,6,61,26,70,20],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qao,qaD,qa8,qaq,qba,qcp,qdY,qdZ,qd0] [19,80,8,60,14,32,6,4,9,26,12,104,18,128,26,17,6],_c [qak,qaa,qab,qac,qad,qal,qa6,qam,qao,qah,qch,qap,qaq,qbd,qba,qaK,qd1,qd0] [5,11,11,10,4,16,17,8,3,4,3,14,40,4,6,17,4,3],_c [qak,qad,qaJ,qal,qa6,qam,qao,qaD,qbH,qap,qaq,qbg,qba,qcp,qbU,qaK,qd0] [15,12,28,48,37,15,9,2,9,30,120,25,18,35,4,25,7],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qao,qaD,qbo,qap,qaq,qba,qcp,qbU,qd2] [19,32,20,44,8,50,38,28,9,12,6,38,104,18,78,24,19],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qao,qaD,qa8,qaq,qba,qcp,qbU,qaK,qbK] [19,20,8,20,14,32,26,4,9,6,12,104,18,48,12,40,26],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qam,qaq,qca,qar,qbM,qbE] [1,4,2,2,4,2,2,2,6,1,8,2,6,2,2],_c [qak,qad,qaJ,qag,qal,qa6,qam,qan,qaO,qao,qaq,qaX,qbM,qbE,qba] [5,12,6,6,44,34,6,6,4,1,40,32,14,10,2],_c [qak,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qam,qap,qaE,qaq,qca,qaY,qbM,qcr] [2,4,1,4,5,4,4,16,12,2,4,3,16,4,3,8,1],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qam,qaD,qaq,qca,qbM,qbE,qcS] [4,52,2,24,8,22,8,2,8,24,4,6,32,2,8,8,3],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qbI,qam,qao,qa8,qaG,qcd,qaq,qc7,qba,qc2,qdX] [234,359,103,304,88,48,164,352,352,103,64,134,152,103,20,1264,80,268,316,220],_c [qaa,qag,qal,qam,qao,qah,qaG,qcd,qca,qa7,qaY,qc7,qcr,qcU,qd3,qd4,qdX] [24,2,7,6,6,2,1,6,16,8,1,16,8,2,12,7,8],_c [qak,qaM,qaa,qaB,qad,qaN,qal,qbI,qam,qao,qaD,qaG,qcd,qaq,qaY,qc7,qbE,qba,qcW,qd3] [2,71,15,64,4,4,16,2,22,20,16,15,20,16,13,80,4,34,16,6],_c [qak,qaB,qad,qaN,qa6,qam,qao,qap,qaG,qcd,qaq,qca,qa7,qaY,qc7,qba,qcr,qd3,qc1,qd5] [9,114,18,18,72,53,44,26,20,44,72,52,62,20,114,22,114,66,8,72],_c [qca,qb9] [1,1],_c [qak,qaM,qad,qal,qbI,qam,qah,qaG,qbf,qaq,qaY,qcb,qbM,qbE,qbR,qcr,qcf,qcX] [4,28,8,56,6,4,6,18,54,32,12,38,8,8,30,24,34,3],_c [qak,qaB,qag,qal,qam,qah,qaG,qbh,qaq,qca,qaY,qcb,qbE,qbR,qcr,qcU,qcX,qdX] [28,80,216,344,28,72,72,56,224,8,72,80,56,24,368,42,15,112]]
private theorem _k5:FQ.YKv 22 _c5=true:=by decide +kernel
@[reducible] private noncomputable def _c6:List FQ.C:=[_c [qak,qaM,qab,qaB,qaJ,qal,qbI,qam,qaD,qaG,qbh,qaq,qaY,qbE,qd6,qba,qcW,qcf,qcX] [4,232,54,128,8,64,4,4,32,18,8,32,14,8,21,168,82,72,4],_c [qb3,qc7,qbY] [1,1,1],_c [qak,qaM,qaa,qad,qa5,qbn,qag,qal,qam,qap,qaq,qca,qa7,qbT,qba,qd7,qc1] [1,10,8,2,6,10,8,2,1,10,8,8,6,12,6,6,8],_c [qak,qaM,qad,qaN,qaJ,qag,qa6,qam,qah,qap,qaG,qaq,qaY,qbE,qd6,qba,qcr,qb2,qcf] [36,42,72,2,70,162,136,36,10,8,54,288,54,64,5,40,40,288,54],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qam,qao,qap,qcd,qaq,qa7,qc7,qba,qc1,qcg] [1,10,26,2,16,2,8,8,7,6,22,6,8,18,6,12,20,26],_c [qak,qaM,qaa,qaB,qad,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qcd,qaq,qaY,qc7,qbE,qd8,qba,qd7] [4,151,27,128,8,8,32,3,40,36,32,4,27,36,32,24,144,4,16,6,62],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qal,qa6,qam,qao,qch,qap,qaG,qcd,qaq,qaY,qc7,qba,qd0] [90,83,15,104,76,36,76,304,252,162,72,52,180,15,20,720,15,80,144,72],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qbI,qam,qao,qch,qaG,qcd,qaq,qbM,qc7,qba,qbK] [30,47,21,38,22,12,22,69,88,21,54,24,19,21,5,240,24,20,48,60],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qa6,qbI,qam,qao,qap,qaG,qcd,qaq,qa7,qdq,qbE,qba] [5,1,3,10,2,10,40,40,3,9,4,6,3,4,40,38,22,4,8],_c [qak,qaa,qaB,qad,qaJ,qag,qal,qa6,qbI,qam,qck,qaH,qcd,qaq,qca,qa7,qbM,qbE,qcr] [48,18,2,19,86,46,96,188,47,48,10,47,22,364,18,88,96,96,2],_c [qak,qaB,qad,qaJ,qag,qal,qa6,qam,qcP,qaO,qck,qap,qbx,qaq,qcr,qd9,qdX] [20,21,24,12,50,540,20,20,9,22,6,40,50,148,21,100,20],_c [qaB,qcP,qaj,qcr] [1,1,2,1],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qbe,qaq,qar,qbE,qd0] [1,4,2,2,2,2,6,1,2,8,6,2,2],_c [qak,qaM,qaN,qaJ,qbG,qag,qal,qa6,qam,qao,qbx,qaq,qaX,qbE,qau,qba,qd0] [3,4,4,2,2,2,36,22,6,3,4,24,24,6,12,6,10],_c [qal,qda,qd9] [5,1,1],_c [qak,qaM,qcn,qag,qal,qa6,qam,qck,qap,qbx,qaq,qa7,qbA,qau,qbd,qd0] [21,12,12,16,42,62,21,6,42,16,156,6,19,10,36,14],_c [qak,qaM,qcn,qal,qa6,qam,qap,qbx,qaq,qa7,qbC,qea,qau,qbd,qd9] [5,4,6,60,40,5,10,6,40,30,2,4,4,10,10],_c [qak,qaN,qal,qa6,qam,qaO,qck,qap,qaq,qa7,qbA,qau,qeb,qd0] [15,8,30,90,15,20,2,30,116,50,27,14,4,10],_c [qak,qaa,qaB,qal,qa6,qam,qaO,qap,qbx,qaq,qa7,qbC,qau,qcr,qd9,qeb] [3,8,4,36,24,3,6,6,4,24,18,4,2,4,6,12],_c [qak,qaM,qad,qaJ,qal,qa6,qam,qap,qaq,qa7,qbg,qd9,qec] [1,2,2,4,12,8,1,2,8,6,2,2,4],_c [qak,qaM,qaB,qad,qcn,qaJ,qbG,qag,qal,qa6,qam,qbH,qbx,qaq,qd9,qbK] [2,2,3,2,1,1,1,3,24,4,1,1,4,16,4,4],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qam,qaq,qca,qar,qbM,qbE] [1,4,2,2,4,2,2,2,6,1,8,2,6,2,2],_c [qak,qaB,qal,qa6,qam,qcP,qaO,qao,qap,qaq,qaX,qbM,qba,qcr] [1,3,16,8,3,3,2,2,2,8,10,6,4,3],_c [qak,qaM,qaa,qad,qa5,qcn,qaJ,qag,qal,qa6,qao,qap,qaq,qca,qa7,qba,qed] [1,6,4,2,2,4,2,4,4,4,1,2,8,4,2,2,2],_c [qaa,qaB,qcn,qal,qbI,qam,qaE,qce,qca,qa7,qaY,qbM,qee,qcr] [4,11,3,4,4,4,5,4,4,8,1,8,4,11],_c [qaa,qaB,qcn,qbn,qag,qca,qaw,qcr] [1,2,1,2,1,1,1,2],_c [qca,qb9] [1,1],_c [qak,qaM,qad,qaJ,qal,qbI,qam,qao,qah,qap,qaG,qce,qaq,qaY,qcb,qc7,qaP,qba,qcr,qbP,qcf] [2,26,4,1,16,1,26,24,2,4,16,48,16,15,13,96,5,48,8,4,3],_c [qak,qaM,qaB,qad,qbI,qam,qao,qaD,qaG,qce,qaq,qaY,qcb,qbM,qc7,qbE,qba,qbU,qef,qcf,qcT] [4,184,96,8,12,112,108,24,72,216,32,60,8,32,424,8,216,12,8,64,9],_c [qak,qaM,qaJ,qag,qa6,qam,qan,qcP,qck,qap,qaG,qce,qaq,qaY,qbA,qcb,qc7,qcr,qeg] [26,49,17,107,52,26,15,17,1,52,34,10,206,34,32,34,188,104,104],_c [qak,qaM,qad,qaJ,qa6,qam,qcP,qck,qao,qap,qaG,qce,qaq,qaY,qbC,qcb,qc7,qba,qcr,qeg] [51,32,36,48,102,134,4,18,83,102,28,72,372,28,4,36,380,166,204,204],_c [qbI,qam,qao,qaG,qce,qaY,qbM,qc7,qba,qcz,qax,qdH] [1,6,6,4,12,3,4,24,12,4,4,4],_c [qak,qaM,qaB,qad,qaJ,qal,qam,qao,qaD,qap,qaG,qce,qaq,qa7,qaY,qba,qdG,qcz,qcG,qdH,qdX] [7,406,224,14,14,56,16,9,56,14,6,18,56,36,6,18,56,146,120,6,50],_c [qak,qaM,qaB,qbl,qa6,qam,qaG,qce,qaq,qaY,qbA,qcb,qbM,qc7,qbE,qcg,qeh] [2,28,20,5,12,2,3,9,16,3,9,4,4,16,4,1,20],_c [qaM,qaa,qaB,qa6,qbI,qah,qaG,qce,qbC,qbM,qcl,qdI,qcg,qeh] [169,73,192,12,9,12,9,40,20,48,80,12,24,240],_c [qak,qaM,qbl,qag,qam,qao,qaG,qce,qaq,qaY,qcb,qc7,qbE,qcI,qba,qdH,qdX,qei] [1,4,1,6,4,3,3,3,8,3,2,20,2,20,6,1,4,14],_c [qaM,qaa,qbl,qag,qam,qao,qah,qce,qa7,qbC,qc7,qba,qcr,qdI,qcg,qdX,qej] [12,36,20,3,14,14,3,18,28,5,28,28,12,3,26,28,20],_c [qaM,qaa,qcn,qbG,qam,qao,qce,qa7,qc7,qba,qdR,qdX] [2,3,1,1,2,2,2,4,4,4,3,4],_c [qaM,qaa,qbl,qce,qbA,qda,qcg] [1,1,1,1,1,4,1],_c [qaM,qaa,qbl,qcn,qal,qam,qao,qce,qa7,qbC,qda,qba,qcg,qdX] [4,7,2,3,4,2,2,4,4,1,12,4,5,4],_c [qak,qaM,qaa,qaJ,qa6,qam,qao,qap,qaG,qce,qaq,qa7,qaY,qc7,qb3,qek,qaK,qdX] [2,7,3,4,16,10,8,4,3,12,16,16,3,32,24,8,36,4],_c [qaM,qaa,qaB,qad,qcn,qam,qao,qce,qa7,qc7,qel,qba,qcg,qeh,qdX] [9,7,2,1,8,3,3,7,6,6,2,10,7,2,6],_c [qak,qaM,qaa,qaB,qad,qa5,qcn,qaJ,qa6,qbI,qam,qao,qch,qap,qaG,qce,qaq,qc7,qba,qd0] [10,17,5,16,4,16,4,4,8,5,28,18,8,20,5,20,80,56,36,8],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qal,qa6,qbI,qam,qao,qch,qaG,qce,qaq,qbM,qc7,qba,qbK] [10,17,5,16,4,4,4,16,8,5,28,18,8,5,20,80,8,40,36,20],_c [qak,qaa,qaB,qcn,qae,qag,qbI,qam,qcP,qaO,qaH,qce,qaq,qca,qaY,qbM,qc7,qbE,qcr] [6,12,4,14,14,48,21,6,2,12,30,24,48,12,9,60,48,12,4],_c [qak,qaM,qaB,qad,qaJ,qag,qa6,qam,qan,qch,qap,qbx,qaq,qdq,qef] [2,2,2,2,2,3,4,2,1,1,4,2,16,6,2],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qap,qaE,qbu,qca,qaY,qbM,qcT] [12,96,82,56,24,98,24,96,18,12,14,24,36,82,82,18,48,7],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qap,qaG,qbu,qca,qar,qbM,qcT] [24,192,74,40,48,106,48,48,36,24,10,48,36,182,38,144,96,5],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qan,qaD,qaG,qbu,qaX,qbM,qbE,qcT] [38,304,52,136,76,20,76,304,52,38,62,34,52,270,228,56,76,17],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qap,qar,qaG,qbu,qca,qbM,qcT] [24,192,74,40,48,106,48,48,36,24,10,48,144,36,182,38,96,5],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qbI,qam,qao,qap,qaG,qcd,qbu,qa7,qaY,qaq,qbE,qba] [10,22,26,20,4,20,80,15,18,8,12,26,8,80,32,11,80,8,16],_c [qak,qaM,qab,qad,qaN,qal,qbI,qam,qaG,qbu,qaY,qaq,qbM,qbE,qcf] [2,4,2,4,4,16,3,2,6,16,3,16,4,4,8],_c [qak,qaM,qaa,qaB,qad,qaJ,qal,qbI,qam,qan,qch,qap,qaG,qbx,qbu,qaq,qd9] [2,3,1,2,2,2,24,1,2,1,1,4,1,2,7,16,4],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qbI,qao,qap,qaG,qbm,qbu,qaY,qaq,qba,qcg] [2,3,7,4,4,4,16,1,2,4,3,4,16,2,16,4,4],_c [qak,qaM,qaa,qbI,qcP,qaO,qap,qaW,qaG,qbz,qce,qbu,qbA,qaq,qbE,qef] [10,1,7,7,6,20,12,20,7,30,8,80,24,80,8,4],_c [qak,qaM,qaa,qad,qcn,qaJ,qbI,qap,qaW,qaG,qbz,qbu,qbC,qaq,qbE,qef] [10,19,23,4,4,20,7,12,20,7,30,80,8,80,8,4],_c [qaa,qca,qdC] [1,1,1],_c [qak,qay,qaa,qad,qcn,qaJ,qal,qbI,qam,qao,qap,qaG,qbm,qbf,qbu,qaY,qbE,qba] [6,48,52,12,4,12,48,5,2,4,4,12,8,40,48,7,8,8],_c [qak,qay,qaa,qaB,qcn,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qbm,qbh,qbu,qaY,qbE,qba,qcT] [146,1168,252,640,364,292,1168,95,22,124,160,204,252,248,292,1008,157,88,248,80],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qbm,qb3,qbu,qa7,qbE,qba,qcT] [73,584,126,320,146,182,146,270,126,11,62,80,102,126,124,314,504,314,44,124,40],_c [qak,qay,qaa,qad,qa5,qaN,qal,qbI,qaW,qaG,qbz,qbf,qbu,qbM,qbE,qcf] [2,16,12,4,12,4,4,3,4,3,6,17,16,4,4,8],_c [qak,qay,qab,qaB,qaN,qaJ,qal,qbI,qam,qaD,qaG,qbh,qbu,qaY,qbM,qbE,qcf,qcT] [14,112,26,48,16,12,112,21,14,12,42,28,100,21,28,28,68,6],_c [qak,qay,qab,qaB,qad,qaN,qaJ,qal,qbI,qaD,qaW,qaG,qbz,qb3,qbu,qbM,qbE,qcf,qcT] [14,112,47,48,28,16,12,28,21,12,28,21,42,84,100,28,28,68,6],_c [qak,qay,qaa,qad,qae,qaJ,qbG,qal,qbI,qan,qcP,qap,qaW,qaG,qbz,qdD,qbE,qem] [6,48,4,54,46,60,9,12,4,5,4,8,12,4,18,48,4,114],_c [qak,qay,qaa,qad,qa5,qcn,qaJ,qal,qbI,qao,qap,qaW,qaG,qbz,qcd,qbf,qbu,qba,qcg] [2,16,18,4,8,2,4,8,1,2,4,4,1,8,2,15,16,4,2],_c [qak,qay,qaa,qaB,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qcd,qda,qbh,qbu,qaY,qdD,qba,qcg,qcT] [32,256,98,56,110,384,16,64,32,14,64,80,32,128,64,196,64,46,64,18,7],_c [qak,qay,qaa,qaB,qad,qaJ,qal,qbI,qao,qaD,qap,qaW,qaG,qbz,qcd,qb3,qbu,qdD,qba,qcg,qcT] [32,256,26,88,64,118,128,16,32,22,64,64,16,128,32,128,180,54,64,10,11],_c [qak,qay,qaa,qaB,qaN,qaJ,qbI,qam,qaD,qaG,qce,qbu,qaY,qbA,qbM,qc7,qbE,qcT,qdH] [12,96,2,40,14,10,18,12,10,36,24,86,18,24,24,96,24,5,34],_c [qak,qay,qaa,qaJ,qbI,qam,qao,qap,qaG,qce,qbu,qaY,qbC,qdD,qc7,qba,qcg] [2,16,14,6,1,10,8,4,8,16,14,7,2,2,48,16,2],_c [qak,qay,qab,qaB,qad,qaN,qaJ,qal,qbI,qam,qaD,qap,qaG,qbx,qbu,qa7,qdq,qen,qcT,qdH] [7,56,6,24,14,8,6,84,14,7,6,14,14,14,50,42,70,14,3,20],_c [qbW,qay,qaa,qbl,qce,qbA,qda,qdR] [1,1,1,1,1,1,4,1],_c [qak,qay,qaa,qaJ,qal,qbI,qam,qao,qap,qaG,qce,qbu,qaY,qbC,qda,qdD,qba,qdR] [2,16,14,6,48,1,10,8,4,8,16,14,7,2,48,2,16,2],_c [qak,qay,qaa,qac,qaB,qbl,qaN,qaJ,qal,qam,qan,qap,qbx,qbu,qa7,qea,qdR,qdX] [2,16,7,8,8,2,1,3,4,2,3,4,6,16,12,6,13,16],_c [qak,qay,qaa,qbl,qaN,qal,qbI,qam,qap,qaG,qce,qbu,qa7,qbA,qdD,qen,qd0] [12,96,26,4,47,24,26,12,24,26,8,73,72,28,23,20,8],_c [qak,qay,qaa,qac,qaB,qad,qaJ,qal,qbI,qap,qaW,qaG,qbz,qbx,qbu,qbC,qdD,qen,qd0] [9,72,20,49,49,4,21,18,6,18,18,6,27,1,69,7,3,1,6],_c [qak,qay,qab,qaB,qad,qaN,qaJ,qal,qbI,qam,qaD,qbo,qaG,qbz,qbx,qbu,qea,qdD,qcT,qbK] [4,24,2,13,1,1,4,7,2,3,2,1,2,1,7,11,4,2,1,8],_c [qak,qay,qaa,qaB,qcn,qae,qaJ,qal,qbI,qam,qcP,qaD,qap,qaH,qbu,qca,qaY,qbM,qcT] [36,288,26,184,58,84,72,288,54,36,48,46,72,108,242,26,54,144,23],_c [qak,qay,qaa,qaB,qcn,qae,qaJ,qag,qal,qa6,qam,qcP,qaD,qca,qbM,qbE,qco,qdE] [9,72,5,52,61,12,18,5,18,54,9,30,13,5,18,18,26,54],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qam,qaq,qca,qar,qbM,qbE] [1,4,2,2,4,2,2,2,6,1,8,2,6,2,2]]
private theorem _k6:FQ.YKv 22 _c6=true:=by decide +kernel
@[reducible] private noncomputable def _c7:List FQ.C:=[_c [qak,qac,qad,qaN,qaJ,qag,qal,qa6,qam,qan,qah,qaq,qaX,qbM,qbE,qc6] [8,8,16,8,8,10,64,56,8,10,2,64,48,24,16,1],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qbI,qam,qaE,qaq,qca,qaY,qbM,qbE] [2,2,16,4,14,4,16,16,3,2,6,16,16,3,4,4],_c [qak,qaa,qac,qad,qcn,qaJ,qag,qal,qbI,qam,qah,qap,qaG,qcd,qaq,qca,qa7,qbM,qcl,qc6] [4,16,8,20,8,8,34,8,12,4,2,8,12,6,32,4,24,16,24,1],_c [qak,qaa,qac,qad,qaJ,qag,qal,qbI,qam,qah,qap,qaG,qaq,qca,qaY,qba,qb6,qc6] [2,8,16,4,4,20,16,1,2,4,4,4,16,4,3,4,4,1],_c [qaa,qaB,qag,qam,qao,qaD,qaG,qcd,qca,qaY,qc7,qeo,qb7,qc6] [52,56,4,32,32,14,16,32,36,16,128,18,64,9],_c [qca,qb9] [1,1],_c [qak,qaM,qaa,qac,qad,qa6,qam,qao,qah,qaG,qcd,qaq,qca,qaY,qcb,qbM,qc7,qbE,qep,qba,qc6] [14,35,27,160,84,68,18,4,40,23,32,112,32,23,28,12,128,28,56,8,20],_c [qak,qac,qa5,qal,qa6,qam,qao,qah,qap,qaq,qca,qa7,qcb,qbF,qeq,qba,qc6] [1,8,8,4,10,2,1,2,2,8,2,8,2,8,2,2,1],_c [qak,qaa,qaB,qad,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qcd,qaq,qaY,qc7,qbJ,qba,qer,qb7] [2,12,56,4,4,16,1,18,16,14,4,12,16,16,11,64,72,4,2,28],_c [qak,qaa,qac,qad,qaN,qaJ,qal,qa6,qbI,qam,qao,qah,qap,qaG,qcd,qaq,qa7,qdq,qcI,qba,qc6] [27,12,24,32,12,42,260,222,12,54,27,6,54,12,16,216,216,152,44,54,3],_c [qak,qaa,qcn,qae,qaJ,qag,qal,qbI,qam,qah,qbH,qaH,qcd,qaq,qca,qa7,qbM,qbE,qdF,qc6] [24,70,30,20,24,126,48,52,16,6,8,52,16,192,70,64,48,48,16,3],_c [qak,qaM,qad,qcn,qaJ,qal,qa6,qam,qbe,qaq,qar,qbM,qbE] [1,4,2,2,2,2,6,1,2,8,6,2,2],_c [qak,qad,qaJ,qbG,qag,qal,qa6,qam,qaO,qao,qbx,qaq,qaX,qbM,qbE,qba] [5,12,6,6,6,44,34,6,4,1,12,40,32,14,10,2],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qbI,qam,qaE,qaq,qca,qaY,qbM,qbE] [2,2,16,4,14,4,16,16,3,2,6,16,16,3,4,4],_c [qak,qaa,qab,qac,qad,qaN,qag,qal,qbI,qam,qao,qah,qbH,qa8,qap,qaG,qaq,qba,qc2,qc6] [16,30,20,18,8,10,40,32,10,6,8,10,2,8,8,10,96,16,16,5],_c [qaa,qac,qad,qag,qam,qao,qah,qap,qaG,qce,qca,qa7,qaY,qc7,qba,qes,qc1,qc6] [6,8,1,2,3,4,2,2,1,7,5,2,1,12,8,1,2,1],_c [qca,qb9] [1,1],_c [qak,qac,qbG,qag,qa6,qam,qao,qah,qbH,qaG,qce,qaq,qaY,qbA,qcb,qc7,qbE,qba,qc6] [12,12,2,6,48,20,12,6,4,12,28,96,12,16,12,96,24,24,3],_c [qak,qaa,qac,qaB,qag,qa6,qam,qah,qaG,qaq,qaY,qbC,qcb,qc7,qbE,qcE,qc6] [4,6,18,2,12,16,4,4,6,32,6,4,8,32,8,4,1],_c [qak,qaa,qac,qag,qal,qa6,qam,qao,qah,qap,qaG,qce,qaq,qaY,qcb,qc7,qbE,qcH,qba,qet,qc6] [8,40,96,48,64,24,96,72,24,8,56,160,64,56,16,320,8,28,144,16,19],_c [qak,qae,qaJ,qag,qa6,qbI,qam,qaH,qce,qaq,qa7,qbM,qc7,qbE] [1,2,2,4,4,4,1,4,4,8,6,10,2,2],_c [qak,qaa,qab,qac,qad,qae,qaN,qag,qal,qa6,qam,qah,qa8,qap,qbx,qaq,qa7,qdq,qc6] [11,26,26,32,18,6,14,18,72,40,3,10,4,18,18,72,22,58,5],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qaE,qbu,qca,qaY,qbM,qbE,qco] [6,48,41,28,12,49,12,48,9,6,7,18,41,41,9,12,12,14],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qao,qaD,qaG,qbu,qca,qar,qbE,qco,qba,qdF] [6,48,29,4,12,31,12,18,6,9,3,1,6,47,23,48,12,2,6,6],_c [qak,qay,qaa,qab,qad,qae,qaJ,qal,qbI,qam,qao,qaG,qbu,qaX,qbM,qbE,qba] [1,8,8,6,4,2,2,16,2,3,2,2,8,10,4,2,4],_c [qak,qaa,qac,qaN,qaJ,qbG,qbI,qam,qah,qa8,qap,qaG,qbu,qaY,qbA,qaq,qc7,qbE,qc6] [98,88,88,96,4,2,73,2,46,48,4,88,350,15,76,592,160,144,23],_c [qak,qaa,qac,qad,qaN,qaJ,qal,qbI,qam,qah,qap,qaG,qbu,qaY,qbC,qaq,qc7,qbE,qc6] [26,92,136,24,44,8,96,25,26,34,4,64,242,39,14,208,112,48,17],_c [qaa,qca,qdC] [1,1,1],_c [qak,qay,qaa,qac,qad,qaN,qal,qbI,qam,qao,qah,qaG,qcd,qbf,qbu,qa7,qaY,qbE,qba,qc6] [4,32,48,24,8,8,32,6,6,2,6,11,2,37,38,8,5,8,4,3],_c [qak,qay,qaa,qaN,qaJ,qal,qbI,qam,qao,qap,qaG,qbu,qaY,qdD,qeu,qba] [4,32,10,3,8,48,2,8,4,8,10,21,8,19,4,8],_c [qak,qay,qaa,qac,qaN,qal,qbI,qam,qao,qah,qaG,qcd,qda,qbh,qbu,qca,qaY,qbE,qev,qba,qc6] [16,128,192,392,328,160,16,24,8,98,44,82,328,180,78,148,28,32,74,16,49],_c [qak,qay,qaa,qad,qaN,qaJ,qbI,qam,qao,qap,qaG,qcd,qb3,qbu,qaY,qdD,qc7,qbE,qba] [10,80,26,20,25,24,7,18,8,12,26,8,80,51,19,29,112,8,16],_c [qak,qay,qaa,qac,qaN,qbG,qbI,qam,qao,qah,qaG,qce,qbu,qaY,qbA,qc7,qbE,qba,qc6] [4,32,32,8,8,2,4,48,44,2,32,92,34,28,8,208,8,88,1],_c [qak,qay,qaa,qac,qaN,qbI,qam,qao,qah,qap,qaG,qce,qbu,qca,qaY,qbC,qc7,qba,qc6] [2,16,36,24,4,1,42,40,6,4,24,80,22,8,23,2,176,80,3],_c [qak,qay,qaa,qab,qac,qad,qaN,qal,qbI,qam,qan,qah,qap,qaG,qbu,qa7,qdq,qc6] [2,16,20,16,8,4,4,16,4,2,2,2,4,4,18,12,12,1],_c [qak,qay,qaa,qab,qad,qae,qaJ,qal,qbI,qam,qaH,qbu,qca,qaY,qbM,qbE,qdF] [10,80,88,72,16,28,20,88,15,10,32,80,16,17,20,20,8],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qbI,qam,qaE,qaq,qca,qbD,qbM,qbE] [2,2,16,1,14,4,16,4,6,2,6,16,16,3,4,4],_c [qca,qb9] [1,1],_c [qak,qaM,qab,qad,qcn,qaJ,qal,qbI,qam,qaD,qap,qaG,qaq,qbD,qbM,qcp,qcf,qcT] [2,52,18,1,12,4,4,6,2,16,4,6,16,3,8,64,24,8],_c [qak,qaM,qad,qaJ,qal,qa6,qbI,qam,qck,qaG,qbf,qaq,qcb,qbM,qbE,qcl,qcf] [10,16,26,6,20,24,9,10,3,9,27,74,11,20,20,30,25],_c [qaa,qcn,qbG,qda,qbh,qca,qcl] [1,1,1,4,2,1,4],_c [qak,qaM,qad,qcn,qal,qa6,qam,qaq,qca,qar,qcb,qbM,qbE] [1,4,2,6,2,6,1,8,2,6,2,2,2],_c [qak,qab,qad,qal,qa6,qbI,qam,qaO,qao,qaG,qaq,qaX,qbM,qbE,qba,qcf] [4,9,12,40,32,3,6,8,2,3,32,28,28,8,4,12],_c [qak,qaB,qad,qcn,qaJ,qal,qa6,qbI,qam,qaG,qcd,qb3,qaq,qa7,qcb,qbM,qbE,qcl,qcr] [3,2,14,10,2,6,20,4,3,4,4,2,24,18,4,6,6,16,2],_c [qak,qaM,qab,qad,qal,qa6,qbI,qam,qaG,qce,qaq,qa7,qcb,qbM,qbE,qcl,qcf] [1,4,6,5,2,6,3,1,3,3,8,6,2,8,2,6,7],_c [qak,qaB,qad,qcn,qal,qa6,qam,qaq,qca,qbD,qcb,qbM,qbE,qcr,qew] [2,28,1,12,4,24,2,16,4,3,4,4,4,28,12],_c [qak,qaM,qab,qad,qaJ,qal,qbI,qam,qaG,qaq,qbD,qbM,qbE,qex,qcf,qax] [2,52,18,1,4,4,6,2,6,16,3,4,4,16,24,20],_c [qaM,qaB,qaD,qex,qcG,qey] [4,4,1,1,2,1],_c [qak,qaM,qab,qaB,qal,qbI,qam,qao,qaD,qaG,qaq,qbD,qbE,qbd,qba,qdG,qcz,qcf,qez,qeA] [10,396,78,136,24,26,12,2,34,26,80,16,20,20,4,59,224,104,23,2],_c [qak,qaM,qaB,qad,qal,qbI,qam,qaD,qap,qaG,qaq,qbD,qbM,qbd,qba,qcf,qdL,qcT,qeB] [8,464,256,4,16,40,8,64,16,40,64,12,96,16,28,160,28,25,120],_c [qak,qab,qaB,qad,qag,qal,qa6,qam,qah,qap,qaq,qca,qbD,qbd,qcr,qdI,qeC] [2,32,20,1,8,4,16,2,8,4,16,8,3,4,52,8,40],_c [qak,qaM,qad,qal,qa6,qam,qah,qaq,qbD,qbE,qbd,qcr,qaK,qez,qdX] [2,16,1,4,12,2,4,16,3,4,4,16,12,4,8],_c [qak,qaM,qab,qad,qag,qal,qbI,qam,qap,qaG,qaq,qbD,qbd,qcf,qd0] [2,4,2,1,16,4,6,2,4,6,16,3,4,8,8],_c [qak,qaM,qad,qag,qal,qbI,qam,qaG,qaq,qbD,qbd,qaK,qcf,qcG,qcT,qez,qbK] [2,16,1,12,4,4,2,4,16,3,4,8,4,4,1,2,4],_c [qak,qaM,qab,qaB,qal,qa6,qbI,qam,qao,qaD,qa8,qaG,qaq,qbM,qbE,qbd,qeD,qcf,qcT,qeA] [12,56,14,48,24,8,10,4,8,8,8,10,64,16,16,8,16,24,5,2],_c [qak,qaM,qaB,qad,qal,qbI,qam,qao,qaD,qa8,qaG,qbf,qaq,qbM,qbE,qbd,qeE,qcf,qdP,qcT] [38,516,304,16,64,39,8,18,64,24,39,133,208,52,52,28,16,172,52,45],_c [qak,qaa,qaB,qbl,qal,qa6,qbI,qam,qao,qaD,qap,qaG,qcd,qda,qaq,qca,qbD,qco,qbd,qba,qdP] [38,252,128,73,444,272,100,222,184,32,76,100,184,736,304,152,149,356,76,76,292],_c [qak,qaM,qab,qaB,qbl,qal,qbI,qam,qao,qaD,qaG,qce,qda,qaq,qbD,qbM,qbE,qbd,qcf,qdP,qcT] [2,116,28,64,1,12,12,6,4,16,12,8,16,16,5,20,4,4,40,8,10],_c [qak,qaB,qad,qal,qa6,qck,qao,qbm,qaq,qca,qcb,qbE,qbd,qba,qcr,qex,qdP,qcT] [20,64,28,120,80,4,40,60,152,12,12,40,24,20,64,8,60,15],_c [qak,qaM,qab,qaB,qal,qbI,qao,qaD,qch,qap,qaG,qbz,qb3,qbj,qaq,qbM,qbd,qcI,qcf,qdP,qcT] [6,220,55,124,28,9,8,30,2,12,9,14,28,4,48,24,8,24,64,16,19],_c [qak,qaM,qab,qaB,qad,qal,qbI,qam,qaD,qap,qaG,qaq,qbD,qbM,qbd,qcI,qcf,qez,qeF] [2,84,18,32,1,4,6,2,8,4,6,16,3,8,4,48,24,4,12],_c [qak,qaM,qad,qal,qbI,qam,qap,qaG,qbf,qaq,qbD,qcb,qbM,qbg,qcf] [2,20,1,4,6,2,4,6,18,16,3,16,8,12,8],_c [qak,qaM,qaN,qbG,qal,qbI,qam,qah,qbH,qaG,qda,qbh,qaq,qca,qcb,qbM,qbE,qcr,qez,qeG] [6,14,112,27,12,9,3,10,3,9,108,66,48,2,11,12,12,31,10,120],_c [qak,qaM,qaB,qbl,qag,qal,qbI,qam,qah,qch,qap,qaG,qda,qaq,qca,qbA,qcb,qbg,qez,qeH] [6,19,2,12,9,12,3,6,1,3,12,3,24,48,8,12,11,17,1,12],_c [qak,qaM,qbl,qal,qbI,qam,qah,qaG,qda,qaq,qca,qbD,qbC,qcb,qbE,qbg,qcr,qez,qdX] [2,17,5,4,3,2,3,3,24,16,4,3,3,13,4,9,12,3,8],_c [qak,qaM,qab,qaN,qag,qal,qbI,qam,qap,qaG,qbh,qaq,qbD,qcf,qd0] [2,4,2,4,16,4,6,2,4,6,1,16,3,8,8],_c [qak,qaM,qal,qa6,qbI,qam,qao,qah,qbH,qaG,qda,qaq,qca,qbC,qcb,qbg,qba,qcr,qez,qbK] [5,9,16,2,2,5,3,3,3,2,16,40,2,2,8,7,6,3,3,10],_c [qak,qaM,qcn,qal,qa6,qam,qao,qap,qaq,qca,qar,qcb,qbg,qcI,qba] [1,8,8,4,2,2,1,2,8,6,8,6,4,4,2],_c [qak,qaM,qag,qal,qbI,qam,qao,qaG,qbj,qaq,qca,qaX,qcb,qbE,qbg,qcI,qba] [1,7,3,24,1,5,4,1,6,8,4,14,5,2,3,16,8],_c [qak,qaM,qab,qaB,qad,qaN,qal,qbI,qam,qaD,qaG,qb3,qaq,qa7,qbM,qbE,qcz,qcf,qeI] [1,58,15,32,2,2,2,5,1,8,5,38,8,6,10,2,8,20,4],_c [qak,qaM,qab,qaB,qad,qaN,qal,qbI,qam,qaD,qap,qaG,qb3,qaq,qa7,qbM,qcE,qcf,qcT] [1,58,15,32,2,2,2,5,1,8,2,5,6,8,6,12,4,20,5],_c [qak,qab,qad,qaN,qag,qal,qbI,qam,qah,qap,qaG,qaq,qa7,qcb,qbM,qcH,qcr,qcf,qeJ] [20,10,40,8,152,40,54,20,24,40,54,160,120,32,56,12,96,32,15],_c [qak,qaM,qad,qaN,qag,qal,qbI,qam,qah,qap,qaG,qb3,qaq,qa7,qcb,qcr,qaK,qcf,qez] [3,20,6,4,18,6,6,3,4,6,6,18,24,18,2,16,12,4,4],_c [qak,qab,qac,qad,qcn,qal,qa6,qbI,qah,qch,qa8,qap,qaG,qaq,qcb,qbM,qcl,qcf,qc6] [144,255,92,216,16,144,308,85,62,6,72,216,85,864,132,432,240,208,31],_c [qak,qaa,qac,qad,qcn,qag,qal,qbI,qam,qah,qap,qaG,qaq,qca,qbD,qcb,qba,qb6,qc6] [2,4,16,1,4,16,4,4,2,4,4,4,16,4,3,4,4,4,1],_c [qak,qaB,qcn,qaJ,qag,qal,qbI,qam,qao,qah,qa8,qap,qaG,qaq,qca,qcb,qaA,qcI,qb7,qc6] [36,8,12,2,36,72,12,12,24,10,24,48,12,192,10,22,48,24,48,5],_c [qak,qab,qaB,qad,qbn,qal,qbI,qam,qaD,qaG,qaq,qbD,qbM,qaF,qbE,qco,qcf,qeK] [2,30,64,1,112,4,10,2,16,10,16,3,20,8,4,24,40,116],_c [qak,qaM,qad,qal,qbI,qam,qaD,qaG,qaq,qbD,qcb,qbM,qbE,qco,qbf,qcp,qcz,qcf] [2,44,1,4,9,2,12,9,16,3,4,16,4,24,27,48,12,32],_c [qak,qad,qal,qa6,qbI,qao,qah,qa8,qaG,qaq,qbM,qbE,qbF,qbf,qbd,qba,qcr,qcf,qeL,qc6] [14,48,16,40,3,2,8,8,3,80,12,20,20,9,12,4,16,12,16,4]]
private theorem _k7:FQ.YKv 22 _c7=true:=by decide +kernel
@[reducible] private noncomputable def _c8:List FQ.C:=[_c [qak,qal,qa6,qam,qao,qah,qa8,qap,qaq,qbD,qbE,qbF,qbd,qba,qcr,qeM,qc6] [136,242,350,39,67,82,82,78,760,12,112,220,108,134,164,22,41],_c [qak,qaM,qad,qal,qbI,qam,qap,qaG,qaq,qbD,qcb,qbM,qbf,qbg,qcf] [2,20,1,4,6,2,4,6,16,3,16,8,18,12,8],_c [qbf,qdM] [1,1],_c [qak,qac,qbl,qbG,qag,qal,qa6,qah,qbH,qa8,qap,qda,qaq,qca,qbA,qcb,qbF,qdM,qc6] [52,124,44,18,62,56,80,46,4,24,80,232,320,124,80,44,96,80,23],_c [qak,qbl,qal,qa6,qam,qao,qah,qbH,qap,qda,qaq,qca,qbD,qbC,qcb,qbF,qdM,qba,qcz,qc6] [38,157,108,144,38,16,12,16,76,736,304,120,17,92,28,272,276,32,280,6],_c [qak,qac,qad,qae,qag,qal,qa6,qam,qao,qah,qaq,qca,qar,qcb,qbE,qbF,qdM,qba,qc6] [4,120,10,2,38,12,16,6,2,30,32,46,28,8,8,76,38,4,15],_c [qak,qac,qad,qae,qag,qal,qa6,qam,qao,qah,qaq,qca,qaX,qcb,qbE,qbF,qdM,qba,qc6] [1,16,6,4,6,24,4,5,4,4,8,8,14,2,2,12,6,8,2],_c [qak,qab,qac,qad,qa6,qbI,qam,qao,qah,qbH,qaG,qb3,qaq,qa7,qcb,qc7,qbE,qbF,qba,qcf,qc6] [8,9,4,8,28,3,8,4,4,4,3,32,64,8,4,24,16,8,8,8,2],_c [qak,qaM,qab,qad,qal,qa6,qbI,qam,qao,qaG,qaq,qa7,qcb,qdq,qbE,qcI,qba,qcf] [4,16,15,4,40,24,5,6,2,5,32,28,8,28,8,8,4,12],_c [qak,qac,qad,qal,qa6,qam,qah,qap,qaq,qca,qbD,qcb,qbE,qbF,qaK,qc6] [2,24,1,4,18,2,6,2,16,4,3,4,2,10,6,3],_c [qak,qab,qad,qal,qbI,qam,qaG,qaq,qbD,qcb,qbM,qbE,qbJ,qcf,qeN] [2,18,1,4,6,2,6,16,3,16,4,4,32,8,12],_c [qak,qaa,qaB,qae,qaJ,qag,qal,qbI,qam,qcP,qaO,qck,qa8,qap,qaH,qaq,qca,qbM] [133,62,36,64,142,434,230,186,97,38,58,30,18,248,186,932,62,496],_c [qac,qaB,qad,qae,qag,qan,qah,qaj,qcE] [12,8,12,4,1,1,1,16,2],_c [qak,qaB,qad,qcn,qaJ,qal,qa6,qcP,qck,qaD,qa8,qap,qaq,qaj,qcH,qcT] [80,440,124,296,78,80,120,740,2,90,40,120,476,1620,120,15],_c [qaa,qab,qac,qad,qae,qag,qah,qaj,qcg,qc6] [8,6,8,6,2,2,2,8,2,1],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qam,qan,qar,qaq,qbE,qcg] [2,10,7,4,9,4,8,4,8,2,1,12,16,4,7],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qam,qaD,qaq,qbD,qbE,qba,qcp,qcg,qeO,qdX] [2,32,10,1,26,4,10,4,2,6,16,3,4,12,24,10,12,20],_c [qak,qaM,qaa,qaB,qa5,qaJ,qag,qa6,qam,qck,qao,qbH,qap,qaq,qbO,qba,qc3,qcg,qdX] [18,20,10,18,80,14,10,20,34,4,22,6,36,136,3,44,80,10,16],_c [qak,qaM,qaa,qcn,qaJ,qag,qal,qa6,qam,qao,qap,qaq,qar,qbO,qba,qcg] [2,16,12,12,4,12,8,4,4,2,4,16,16,1,4,12],_c [qak,qaM,qaB,qcn,qaJ,qal,qa6,qam,qao,qaD,qaq,qaX,qbM,qbE,qbO,qba,qeO] [6,40,16,8,12,72,44,12,6,4,48,48,20,12,3,20,8],_c [qak,qaa,qaB,qad,qaN,qag,qal,qam,qaD,qap,qbw,qaq,qbD,qba,qc1,qdy,qcg,qeO] [2,40,28,1,4,9,4,2,7,20,31,16,3,14,16,128,40,14],_c [qak,qaM,qaa,qaB,qad,qaN,qal,qam,qao,qaD,qap,qbx,qcd,qaq,qa7,qba,qc1,qdy,qcg,qeO] [1,12,32,32,2,2,8,4,3,8,16,46,26,8,12,22,14,118,32,16],_c [qak,qaM,qaa,qad,qbn,qag,qaS,qah,qap,qbx,qaq,qa7,qcr,qc1,qdy,qcg,qeP,qeO,qeQ] [9,24,12,18,142,74,9,2,72,62,72,36,8,54,34,12,22,18,160],_c [qak,qaM,qaa,qaB,qbl,qcn,qaJ,qal,qam,qao,qaD,qa8,qce,qba,qdy,qcg,qey,qeR] [1,25,13,52,3,8,24,14,5,8,12,2,13,16,6,13,12,26],_c [qak,qaM,qad,qaN,qal,qam,qah,qap,qaq,qbD,qba,qcr,qc1,qeO,qez] [2,52,1,4,4,2,4,20,16,3,12,16,16,12,10],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qam,qap,qaq,qbD,qc1,qdz,qcg] [2,20,16,1,20,4,16,4,2,20,16,3,16,24,16],_c [qak,qaM,qaB,qcn,qaJ,qa6,qaS,qaD,qaW,qaq,qa7,qbE,qbO,qba,qc4,qeS,qeO,qdX] [6,208,112,92,12,20,12,28,6,48,12,12,3,14,12,18,38,16],_c [qak,qaM,qaB,qad,qcn,qaN,qal,qa6,qam,qao,qaD,qbH,qaq,qba,qc2,qeO,qdX] [15,56,47,12,34,3,48,34,15,9,5,9,120,28,30,10,26],_c [qak,qaM,qaB,qad,qcn,qaJ,qa6,qck,qaS,qaD,qaq,qbE,qbV,qba,qeO,qdX] [60,760,400,264,416,108,200,12,60,100,456,120,45,80,200,40],_c [qak,qaM,qaa,qad,qaJ,qag,qal,qbI,qam,qbe,qaE,qaq,qbD,qbE,qcg,qd0] [2,2,2,1,4,2,4,6,2,14,6,16,3,4,2,4],_c [qak,qab,qad,qaJ,qal,qa6,qbI,qam,qao,qbH,qch,qap,qaG,qaq,qba,qcp,qdQ,qd0] [20,15,16,12,64,52,5,28,12,4,8,40,5,160,24,28,20,32],_c [qb9,qcg] [1,1],_c [qak,qaM,qad,qaN,qal,qbI,qam,qap,qaG,qaq,qbD,qcb,qdQ,qeT,qd0] [2,20,1,6,4,6,2,4,6,16,3,16,8,18,8],_c [qak,qaM,qad,qcn,qal,qa6,qam,qah,qap,qaq,qbD,qeU,qbd,qba,qcr,qd0] [18,12,9,56,36,152,18,8,36,144,27,16,36,32,32,8],_c [qaM,qab,qaB,qcn,qa6,qbI,qaD,qaG,qeV,qdQ,qd0] [36,9,48,12,4,3,12,3,8,12,16],_c [qak,qaM,qad,qal,qa6,qam,qao,qah,qch,qap,qaq,qeW,qbR,qbd,qeX,qba,qcr] [15,30,12,48,30,24,9,23,9,30,120,2,22,34,16,14,74],_c [qak,qaM,qab,qaB,qad,qal,qa6,qbI,qam,qao,qch,qap,qaG,qaq,qbT,qbd,qba,qdQ,qd0] [20,28,15,24,16,64,52,5,32,12,12,40,5,160,12,4,24,20,32],_c [qbf,qbg,qeY] [1,1,1],_c [qak,qaM,qab,qaB,qaJ,qal,qa6,qbI,qam,qao,qbo,qap,qaG,qbh,qaq,qbg,qba,qdQ,qd0] [19,26,12,30,12,50,50,4,28,9,6,38,4,20,104,4,18,16,28],_c [qak,qaB,qad,qaJ,qag,qal,qbI,qam,qap,qaG,qbw,qaq,qbD,qbg,qcr,qeY,qd0] [10,4,5,24,80,20,22,10,20,22,8,80,15,26,4,22,8],_c [qak,qaM,qab,qad,qaN,qag,qbI,qaS,qap,qaW,qaG,qbx,qb3,qaq,qbY,qdQ,qeZ,qd0] [2,4,5,4,4,16,3,6,4,4,3,12,24,16,8,8,12,8],_c [qak,qaM,qab,qaB,qad,qaJ,qag,qbI,qam,qao,qbH,qch,qap,qaG,qaq,qba,qb2,qdQ,qd0] [10,14,1,14,8,6,26,9,14,6,2,4,20,9,80,12,32,10,16],_c [qak,qaM,qaB,qad,qcn,qaJ,qag,qal,qbI,qam,qao,qbo,qap,qaG,qaq,qcb,qdQ,qe0,qd0] [38,53,60,40,9,15,99,100,33,56,18,12,76,33,208,1,32,36,56],_c [qak,qaa,qac,qaB,qad,qcn,qaJ,qag,qal,qbI,qao,qap,qaW,qaG,qbm,qaq,qba,qcz,qdT] [2,13,7,7,4,4,4,16,16,1,6,4,4,1,12,16,12,16,12],_c [qak,qaa,qac,qaB,qad,qcn,qaN,qag,qal,qbI,qao,qap,qaW,qaG,qbz,qcd,qaq,qba,qcz,qdT] [2,7,7,7,4,2,4,16,16,1,6,4,4,1,12,6,16,12,16,6],_c [qak,qaM,qaa,qaB,qcn,qaJ,qag,qbI,qaS,qaD,qbH,qap,qaW,qaG,qbx,qaq,qbA,qcz,qeO,qdT] [6,59,7,30,18,6,24,3,6,6,2,12,2,3,8,48,8,8,12,4],_c [qak,qaM,qaB,qcn,qaJ,qag,qa6,qaS,qaD,qch,qap,qbx,qaq,qbC,qcz,qeO,qe1,qd0] [3,20,14,2,4,2,10,3,3,1,6,8,24,2,16,6,4,4],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qam,qao,qch,qap,qaq,qat,qdT,qe2] [5,10,3,6,4,7,4,3,16,10,8,3,3,10,40,16,3,10],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qbI,qam,qao,qaD,qbH,qap,qaG,qaq,qba,qcp,qdY,qdT] [30,65,29,24,92,6,62,96,11,30,18,16,18,44,11,240,36,118,16,18],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qam,qap,qaq,qaK,qdT,qdd] [4,11,3,8,11,8,3,8,29,4,11,32,19,3,3],_c [qbW,qaa,qaB,qbl,qbn,qag,qal,qam,qao,qaD,qbo,qeV,qba,qcr,qdZ,qe3,qdT] [112,78,968,308,70,78,294,154,154,150,14,100,308,298,111,266,78],_c [qak,qaM,qaB,qcn,qbn,qal,qam,qao,qaD,qch,qaq,qeV,qba,qaK,qe4,qdh,qd0] [1,114,148,70,2,4,2,1,36,2,8,24,2,34,2,2,12],_c [qak,qaM,qab,qad,qaJ,qal,qbI,qam,qao,qah,qbH,qap,qaG,qaq,qeX,qba,qcr,qdY,qdZ,qe1] [20,148,3,16,4,64,1,20,12,12,12,4,1,160,32,24,12,36,35,4],_c [qak,qaM,qad,qcn,qaJ,qa6,qaS,qap,qaW,qaq,qep,qbY,qd2,qeZ] [1,20,8,8,2,2,3,2,2,8,6,4,4,6],_c [qak,qaa,qaB,qcn,qaJ,qag,qal,qa6,qam,qao,qch,qap,qaq,qeq,qba,qdT] [3,2,4,2,2,2,12,6,6,3,2,6,24,2,6,2],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qa6,qam,qao,qaD,qch,qap,qaq,qba,qb2,qdY,qdT] [15,86,9,50,12,37,12,9,22,24,9,8,9,22,120,18,48,8,9],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qam,qao,qbH,qap,qaq,qaT,qdT,qe0] [5,10,3,9,4,10,1,3,16,10,5,3,3,10,40,4,3,10],_c [qak,qaa,qac,qaB,qad,qaJ,qag,qal,qbI,qam,qao,qah,qbH,qap,qaG,qaq,qba,qaK,qd1,qdT] [20,27,85,41,16,4,72,64,15,20,12,20,12,60,15,160,24,92,20,12],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qbI,qam,qao,qch,qap,qaG,qaq,qaK,qdT,qe5] [10,25,11,12,8,14,8,26,32,5,16,6,6,20,5,80,64,6,12],_c [qak,qaM,qaa,qaB,qcn,qaJ,qag,qbI,qaO,qaS,qaD,qbH,qap,qaW,qaH,qaq,qau,qcg,qeO,qd0] [6,55,6,30,29,3,24,9,3,6,6,2,12,2,9,48,1,6,12,24],_c [qak,qaa,qad,qcn,qaJ,qag,qal,qa6,qao,qap,qbm,qaq,qbD,qba,qe6] [1,2,1,2,2,2,4,6,1,2,2,8,1,2,2],_c [qak,qaa,qad,qcn,qaJ,qag,qal,qa6,qao,qap,qbz,qcd,qaq,qbD,qba,qe6] [1,1,1,1,2,2,4,6,1,2,2,1,8,1,2,1],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qaS,qaD,qbH,qap,qbx,qaq,qbA,qeO,qe6] [5,33,4,18,1,13,4,9,4,10,3,3,2,10,5,40,5,6,4],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qam,qaS,qaD,qch,qap,qbx,qaq,qbC,qeO,qe6] [15,48,19,26,6,21,16,24,24,30,12,3,3,7,30,20,120,5,6,9],_c [qak,qaM,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qam,qao,qaD,qch,qaq,qba,qcg,qeO,qbK] [5,22,1,14,4,9,4,1,16,10,8,3,2,3,40,10,1,4,10],_c [qak,qaa,qac,qad,qcn,qaJ,qag,qal,qam,qao,qah,qa8,qaq,qbD,qbE,qbP,qcg,qe7,qdX] [66,330,424,29,138,68,330,116,26,24,122,32,400,23,100,196,330,48,292],_c [qak,qaa,qab,qac,qad,qaN,qal,qa6,qam,qao,qah,qbH,qap,qaq,qbD,qbP,qe7,qd0] [26,80,80,76,19,16,76,128,26,12,28,12,52,208,9,32,24,40],_c [qak,qaa,qac,qaB,qad,qaJ,qag,qal,qa6,qam,qao,qah,qa8,qaq,qbD,qbP,qcg,qe7,qbK] [9,12,44,12,4,10,12,16,30,4,3,10,4,56,4,14,12,6,14],_c [qak,qaa,qcn,qaJ,qag,qal,qbI,qam,qaO,qao,qap,qaE,qaq,qbD,qbM,qau,qbU,qcg,qe7] [28,224,176,55,224,68,93,34,1,6,56,93,224,45,136,23,12,224,12],_c [qb9,qcg] [1,1],_c [qak,qaa,qac,qbn,qam,qao,qah,qbH,qcd,qaq,qc7,qbE,qco,qcE,qbf,qba,qcg,qdX] [1,11,1,1,3,3,1,1,2,8,8,2,1,3,5,6,6,4],_c [qak,qaa,qac,qbG,qa6,qam,qao,qah,qa8,qce,qaq,qcb,qc7,qbE,qbf,qba,qcg,qe8,qdX] [25,76,56,4,14,20,35,24,20,32,120,10,80,30,40,70,46,48,46],_c [qak,qaa,qac,qad,qbn,qal,qa6,qao,qah,qch,qbm,qaq,qcb,qbE,qco,qcE,qbf,qba,qcg] [3,16,10,4,2,16,12,5,3,1,8,24,6,6,1,7,16,10,6],_c [qak,qaM,qac,qad,qal,qa6,qao,qah,qch,qbz,qaq,qcb,qdq,qbE,qbf,qbO,qba,qe8,qdH] [12,16,8,12,72,48,6,4,4,18,96,16,36,24,36,1,12,8,20],_c [qak,qaM,qad,qal,qbI,qam,qaD,qap,qaG,qaq,qbD,qcb,qco,qbf,qcp,qcz,qdH,qd0] [2,44,1,4,9,2,12,4,9,16,3,4,24,27,48,12,32,20],_c [qak,qaa,qac,qal,qa6,qam,qao,qah,qa8,qaq,qcb,qau,qbf,qba,qcg,qe8,qbK] [3,4,4,6,4,1,2,2,2,16,2,2,4,4,2,4,4],_c [qaa,qac,qad,qae,qbn,qah,qcb,qbf,qbV,qcg,qe8] [6,8,6,2,2,2,2,6,1,2,4],_c [qak,qaM,qad,qaN,qal,qbI,qam,qaD,qaG,qaq,qbD,qbM,qbE,qcE,qbf,qcp,qe9,qdH] [2,52,1,4,4,10,2,16,10,16,3,20,4,8,30,64,40,40],_c [qbI,qaG,qbM,qbf,qcz,qax,qdH] [1,1,4,3,4,4,4],_c [qak,qaM,qal,qam,qao,qaD,qaq,qbD,qbE,qcH,qdJ,qbd,qba,qcp,qbU,qcG,qdX] [10,260,24,12,2,80,80,16,20,111,4,20,4,320,53,196,104]]
private theorem _k8:FQ.YKv 22 _c8=true:=by decide +kernel
@[reducible] private noncomputable def _c9:List FQ.C:=[_c [qak,qaa,qal,qaO,qao,qaD,qbo,qap,qbm,qaq,qcH,qdJ,qbf,qbg,qba,qcp,qbU,qc1] [11,32,162,38,71,54,2,44,82,72,16,35,32,26,142,226,127,22],_c [qak,qaM,qac,qbl,qal,qao,qah,qbo,qap,qbz,qaq,qbA,qcb,qcH,qdJ,qbf,qbg,qba,qc1,qcg] [198,768,516,412,566,103,174,36,792,301,1296,301,1146,51,399,602,930,206,396,544],_c [qak,qaa,qal,qaO,qao,qaD,qbo,qap,qbm,qaq,qcH,qdJ,qbf,qbg,qba,qcp,qbU,qc1] [11,32,162,38,71,54,2,44,82,72,16,35,32,26,142,226,127,22],_c [qak,qaM,qac,qbl,qal,qao,qah,qap,qbz,qaq,qbD,qbC,qcb,qdJ,qbf,qbg,qba,qc1,qcg,qe7] [52,211,396,214,296,96,99,416,148,416,52,37,515,192,185,411,186,312,256,6],_c [qak,qaM,qad,qaJ,qal,qam,qao,qaD,qa8,qaq,qcb,qcH,qbg,qba,qcp,qc2,qcg,qdX] [38,110,16,129,64,8,18,21,24,208,43,42,144,36,132,52,43,104],_c [qak,qaM,qal,qam,qao,qaD,qap,qaq,qcb,qcH,qbO,qba,qcp,qbU,qcg,qcG,qdd,qdX] [2,44,8,4,2,12,6,16,4,17,1,4,48,7,4,32,2,18],_c [qak,qaM,qaJ,qal,qaS,qaD,qbH,qch,qaq,qbD,qcH,qdK,qcp,qcG,qdh,qeZ,qdX] [52,468,32,28,38,155,14,15,416,180,176,134,692,504,104,76,96],_c [qak,qaa,qae,qal,qam,qaO,qao,qaD,qa8,qaq,qbE,qbf,qbO,qcp,qbU,qcG,qe0,qdX] [78,8,20,228,54,36,96,24,60,384,96,8,11,216,48,8,192,192],_c [qak,qaM,qad,qal,qam,qaD,qbH,qaq,qcb,qbE,qcH,qbV,qcp,qbU,qcg,qcG,qdX] [4,38,8,8,2,12,2,32,2,8,18,1,54,6,2,38,16],_c [qak,qaM,qad,qal,qbI,qam,qao,qaD,qa8,qap,qaG,qaq,qcb,qcH,qbf,qba,qcp,qbU,qdH,qd0] [38,140,16,64,36,8,18,36,24,52,36,208,28,21,108,36,192,51,116,92],_c [qak,qaM,qad,qal,qa6,qbI,qam,qao,qaD,qa8,qaG,qaq,qcb,qcH,qbf,qba,qcp,qbU,qcG,qbK] [38,68,16,64,24,7,8,18,12,24,7,208,28,20,21,36,96,4,68,52],_c [qak,qaa,qae,qaJ,qal,qbI,qam,qan,qck,qao,qah,qaG,qaq,qbE,qau,qbp,qbf,qcr,qe7,qdH] [2,116,67,2,32,2,16,1,2,14,14,2,12,4,130,181,123,56,28,9],_c [qak,qaM,qaa,qaB,qbl,qbG,qag,qal,qa6,qch,qa8,qap,qaq,qbA,qcb,qcY,qcz,qcg] [24,62,20,26,34,15,5,504,36,1,12,36,144,50,22,160,28,42],_c [qak,qaM,qaa,qaB,qbl,qal,qa6,qam,qao,qah,qch,qap,qaq,qbC,qcb,qbU,qcY,qcz,qcg,qe7] [5,4,30,2,16,256,10,8,3,1,3,10,40,10,4,4,80,12,14,6],_c [qak,qaa,qae,qal,qa6,qam,qao,qah,qaq,qar,qcb,qbM,qbE,qau,qbf,qcr,qcz,qcg,qe7] [5,6,2,26,38,13,8,8,40,46,10,18,10,24,6,32,8,10,16],_c [qak,qaM,qal,qa6,qam,qan,qao,qah,qaq,qaX,qcb,qbM,qbE,qau,qbf,qba,qcr,qcg,qe7] [17,36,204,106,34,20,17,4,136,136,34,38,34,68,20,26,16,14,8],_c [qak,qaa,qad,qa6,qbI,qam,qao,qah,qap,qaG,qcd,qaq,qa7,qcb,qbE,qbf,qba,qcr,qc0,qcg,qe7] [5,28,10,36,7,15,10,6,6,7,10,40,50,10,4,19,8,24,10,12,12],_c [qak,qaa,qad,qa6,qbI,qck,qao,qah,qaG,qbm,qbx,qaq,qca,qcb,qbE,qbf,qba,qcr,qbU,qc0,qe7] [40,116,56,144,4,8,50,16,4,90,30,304,26,72,80,158,39,64,29,60,61],_c [qak,qal,qa6,qam,qao,qah,qar,qaq,qca,qcb,qbM,qbE,qau,qbv,qcr,qbU,qe7] [3,16,22,8,5,4,28,24,6,6,10,6,12,4,16,2,10],_c [qak,qaM,qad,qa6,qbI,qaW,qaG,qbz,qce,qaq,qcb,qbM,qc7,qbE,qbf,qcl,qdH] [1,4,6,6,2,2,2,3,4,8,2,10,2,2,8,8,8],_c [qak,qaM,qa6,qao,qap,qbz,qce,qaq,qa7,qcb,qbf,qcI,qba,qc0,qdH] [2,8,12,7,4,9,10,16,8,4,8,8,14,6,4],_c [qak,qaM,qal,qa6,qbI,qam,qap,qaG,qbx,qaq,qa7,qcb,qdq,qau,qbf,qdH] [2,8,24,12,1,2,4,1,4,16,12,4,20,8,7,4],_c [qak,qaM,qaB,qaJ,qal,qbI,qam,qck,qao,qaD,qch,qap,qaG,qaq,qau,qbf,qbU,qaK,qe7,qdH] [42,476,284,52,192,21,96,12,54,66,10,84,21,312,56,63,240,648,108,84],_c [qbf,qdM] [1,1],_c [qak,qaB,qbl,qaN,qbG,qag,qal,qa6,qam,qao,qah,qch,qap,qda,qaq,qbA,qdM,qbU,qcg,qe7] [30,20,38,28,23,39,72,60,36,6,3,16,60,224,240,66,62,6,62,12],_c [qak,qaB,qbl,qaN,qbG,qal,qa6,qbI,qam,qao,qaD,qbH,qap,qaG,qda,qaq,qbC,qdM,qbU,qcg,qe7] [32,188,152,4,4,112,44,5,36,24,32,20,64,5,720,256,88,253,112,72,48],_c [qak,qal,qam,qao,qah,qa8,qap,qbj,qaq,qau,qbR,qbF,qbd,qbU,qdG,qe7,qdX] [76,272,72,124,32,64,88,160,352,304,200,136,224,26,79,248,88],_c [qab,qac,qa6,qbI,qah,qaG,qbM,qbR,qbF,qbd,qdI,qdH] [9,16,4,3,4,3,16,20,12,20,4,12],_c [qak,qab,qaB,qad,qal,qbI,qam,qaD,qap,qaG,qaq,qbD,qbM,qbR,qbJ,qbd,qbU,qdH] [2,66,64,1,4,22,2,16,4,22,16,3,72,48,116,52,32,88],_c [qaa,qab,qac,qaN,qag,qbI,qah,qaG,qbM,qcE,qbR,qdH] [3,5,4,5,1,1,1,1,4,2,5,3],_c [qal,qb3,qcY] [3,1,1],_c [qak,qaM,qaJ,qag,qal,qbI,qam,qao,qap,qaG,qaq,qar,qau,qdM,qbg,qba,qcg] [2,4,16,16,8,1,4,2,4,1,16,16,8,13,12,4,12],_c [qak,qaM,qaN,qag,qal,qbI,qam,qao,qap,qaG,qbj,qaq,qaX,qau,qdM,qba,qcg] [2,4,4,16,56,1,12,10,4,1,16,16,32,40,13,20,12],_c [qak,qag,qam,qaO,qao,qap,qbj,qaq,qa7,qbA,qau,qdM,qba,qc0,qcg,qdX] [1,8,3,2,2,2,8,8,10,4,14,8,4,2,8,12],_c [qak,qaB,qaJ,qag,qam,qao,qaD,qap,qbj,qaq,qa7,qbC,qau,qcH,qdM,qbg,qba,qc0,qcg,qdX] [31,28,146,241,129,98,7,62,208,248,382,37,392,14,352,84,196,86,278,444],_c [qak,qaB,qad,qag,qal,qam,qaD,qbw,qaq,qbD,qbE,qbT,qdM,qbU,qcg,qe7,qeZ,qdX] [2,56,1,2,4,2,14,34,16,3,4,4,36,42,36,14,14,20],_c [qak,qaM,qcn,qag,qal,qbI,qam,qao,qaG,qaq,qca,qar,qbE,qau,qbT,qdM,qba,qbU,qe7] [2,4,8,16,8,2,4,2,2,16,8,16,4,8,4,10,3,1,1],_c [qak,qae,qag,qal,qbI,qam,qao,qaG,qaq,qaX,qbE,qau,qbT,qdM,qba,qcg] [1,2,8,24,1,5,4,1,8,14,2,8,2,5,8,4],_c [qak,qag,qan,qaS,qbx,qbj,qaq,qa7,qbA,qbE,qau,qbT,qdM,qcg,qeZ,qdX] [2,16,4,2,1,3,16,8,5,4,4,4,11,11,4,16],_c [qak,qaB,qbn,qag,qaS,qch,qbx,qb3,qbj,qaq,qbC,qbE,qau,qbT,qdM,qcg,qeZ,qdX] [9,6,6,45,9,3,35,30,9,72,5,18,22,18,25,15,18,36],_c [qak,qaM,qaB,qae,qbn,qag,qal,qam,qao,qa8,qap,qaq,qau,qbT,qdM,qcg,qe0,qdX] [75,80,108,16,28,60,186,39,72,54,96,384,62,70,60,60,144,96],_c [qak,qaM,qab,qad,qaN,qag,qal,qbI,qam,qap,qaG,qaq,qbD,qdH,qd0] [2,4,2,1,4,16,4,6,2,4,6,16,3,8,8],_c [qak,qaB,qad,qaJ,qag,qal,qbI,qam,qan,qao,qah,qbo,qch,qaG,qaq,qdM,qba,qcg,qe7,qbK] [8,8,8,4,22,22,4,12,4,4,1,2,1,4,48,6,6,2,2,16],_c [qak,qaa,qae,qaJ,qag,qal,qbI,qam,qaO,qck,qaH,qaq,qbD,qbM,qbE,qau,qcg] [28,16,15,31,104,56,44,28,17,8,44,208,2,56,56,19,16],_c [qaa,qbl,qcn,qal,qam,qao,qcd,qbD,qba,qbU,qcY,qe7,qdR,qdX] [6,1,2,28,2,2,2,1,3,1,8,1,6,4],_c [qaM,qaa,qbl,qcn,qbG,qal,qam,qao,qce,qbD,qba,qcY,qdR,qdX] [2,3,1,1,1,28,2,2,2,1,4,8,3,4],_c [qak,qaM,qaa,qcn,qaJ,qag,qal,qa6,qam,qao,qaq,qar,qbE,qau,qba,qbU,qe7,qdR] [2,12,8,8,4,8,8,8,4,2,16,16,4,8,3,1,1,8],_c [qak,qaM,qaa,qac,qag,qal,qa6,qam,qan,qaO,qao,qah,qaq,qaX,qbE,qau,qba,qe7,qdR] [4,4,12,4,17,64,16,12,5,8,8,1,32,40,8,24,14,2,12],_c [qak,qaM,qaa,qcn,qaJ,qbG,qag,qam,qan,qao,qap,qaq,qa7,qau,qba,qc0,qdR,qdX] [4,30,37,7,8,10,32,18,5,14,8,32,52,16,28,12,37,60],_c [qak,qaM,qaB,qaN,qal,qbI,qam,qaO,qao,qaD,qa8,qaE,qaq,qbE,qau,qbU,qe7,qd0] [115,102,716,58,242,338,43,16,84,140,78,338,608,152,86,448,168,1048],_c [qak,qaa,qaB,qad,qaN,qal,qa6,qam,qao,qah,qbH,qap,qbw,qaq,qbF,qbU,qe7,qdR,qd0] [5,6,5,4,1,16,14,5,3,1,3,10,6,40,12,4,6,6,4],_c [qak,qaa,qad,qaN,qag,qal,qa6,qao,qah,qch,qbm,qaq,qbE,qbF,qba,qbU,qe7,qdR,qd0] [24,8,32,32,8,128,116,40,4,8,64,192,48,108,43,29,37,8,20],_c [qak,qaM,qaB,qaJ,qag,qal,qa6,qaO,qch,qap,qbz,qbx,qaq,qbA,qau,qd0] [3,2,2,1,7,6,8,3,1,6,3,1,24,4,3,2],_c [qak,qaa,qac,qag,qal,qa6,qam,qaO,qao,qah,qap,qaq,qar,qau,qbF,qe7,qdR,qd0] [1,4,8,4,6,6,3,2,2,2,2,8,10,6,2,4,4,4],_c [qak,qal,qa6,qam,qaO,qao,qap,qaq,qaX,qau,qba,qd0] [1,16,8,3,2,2,2,8,10,6,4,6],_c [qak,qaM,qaa,qad,qcn,qaJ,qag,qal,qa6,qbH,qa8,qap,qbx,qaq,qbC,qcp,qd0,qfa] [52,4,21,14,17,44,32,56,108,4,24,80,44,320,11,60,28,1],_c [qak,qad,qcn,qal,qa6,qbI,qam,qao,qah,qch,qap,qaG,qaq,qa7,qbC,qbF,qbd,qcr,qe7,qd0,qfa] [16,10,5,40,96,7,20,4,4,4,32,7,128,56,7,13,24,8,8,36,21],_c [qb9,qdR] [1,1],_c [qak,qaM,qad,qaJ,qal,qa6,qbI,qam,qap,qaG,qbx,qaq,qa7,qbC,qcb,qau,qbg,qd0] [27,53,9,63,54,154,20,27,54,20,3,216,162,21,62,6,71,18],_c [qaa,qbf,qbJ] [1,1,1],_c [qak,qaa,qaB,qbl,qaN,qal,qa6,qbI,qam,qao,qaD,qap,qaG,qcd,qda,qaq,qbD,qba,qbU,qe7,qd0] [38,72,80,29,76,268,284,72,134,96,20,76,72,96,384,304,105,135,97,57,76],_c [qak,qaa,qaB,qal,qa6,qbI,qam,qao,qah,qbo,qa8,qap,qaG,qce,qda,qbh,qaq,qbJ,qba,qe7,qd0] [23,13,30,106,6,13,48,41,4,6,8,38,13,52,104,8,104,11,74,8,20],_c [qb3,qda] [1,1],_c [qb9,qdR] [1,1],_c [qak,qaa,qaB,qad,qag,qal,qbI,qam,qaD,qap,qaG,qbw,qaq,qbD,qcb,qbU,qe7,qeZ,qd0] [8,4,12,4,45,16,20,8,3,16,20,19,64,12,16,18,12,12,16],_c [qak,qab,qaB,qad,qag,qa6,qaS,qah,qch,qap,qbx,qb3,qaq,qea,qcb,qbJ,qe7,qeZ,qd0] [15,39,6,1,20,36,15,1,5,30,59,42,120,19,20,38,2,32,6],_c [qak,qab,qaB,qad,qcn,qag,qal,qbI,qam,qao,qa8,qap,qaG,qaq,qcb,qbJ,qe1,qe0,qd0] [38,27,48,16,24,36,64,21,8,18,24,52,21,208,28,80,20,36,32],_c [qak,qaa,qac,qaB,qad,qcn,qaN,qag,qal,qbI,qam,qao,qah,qa8,qap,qaG,qbw,qaq,qe7,qe6] [38,69,83,59,16,12,28,82,64,13,8,18,18,24,52,13,26,208,36,56],_c [qak,qaa,qaB,qaN,qaJ,qag,qal,qa6,qch,qa8,qap,qbx,qbj,qaq,qbA,qau,qbJ,qe6] [24,9,26,9,13,27,24,36,1,12,36,18,18,144,18,32,44,9],_c [qak,qaa,qaB,qad,qcn,qaJ,qag,qal,qa6,qch,qa8,qap,qbx,qaq,qbC,qbJ,qd0] [24,10,26,6,6,22,15,24,48,1,12,36,20,144,5,30,12],_c [qak,qaB,qcn,qae,qag,qal,qbI,qaO,qck,qao,qah,qa8,qaH,qaq,qbE,qau,qbU,qe7,qd0] [5688,6140,1082,2723,13492,6312,6746,5031,33,624,43,3156,6746,32814,8220,3759,1162,1248,10544],_c [qak,qaa,qaB,qaJ,qag,qal,qa6,qam,qan,qaO,qck,qa8,qap,qaq,qau,qbp,qfb] [57,28,4,90,84,110,112,53,56,4,16,2,112,416,126,148,28],_c [qak,qaa,qbl,qaN,qbG,qag,qal,qa6,qam,qck,qao,qah,qbH,qap,qaq,qbA,qda,qe7,qd0,qfb] [139,55,54,167,23,32,320,444,132,27,21,21,28,278,1058,195,482,42,166,55],_c [qak,qaa,qbl,qaJ,qag,qal,qa6,qam,qao,qah,qbo,qch,qap,qaq,qbC,qda,qbU,qe7,qfb] [18,80,26,12,17,54,36,28,10,6,2,7,36,128,21,168,8,20,38],_c [qak,qaa,qaB,qad,qaN,qal,qa6,qam,qao,qaD,qbH,qap,qbw,qaq,qau,qbU,qe7,qfb] [29,62,102,16,4,100,58,32,21,12,18,58,62,232,12,66,42,62],_c [qak,qaM,qaa,qcn,qag,qal,qa6,qam,qaO,qao,qaq,qar,qbE,qau,qba,qbU,qe7,qfb] [2,8,8,8,8,12,8,6,4,4,16,20,4,12,5,3,3,8],_c [qak,qaM,qaa,qcn,qae,qag,qal,qa6,qam,qaO,qao,qap,qaq,qaX,qau,qba,qfb] [1,4,6,2,2,6,28,2,6,2,5,2,8,16,10,10,6],_c [qak,qaM,qaB,qad,qcn,qaJ,qal,qa6,qam,qao,qaD,qch,qap,qaq,qa7,qea,qdG,qe7,qfb] [11,44,28,8,16,10,36,30,18,7,4,6,22,88,8,2,11,14,2],_c [qak,qaM,qaa,qaB,qaN,qag,qal,qa6,qam,qaO,qah,qa8,qap,qaq,qa7,qbA,qbv,qdI,qfb] [49,58,22,12,40,22,78,272,29,38,2,10,88,352,184,92,58,2,22],_c [qak,qaa,qaB,qaJ,qag,qal,qa6,qam,qah,qbH,qch,qap,qbx,qaq,qbC,qau,qbv,qdI,qfb] [22,29,11,13,38,44,44,13,5,9,2,44,36,176,9,8,10,5,11]]
private theorem _k9:FQ.YKv 22 _c9=true:=by decide +kernel
@[reducible] private noncomputable def _c10:List FQ.C:=[_c [qak,qaa,qaB,qad,qaN,qaJ,qag,qal,qa6,qam,qan,qao,qah,qbo,qaq,qba,qe7,qdR,qbK] [19,5,18,20,1,7,15,50,38,28,10,9,3,6,104,12,6,5,38],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qaE,qbu,qca,qbD,qbM,qbE,qco] [6,48,41,28,3,49,12,12,18,6,7,18,41,41,9,12,12,14],_c [qak,qay,qaa,qab,qad,qcn,qaJ,qal,qbI,qam,qap,qaG,qbu,qca,qar,qbM] [2,16,12,5,4,8,4,4,3,2,4,3,16,4,12,8],_c [qak,qay,qaa,qab,qad,qae,qaJ,qal,qbI,qam,qao,qap,qaG,qbu,qaX,qbM,qba] [1,8,8,6,4,2,2,16,2,3,2,2,2,8,10,6,4],_c [qak,qaM,qab,qad,qaN,qal,qbI,qam,qap,qaG,qbu,qbD,qaq,qbM,qcf] [2,4,2,1,4,4,6,2,4,6,16,3,16,8,8],_c [qak,qaa,qad,qcn,qaJ,qbG,qal,qbI,qam,qan,qcP,qap,qaG,qbu,qa7,qaq,qbM,qaj] [6,13,30,2,12,9,12,13,6,5,11,12,13,48,36,48,4,58],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qbI,qam,qao,qap,qaG,qcd,qbu,qa7,qbD,qaq,qba,qcg] [2,5,7,2,2,4,8,5,4,2,4,5,2,16,8,2,16,4,2],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qbI,qao,qap,qaG,qbm,qbu,qbD,qaq,qba,qcg] [2,3,7,2,4,4,8,3,2,4,3,4,16,2,16,4,4],_c [qak,qaM,qaa,qal,qbI,qaO,qap,qaG,qbz,qce,qbu,qa7,qbA,qaq,qbE,qau] [3,5,5,6,5,6,4,5,3,2,24,12,7,24,2,4],_c [qak,qaM,qaa,qad,qcn,qaJ,qal,qbI,qap,qaG,qbz,qbx,qbu,qa7,qbC,qaq,qbE,qau] [9,26,29,3,3,18,18,15,12,15,9,1,72,36,7,72,6,2],_c [qaa,qca,qdC] [1,1,1],_c [qak,qay,qaa,qad,qae,qaJ,qbG,qal,qbI,qam,qan,qcP,qap,qaG,qa7,qdD,qbM,qaj] [6,48,13,168,46,60,9,12,13,6,5,13,12,13,36,48,4,246],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qaD,qap,qar,qaG,qbu,qca,qbM,qcT] [24,192,74,40,48,106,48,48,36,24,10,48,144,36,182,38,96,5],_c [qak,qay,qaa,qaB,qaJ,qal,qbI,qam,qaO,qch,qap,qaG,qbf,qbu,qbA,qda,qbE] [8,64,56,8,4,16,7,8,4,4,4,7,49,28,10,20,12],_c [qak,qay,qaa,qcn,qaJ,qal,qbI,qam,qap,qaG,qbf,qbu,qa7,qbD,qbC,qda,qbE] [5,40,42,2,10,10,11,5,6,11,23,40,22,2,4,10,4],_c [qak,qay,qab,qaB,qa5,qaN,qaJ,qal,qbI,qam,qaD,qaG,qbh,qbu,qa7,qbM,qbE,qcf,qcT] [7,56,13,24,42,8,6,14,21,7,6,21,14,50,42,14,14,34,3],_c [qak,qay,qaa,qaB,qa5,qaJ,qal,qbI,qao,qaD,qap,qaG,qbm,qbh,qbu,qa7,qdD,qba,qcg,qcT] [32,256,102,40,128,138,128,48,32,10,64,48,64,64,172,128,74,64,54,5],_c [qak,qay,qaa,qaB,qbl,qaJ,qbG,qal,qbI,qam,qaD,qbo,qap,qaG,qda,qbu,qbA,qdD,qcg,qcT] [352,2048,738,792,192,430,160,608,176,352,78,96,704,176,1856,900,608,206,562,39],_c [qak,qay,qaa,qbl,qcn,qaJ,qal,qap,qbz,qda,qbu,qa7,qbC,qcg,qdX] [2,16,27,6,11,4,4,4,2,28,16,8,5,17,12],_c [qak,qay,qaa,qac,qaB,qaJ,qal,qbI,qap,qaW,qaG,qbz,qda,qbh,qbu,qbC,qdD,qd0] [10,80,23,53,53,24,20,7,20,20,7,30,4,4,76,8,4,8],_c [qak,qay,qaa,qaB,qcn,qaJ,qal,qbI,qaD,qaW,qaG,qbz,qda,qbu,qbC,qcg,qcT,qbK] [24,192,62,88,46,48,48,12,22,48,12,72,48,170,24,2,11,48],_c [qb3,qda] [1,1],_c [qak,qay,qaa,qad,qcn,qaJ,qal,qbI,qam,qao,qap,qaG,qbm,qbf,qbu,qbD,qbE,qba] [6,48,52,5,4,12,20,12,2,4,4,12,8,40,48,7,8,8],_c [qak,qay,qaa,qaB,qa5,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qbm,qbh,qbu,qa7,qdD,qbE,qba,qcT] [113,904,210,256,506,408,398,210,27,86,64,118,210,172,226,658,506,182,108,172,32],_c [qak,qay,qaa,qaB,qad,qcn,qaJ,qal,qbI,qam,qao,qaD,qap,qaG,qbm,qb3,qbu,qa7,qbE,qba,qcT] [73,584,126,320,146,182,146,270,126,11,62,80,102,126,124,314,504,314,44,124,40],_c [qak,qay,qaa,qad,qa5,qcn,qaJ,qal,qbI,qao,qap,qaW,qaG,qbz,qcd,qbf,qbu,qbE,qba] [10,80,84,20,44,4,20,36,7,8,12,20,7,38,8,77,80,8,16],_c [qak,qay,qab,qaB,qa5,qaJ,qal,qbI,qao,qaD,qaW,qaG,qbz,qcd,qbh,qbu,qbM,qbE,qba,qcf,qcT] [6,48,13,24,32,12,16,7,2,6,12,7,20,2,12,42,4,12,4,20,3],_c [qak,qay,qaa,qcn,qaJ,qal,qam,qao,qap,qbz,qcd,qda,qbh,qbu,qa7,qba,qcg,qdX] [1,8,21,13,2,12,5,5,2,1,5,4,2,8,14,10,21,16],_c [qak,qay,qaa,qac,qaB,qa5,qaJ,qal,qbI,qam,qao,qap,qaG,qcd,qbh,qbu,qa7,qdD,qba,qd0] [5,40,13,25,25,22,12,18,13,9,4,10,13,4,10,38,38,2,8,4],_c [qak,qay,qaa,qaB,qa5,qcn,qaJ,qal,qbI,qao,qaD,qaW,qaG,qbz,qcd,qbh,qbu,qdD,qba,qcT,qbK] [4,32,2,16,16,5,11,16,2,4,4,8,2,16,4,8,25,3,8,2,8],_c [qak,qay,qaa,qaB,qad,qaJ,qal,qbI,qao,qaD,qap,qaW,qaG,qbz,qcd,qb3,qbu,qdD,qbE,qba,qcT] [188,1504,104,552,376,672,732,104,178,138,336,376,104,742,178,772,1070,296,40,356,69],_c [qak,qaM,qaN,qal,qbI,qaO,qap,qaW,qaG,qbz,qbu,qbA,qea,qbE,qau,qaq] [3,2,2,6,2,4,4,6,2,9,24,5,2,2,2,24],_c [qak,qaM,qaa,qad,qaJ,qal,qbI,qap,qaW,qaG,qbz,qbx,qbu,qbC,qea,qbE,qaq] [3,5,5,1,6,6,2,4,6,2,9,1,24,2,1,2,24],_c [qak,qay,qab,qaB,qbl,qaJ,qal,qbI,qam,qaD,qap,qaG,qbx,qa7,qbD,qea,qdD,qbq,qcT,qdH] [2,86,10,40,1,10,4,4,2,10,4,4,4,8,1,4,6,70,5,10],_c [qak,qay,qaa,qac,qaB,qbl,qaN,qaJ,qal,qam,qan,qap,qbx,qbu,qa7,qea,qdR,qdX] [2,16,7,8,8,2,1,3,4,2,3,4,6,16,12,6,13,16],_c [qak,qay,qaa,qaN,qaJ,qbG,qal,qbI,qam,qap,qaG,qbu,qa7,qbA,qdD,qau,qd0] [12,96,26,43,8,8,24,26,12,24,26,69,72,20,27,8,8],_c [qak,qay,qaa,qad,qaN,qaJ,qal,qbI,qam,qap,qaG,qbx,qbu,qa7,qbC,qdD,qau,qd0] [36,288,134,12,71,84,72,78,36,72,78,4,205,216,28,83,8,24],_c [qak,qay,qab,qaB,qad,qaN,qaJ,qal,qbI,qam,qaD,qbo,qaG,qbx,qbu,qa7,qea,qdD,qcT,qbK] [8,48,3,26,2,2,8,14,5,8,4,2,5,14,22,4,8,4,2,16],_c [qak,qay,qaa,qac,qad,qaN,qaJ,qal,qbI,qam,qah,qaG,qcd,qbu,qa7,qdD,qbM,qbE,qc6,qei] [8,64,24,56,28,54,4,16,24,8,14,24,6,36,48,42,16,16,7,24],_c [qak,qay,qaa,qac,qad,qaN,qal,qbI,qam,qao,qah,qaG,qcd,qbf,qbu,qa7,qbD,qbE,qba,qc6] [4,32,48,24,3,8,12,11,6,2,6,11,2,37,38,8,5,8,4,3],_c [qak,qay,qaa,qac,qbl,qa5,qaJ,qal,qam,qao,qah,qbu,qca,qa7,qdD,qbE,qeu,qba,qc6,qdX] [4,32,126,184,40,72,2,56,28,24,46,36,126,72,90,8,24,48,23,88],_c [qak,qay,qaa,qac,qa5,qaN,qal,qbI,qam,qao,qah,qap,qaG,qcd,qbh,qbu,qa7,qdD,qba,qc6,qd0] [8,64,22,48,40,53,24,22,12,4,12,16,22,4,16,39,56,37,8,6,16],_c [qak,qay,qaa,qa5,qaN,qaJ,qal,qbI,qam,qao,qaG,qbu,qa7,qdD,qeu,qba,qbK] [4,32,10,32,3,8,16,10,8,4,10,21,32,19,4,8,8],_c [qak,qay,qaa,qac,qaN,qal,qbI,qam,qao,qah,qap,qaG,qcd,qda,qbh,qbu,qca,qa7,qev,qba,qc6] [8,64,144,280,200,32,20,16,8,70,16,20,54,152,108,42,124,64,46,16,35],_c [qak,qay,qaa,qac,qad,qaN,qal,qbI,qam,qao,qah,qap,qaG,qcd,qb3,qbu,qa7,qdD,qba,qc6,qej] [12,96,30,48,8,69,48,30,24,12,12,24,30,4,112,63,96,45,24,6,32],_c [qak,qay,qaa,qab,qac,qad,qaN,qal,qbI,qam,qan,qah,qap,qaG,qbu,qa7,qd9,qc6] [2,16,20,16,8,4,4,64,4,2,2,2,4,4,18,12,12,1],_c [qak,qay,qab,qad,qaN,qbI,qam,qaG,qbu,qa7,qbD,qbM,qc7,qbE,qfc,qcf] [2,4,2,3,4,6,2,6,16,8,1,4,4,4,12,8],_c [qaa,qac,qbG,qam,qao,qah,qce,qbu,qa7,qc7,qba,qcg,qc6,qdX] [8,8,2,4,4,2,4,2,8,8,8,8,1,8],_c [qak,qay,qaa,qac,qad,qaN,qbI,qam,qao,qah,qbo,qap,qaG,qce,qbu,qdD,qc7,qba,qfc,qc6,qd0] [12,36,10,12,12,31,10,20,8,8,4,24,10,4,9,27,36,16,28,4,16],_c [qak,qay,qaa,qac,qad,qaN,qbI,qam,qah,qbo,qaG,qbx,qbu,qdD,qc7,qau,qfc,qcg,qc6,qbK] [44,28,30,36,12,61,22,44,24,12,22,76,139,33,76,80,228,8,12,88],_c [qak,qay,qaa,qbl,qal,qbI,qam,qao,qap,qaG,qce,qca,qbD,qdD,qba,qfd,qfe,qc1] [7,158,32,53,100,25,50,43,56,25,51,7,32,56,86,70,102,42],_c [qay,qaa,qab,qaN,qbI,qaG,qce,qbA,qbM,qff,qfe] [12,12,11,4,1,1,4,2,4,4,12],_c [qay,qaa,qab,qaN,qaJ,qal,qbI,qam,qao,qaG,qce,qbD,qbC,qbM,qba,qff,qfe] [84,90,77,14,6,24,9,12,12,9,34,6,2,12,24,20,84],_c [qak,qay,qaa,qac,qaB,qad,qaN,qal,qbI,qam,qao,qah,qbo,qap,qaG,qce,qbu,qc7,qba,qc2,qc6] [6,32,5,47,41,6,2,14,5,10,4,4,2,4,5,2,18,4,8,8,2],_c [qak,qay,qaa,qab,qac,qad,qae,qaN,qbI,qam,qah,qbo,qap,qaG,qbx,qbu,qa7,qdq,qef,qc6] [24,160,228,202,76,52,16,28,26,24,24,4,48,26,44,148,56,191,47,12],_c [qak,qay,qaa,qab,qcn,qae,qaJ,qal,qbI,qam,qcP,qap,qaH,qbu,qca,qbD,qbM] [6,48,55,43,5,17,12,12,18,6,2,12,18,48,12,9,24],_c [qfg,qay,qaa,qab,qac,qad,qae,qaJ,qaf,qbG,qah,qfh,qfi,qfj,qe8,qaj] [4,12,12,12,12,36,8,6,6,6,3,5,24,12,6,48],_c [qfg,qaM,qay,qa5,qaJ,qaf,qag,qfh,qfi,qar,qfj,qau] [1,4,4,8,2,2,2,1,8,4,4,4],_c [qfg,qay,qad,qa5,qag,qan,qbe,qaO,qfh,qfi,qaX,qfj,qau] [1,4,2,12,1,1,1,2,1,12,4,8,2],_c [qfg,qay,qad,qa5,qaJ,qbI,qaO,qfh,qfi,qaE,qa7,qfj,qau] [11,36,7,84,11,3,7,13,72,3,12,36,21],_c [qfg,qaM,qay,qa5,qaJ,qa6,qfh,qfi,qa7,qar,qfj,qau] [1,2,4,10,2,2,1,8,2,2,4,4],_c [qfg,qay,qaa,qab,qac,qad,qa5,qaN,qbG,qag,qah,qfh,qfi,qaG,qaY,qfj,qe8] [1,4,2,1,4,2,8,2,1,3,1,1,12,1,1,8,2],_c [qfg,qaM,qay,qa5,qaJ,qa6,qaO,qfh,qfi,qar,qbD,qfj,qau] [19,28,68,136,30,16,4,21,136,28,4,68,56],_c [qfg,qay,qab,qad,qa5,qaJ,qa6,qbI,qfk,qfl,qfi,qaW,qaG,qb9,qbD,qfj] [60,60,21,21,104,4,32,7,64,36,104,484,7,28,15,52],_c [qca,qb9] [1,1],_c [qfg,qac,qa5,qah,qfk,qfi,qaW,qfj,qe8,qbd] [3,4,8,1,4,8,28,4,2,4],_c [qfg,qay,qab,qac,qad,qbG,qbI,qah,qfl,qfi,qaW,qaG,qca,qbD,qcb,qfj,qe8,qbR,qbg] [2,12,13,20,3,2,5,5,4,8,4,5,1,5,19,4,10,5,18],_c [qfg,qaM,qay,qad,qbG,qbI,qfl,qfi,qaW,qaG,qbf,qbD,qcb,qfj,qbg,qcf] [2,10,12,3,2,5,4,8,4,5,13,5,14,4,18,4],_c [qfg,qay,qaa,qac,qad,qa5,qaN,qbG,qah,qfh,qfi,qbf,qfj,qe8,qcg] [4,12,6,12,4,16,6,2,3,5,24,4,12,6,2],_c [qfg,qay,qaa,qac,qaB,qa5,qaN,qbG,qbI,qah,qfh,qfi,qaG,qbh,qa7,qfj,qe8,qbT] [14,44,2,22,2,64,16,8,2,5,17,88,2,16,8,44,10,6],_c [qfg,qac,qaN,qah,qfk,qfi,qaW,qb3,qfj,qe8] [3,4,4,1,4,8,28,8,4,2],_c [qfg,qay,qa5,qaJ,qbG,qag,qbI,qaO,qfh,qfi,qaH,qa7,qfj,qau] [12,44,108,4,3,13,8,18,13,88,8,32,44,42],_c [qfg,qay,qaa,qaB,qa5,qaJ,qcs,qaD,qfh,qfi,qbf,qfj,qe9,qeo] [2,4,16,4,8,2,8,1,3,8,16,4,2,8],_c [qfg,qaM,qay,qad,qa5,qcn,qae,qaJ,qfi,qar,qfj,qer] [1,41,8,9,16,5,3,4,16,20,8,13],_c [qfg,qay,qaB,qa5,qcn,qaf,qbG,qaO,qaD,qfh,qfi,qbh,qar,qfj,qe9] [39,128,4,220,52,9,9,64,1,46,256,82,44,128,2],_c [qfg,qbW,qay,qad,qcn,qaJ,qcP,qck,qfi,qb3,qar,qfj] [15,11,105,26,4,47,25,13,240,240,40,120],_c [qfg,qbW,qay,qaB,qad,qa5,qae,qag,qcs,qbb,qaO,qaD,qfi,qaX,qfj,qe9] [3,32,56,20,30,116,6,34,8,34,12,5,116,68,92,10],_c [qfg,qay,qaB,qa5,qcn,qaJ,qcs,qaD,qfh,qfi,qfj,qe9,qeo] [2,4,20,8,8,2,8,5,3,8,4,10,12],_c [qfg,qbW,qay,qad,qa5,qcn,qaJ,qfm,qfi,qar,qfj,qer] [1,41,49,6,16,2,4,3,16,20,8,13]]
private theorem _k10:FQ.YKv 22 _c10=true:=by decide +kernel
@[reducible] private noncomputable def _c11:List FQ.C:=[_c [qfg,qbW,qay,qaB,qad,qa5,qaJ,qbI,qaD,qfk,qfl,qfi,qaW,qaE,qa7,qfj,qe9] [157,136,216,68,48,424,108,20,17,188,48,344,1364,20,80,172,34],_c [qfg,qay,qab,qad,qa5,qaJ,qbI,qfk,qfl,qfh,qfi,qaW,qaG,qb9,qa7,qfj] [36,44,9,20,84,4,3,32,20,8,72,244,3,12,12,36],_c [qfg,qbW,qay,qaa,qad,qa5,qcn,qaJ,qbI,qfh,qfi,qaG,qcd,qca,qa7,qfj] [11,7,43,12,14,56,5,18,3,13,72,3,7,9,12,36],_c [qfg,qbW,qay,qaa,qcn,qa6,qbI,qfk,qfl,qfh,qfi,qaW,qaG,qce,qca,qa7,qbA,qfj] [52,13,77,17,4,12,5,48,32,8,96,368,5,32,12,32,32,48],_c [qfg,qbW,qay,qaa,qcn,qaJ,qbI,qfh,qfi,qaG,qce,qca,qa7,qbC,qfj] [11,21,57,26,5,18,3,13,72,3,14,9,12,7,36],_c [qfg,qay,qaB,qad,qa5,qcn,qbG,qag,qbI,qaD,qfk,qfl,qfi,qaW,qaH,qa7,qfj,qe9] [259,212,24,85,440,48,17,53,35,6,284,156,368,2144,35,140,184,12],_c [qfg,qay,qad,qaJ,qcs,qal,qaO,qfh,qfn,qeo,qbF] [5,12,4,2,12,24,4,7,12,12,36],_c [qfg,qbW,qay,qad,qcn,qae,qaJ,qal,qar,qfn,qer] [1,41,49,9,5,3,4,16,20,8,13],_c [qfg,qay,qad,qcn,qae,qaJ,qaf,qag,qal,qar,qfn,qbJ] [1,8,9,5,3,4,13,13,16,20,8,15],_c [qfg,qbW,qay,qad,qaJ,qal,qfk,qfl,qfh,qaW,qar,qfn] [11,4,12,4,6,24,12,4,1,88,4,12],_c [qfg,qay,qad,qaJ,qag,qal,qan,qfk,qfl,qfh,qaW,qaX,qfn] [8,8,4,2,1,20,1,8,4,1,60,4,8],_c [qfg,qay,qad,qa5,qaJ,qal,qbI,qfk,qfl,qfh,qaW,qaE,qa7,qfn] [135,116,56,48,58,288,12,140,56,17,1036,12,48,144],_c [qfg,qay,qab,qad,qa5,qaJ,qal,qbI,qfk,qfl,qfh,qaW,qaG,qb9,qa7,qfn] [36,44,9,20,12,4,72,3,32,20,8,244,3,12,12,36],_c [qfg,qaJ,qal,qfk,qaW,qfn,qaw] [3,2,8,4,28,4,1],_c [qfg,qbW,qay,qaa,qad,qaJ,qal,qa6,qbI,qfh,qaG,qcd,qca,qa7,qfn,qaP] [12,15,63,15,24,32,96,20,7,12,7,12,8,48,48,4],_c [qfg,qbW,qay,qaa,qad,qaJ,qag,qal,qfh,qaW,qbm,qca,qfn,qaP] [3,4,16,4,6,10,4,24,3,6,6,4,12,2],_c [qfg,qaM,qay,qaa,qad,qa5,qcn,qaJ,qbG,qag,qal,qan,qca,qa7,qbN,qfn] [1,8,8,11,6,8,3,4,3,13,16,5,11,20,20,8],_c [qfg,qaM,qab,qad,qaN,qag,qal,qbI,qfh,qaW,qaG,qbz,qce,qaq,qbM,qfn,qcf] [1,6,3,2,2,2,8,1,1,2,1,2,2,4,4,4,4],_c [qfg,qaM,qaa,qcn,qaJ,qfk,qfl,qfh,qaW,qbz,qce,qbA,qaq,qc7,qfn,qcg] [97,144,24,4,6,84,56,23,660,16,56,56,124,192,96,24],_c [qfg,qaM,qaa,qcn,qaJ,qfh,qaW,qbz,qce,qbC,qaq,qc7,qfn,qcg] [11,54,23,5,18,13,6,6,14,7,36,72,36,9],_c [qfg,qaM,qab,qad,qae,qbn,qag,qal,qfl,qaW,qbz,qaq,qfo,qfn,qdH] [1,4,3,5,1,2,7,14,2,7,5,6,10,2,3],_c [qfg,qac,qad,qal,qah,qfk,qfl,qaW,qaq,qfn,qfp] [7,4,4,8,1,8,4,60,4,4,2],_c [qfg,qaa,qab,qac,qad,qa6,qbI,qah,qfq,qfl,qfi,qaW,qaG,qce,qaq,qfr,qcl,qfs,qft,qfu] [6,12,10,35,18,8,2,10,5,10,16,20,2,8,28,16,38,11,12,8],_c [qfg,qaa,qaB,qad,qbn,qag,qaD,qfl,qaW,qbx,qa7,qaq,qfo,qfv,qcl,qfs,qfu,qbY,qdR] [69,51,80,262,491,61,20,272,272,10,20,280,40,20,240,49,264,488,51],_c [qfg,qaM,qad,qbG,qfk,qfl,qfi,qaW,qbz,qaq,qcl,qb2,qfw] [64,16,64,10,70,44,30,539,5,48,78,30,16],_c [qfg,qad,qbn,qao,qfk,qfl,qfi,qaW,qaq,qbF,qfx,qfu,qfy,qfz] [33,8,56,10,36,28,20,270,20,52,10,20,5,22],_c [qfg,qaM,qad,qcn,qbG,qfl,qaW,qbz,qaq,qcl,qfA,qfz] [3,32,48,20,20,8,18,10,16,76,15,18],_c [qfg,qad,qbn,qfl,qfh,qaW,qaq,qbJ,qcl,qfz] [7,12,20,12,5,12,24,8,4,2],_c [qfg,qaM,qad,qcn,qaJ,qag,qaS,qaW,qbz,qaq,qfo,qfn,qcl,qfB,qb2] [1,34,14,16,4,6,7,10,3,8,6,8,16,7,8],_c [qfg,qaB,qad,qae,qbn,qbG,qaD,qfk,qfi,qaW,qbz,qaq,qcl,qfC,qft,qfu] [35,60,452,124,136,40,15,44,120,328,20,16,692,188,30,60],_c [qbI,qaG,qbf,qfD,qcI,qfE,qfF] [1,1,3,4,16,4,4],_c [qaM,qaa,qbG,qbI,qfi,qaG,qce,qbA,qbd,qfD,qfu,qbY,qfw,qfG] [7,10,3,1,48,1,10,8,3,4,48,48,3,9],_c [qfg,qaa,qbn,qbG,qbI,qfl,qfi,qaW,qaG,qce,qbf,qbC,qaq,qfD,qfH,qfu,qbY,qfG] [11,352,154,18,4,66,280,11,4,40,258,16,22,16,55,390,500,58],_c [qfg,qaM,qbl,qa6,qfk,qfi,qaW,qbz,qce,qa7,qbA,qaq,qbd,qcI,qb2] [1,4,2,3,1,3,8,1,2,3,2,2,2,3,3],_c [qfg,qaM,qaa,qa6,qfk,qfi,qaW,qbz,qce,qa7,qbC,qaq,qbd,qb2,qfw] [14,32,12,22,16,32,121,9,12,22,6,16,44,32,20],_c [qal,qda,qfo] [1,1,1],_c [qfi,qbj,qbA,qcI,qfu,qbY,qfF] [2,2,1,2,2,2,2],_c [qfg,qaa,qa6,qfi,qaW,qbz,qce,qbj,qbC,qaq,qbd,qfD,qcI,qfu,qbY,qfw,qfF] [1,26,13,98,10,10,7,19,13,8,42,13,50,90,82,38,51],_c [qfg,qaM,qa6,qfk,qfi,qaW,qbz,qce,qbj,qa7,qbA,qaq,qbd,qcI,qfu,qfF] [2,8,6,2,12,16,2,4,10,6,7,4,4,12,6,6],_c [qfg,qaM,qaa,qa6,qfk,qfi,qaW,qbz,qce,qa7,qbC,qaq,qbd,qb2,qfw] [14,32,12,22,16,32,121,9,12,22,6,16,44,32,20],_c [qfg,qaM,qad,qa6,qfi,qaW,qbA,qaq,qbd,qfD,qfI,qfu,qfw,qfF] [1,43,4,3,16,10,8,8,13,3,10,8,9,19],_c [qfg,qaM,qaa,qad,qa6,qfi,qaW,qbz,qce,qbC,qaq,qbd,qfD,qfI,qfu,qfw,qfF] [5,159,16,76,31,80,50,16,24,8,40,73,31,34,40,53,15],_c [qfg,qaM,qad,qal,qa6,qfk,qfi,qaW,qbz,qce,qaq,qbd,qfD,qcI,qfu,qfJ] [2,8,10,2,6,2,10,19,5,10,4,4,6,10,4,14],_c [qb9,qcg] [1,1],_c [qfg,qaM,qab,qad,qaN,qa6,qbI,qfk,qfi,qaW,qaG,qbz,qce,qaq,qfD,qcI,qfu,qfK] [2,8,11,11,4,6,4,2,12,19,4,5,11,4,22,72,6,15],_c [qfg,qaa,qad,qbG,qa6,qbI,qfl,qfi,qaW,qaG,qce,qbA,qaq,qbg,qfD,qfu,qbY,qfL] [12,48,53,12,12,5,48,220,48,5,51,35,48,96,32,268,316,43],_c [qfg,qaM,qag,qfk,qfl,qfi,qaW,qbz,qce,qbA,qaq,qcI,qb2] [6,8,6,6,4,6,51,5,4,4,8,2,6],_c [qfg,qaM,qad,qaJ,qa6,qfl,qfi,qaW,qbz,qce,qa7,qbC,qaq,qcb,qbg,qfD,qfu] [66,168,168,84,278,160,96,289,129,108,262,50,368,100,400,16,48],_c [qfg,qab,qbn,qag,qfl,qaW,qbx,qaq,qfo,qcz,qbF,qcI,qfu,qfz,qfE] [1,3,17,1,4,4,4,4,8,8,3,4,4,9,3],_c [qfg,qab,qcn,qal,qfh,qaW,qbz,qaq,qfo,qfn,qbJ,qcI,qfz,qfE] [11,12,20,84,13,6,6,36,12,36,52,28,18,12],_c [qfg,qaM,qaa,qad,qcn,qag,qaS,qaW,qbx,qaq,qfo,qfn,qfM,qfz,qfN,qfG] [1,44,1,18,29,3,10,10,2,8,4,8,10,4,4,1],_c [qfg,qaa,qad,qbn,qa6,qbI,qao,qfl,qfi,qaW,qaG,qce,qaq,qfD,qbF,qfu,qbY,qfO,qfz] [8,1,4,156,4,1,20,40,8,20,1,4,24,8,115,64,80,20,68],_c [qfg,qcn,qbn,qa6,qfi,qa7,qaq,qbF,qcI,qb2,qfy] [1,6,10,20,8,20,8,8,12,8,7],_c [qfg,qaM,qbl,qfl,qaW,qbz,qce,qbA,qaq,qcI,qfA,qfz] [3,52,12,8,18,10,20,20,16,4,15,18],_c [qfg,qaM,qaa,qcn,qfh,qfi,qaW,qbz,qce,qbC,qaq,qfu,qfA,qfz,qfP] [7,144,40,112,5,72,30,30,40,20,36,36,36,90,9],_c [qaa,qbl,qbn,qbI,qaG,qbC,qfo,qfD,qbF,qb2,qfz,qfN,qfQ] [9,8,8,1,1,4,4,4,3,4,8,20,9],_c [qaa,qbf,qbJ] [1,1,1],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaa,qac,qaB,qcn,qbn,qag,qbI,qfi,qaG,qa7,qaq,qcI,qfu,qfR,qfG] [1,7,7,7,8,14,22,5,16,5,20,8,12,8,9,2],_c [qfg,qcn,qfi,qaW,qbz,qce,qb3,qbj,qbA,qaq,qbJ,qcI,qfu,qfz,qfS] [1,16,16,10,10,20,8,20,20,8,52,12,8,30,13],_c [qfg,qaa,qaB,qcn,qfq,qfi,qaW,qbz,qce,qbj,qbC,qaq,qbJ,qfu,qfz,qfS,qfT] [1,6,1,9,1,12,5,3,3,3,3,6,22,6,9,3,6],_c [qfg,qaa,qab,qad,qcn,qfi,qaW,qbz,qce,qaq,qfu,qfz,qfS,qfN,qfG,qfU] [1,112,88,44,104,16,10,10,44,8,8,30,13,76,24,164],_c [qfg,qaM,qaa,qad,qcn,qa6,qbI,qfh,qfi,qaW,qaG,qbz,qce,qaq,qfD,qfu,qfz,qfV] [2,13,1,12,20,4,1,2,16,4,1,4,12,8,8,8,4,16],_c [qfg,qaM,qad,qcn,qaJ,qag,qa6,qfi,qaW,qbz,qce,qaq,qaK,qfD,qcI,qfu] [1,13,18,20,4,2,11,16,10,10,18,8,25,11,20,8],_c [qfg,qaM,qab,qad,qaJ,qal,qfk,qfl,qfh,qaW,qbz,qaq,qfW,qfX,qfY] [18,22,6,10,2,42,16,10,4,125,3,22,3,21,6],_c [qal,qda,qfo] [1,1,1],_c [qb9,qfZ] [1,1],_c [qfg,qad,qbn,qag,qfk,qfl,qaW,qbx,qaq,qax,qbF,qfy,qf0] [4,2,8,2,4,4,32,2,4,2,6,1,1],_c [qfg,qaM,qad,qcn,qbn,qag,qfl,qaW,qbz,qce,qaq,qcl,qf1] [3,22,18,12,2,10,8,18,10,10,16,16,5],_c [qbR,qbd,qcG] [1,1,1],_c [qfg,qad,qae,qbn,qag,qal,qfi,qaW,qbz,qbx,qaq,qbF,qfy,qf2] [1,18,12,46,38,8,8,10,10,18,8,74,16,9],_c [qfg,qaM,qad,qbn,qag,qal,qfi,qaW,qbz,qce,qaq,qbT,qcl,qf3] [1,34,14,2,6,8,8,10,10,14,8,20,16,7],_c [qfg,qag,qal,qfk,qfl,qfi,qaW,qbz,qce,qbA,qaq,qbd,qbJ,qf4] [14,4,14,16,6,14,123,5,6,6,10,6,16,2],_c [qfg,qaa,qal,qfk,qfh,qfi,qaW,qbz,qce,qbC,qaq,qbd,qbJ,qf4] [37,16,72,36,11,72,264,12,16,8,36,54,106,34],_c [qfg,qad,qbn,qfl,qfh,qaW,qaq,qbJ,qcl,qf5] [7,12,18,12,5,12,24,6,4,2],_c [qfg,qbn,qag,qa6,qfl,qfi,qaW,qbx,qa7,qaq,qax,qbF,qcI,qfy,qf6] [17,178,40,124,40,32,40,40,140,96,18,128,60,63,16],_c [qfg,qaM,qad,qcn,qbn,qag,qal,qa6,qfl,qaW,qbz,qce,qaq,qcI,qf7] [1,5,7,7,2,5,4,2,2,7,5,5,6,2,2],_c [qfg,qbn,qag,qal,qfi,qaW,qbz,qaq,qcG,qbF,qcI,qfy] [1,10,20,8,8,10,10,8,6,8,12,7],_c [qaa,qbf,qbJ] [1,1,1],_c [qal,qda,qfo] [1,1,1]]
private theorem _k11:FQ.YKv 22 _c11=true:=by decide +kernel
@[reducible] private noncomputable def _c12:List FQ.C:=[_c [qfg,qab,qaB,qcn,qbn,qaD,qfh,qfi,qbx,qbj,qa7,qea,qaq,qbJ,qcI,qfy,qf8] [1,2,16,6,2,4,1,8,2,2,4,2,4,28,4,2,4],_c [qfg,qab,qac,qad,qal,qbI,qah,qfq,qaW,qaG,qce,qa7,qaq,qcb,qbR,qf9] [1,6,23,3,12,3,6,1,2,3,3,6,6,9,6,6],_c [qfg,qbn,qal,qfh,qfi,qaq,qbT,qbJ,qcI,qfy] [4,4,12,5,12,12,4,8,8,3],_c [qfg,qaM,qab,qad,qbG,qfl,qaW,qbz,qea,qaq,qbd,qcl,qfA] [3,34,2,44,18,8,18,10,2,16,18,72,15],_c [qfg,qaM,qag,qal,qfk,qfi,qaW,qbz,qce,qbA,qaq,qbd,qfA,qga] [10,28,8,32,12,8,94,10,12,6,8,20,2,3],_c [qfg,qaa,qbn,qag,qan,qfl,qfi,qaW,qbf,qbA,qaq,qbY,qgb] [1,4,8,1,1,4,4,4,4,2,4,12,2],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qal,qfk,qfi,qaW,qbz,qce,qbj,qbA,qaq,qbd,qcI,qfA] [11,26,18,14,18,103,5,10,10,10,4,22,6,3],_c [qfg,qaM,qbG,qfk,qfi,qaW,qbz,qce,qbA,qaq,qbd,qcI,qb2,qgc] [60,68,10,78,90,561,15,20,20,12,56,90,90,14],_c [qfg,qaM,qbl,qfl,qaW,qbz,qce,qbA,qaq,qbd,qfA,qcD,qgd] [3,52,12,8,18,10,20,20,16,36,15,17,9],_c [qfg,qaM,qbl,qal,qa6,qfk,qfi,qaW,qbz,qce,qa7,qbA,qaq,qbd,qcF] [4,16,8,12,12,4,12,32,4,8,12,8,8,8,3],_c [qfg,qad,qbn,qfl,qaW,qaq,qbR,qbF,qfA,qge,qgf,qgg] [1,4,4,4,4,4,2,4,1,4,4,2],_c [qfg,qaM,qal,qa6,qfh,qaW,qbz,qce,qa7,qaq,qbd,qbh,qga] [1,6,8,2,1,1,1,2,2,4,2,2,1],_c [qfg,qaM,qaa,qcn,qag,qaS,qfi,qaW,qbx,qbC,qaq,qbd,qbh,qfA,qge,qgh] [1,34,6,16,1,10,8,10,4,3,8,8,10,2,12,10],_c [qbW,qbl,qam,qao,qfl,qfi,qbz,qce,qbR,qbF,qge,qgi,qgb] [2,8,3,6,2,2,1,2,6,28,2,6,2],_c [qfg,qaM,qad,qcn,qag,qaS,qaW,qbx,qbC,qaq,qcb,qbd,qge,qgh,qga] [1,38,14,12,1,10,10,4,1,8,2,2,4,10,2],_c [qal,qa6,qam,qao,qbz,qce,qa7,qbR,qbd,qbj,qbF,qgi] [4,2,1,2,1,2,2,2,2,2,6,2],_c [qaa,qcn,qfi,qbx,qbC,qbj,qbF,qge,qgj,qgb] [4,6,12,2,2,6,14,12,4,3],_c [qfg,qaa,qaB,qcn,qal,qfq,qfi,qaW,qbz,qce,qbC,qaq,qbd,qbJ,qfA] [19,48,22,48,108,22,108,80,36,48,24,108,108,238,27],_c [qfg,qaM,qaa,qal,qfi,qaW,qbz,qce,qbC,qaq,qcb,qbd,qfA,qgk] [2,56,5,16,16,20,20,18,9,16,13,21,13,12],_c [qfg,qaM,qbn,qag,qal,qfi,qaW,qbz,qce,qbC,qaq,qcb,qbT,qgl] [3,32,28,25,24,24,30,30,14,7,24,14,26,8],_c [qfg,qaM,qaa,qbl,qfh,qfi,qaW,qbz,qce,qbC,qaq,qbd,qfA,qgm,qgn] [1,14,4,2,1,4,2,2,2,2,4,6,2,4,1],_c [qfg,qaM,qaa,qcn,qfh,qfi,qaW,qbz,qce,qbC,qaq,qbd,qgm,qgo] [11,96,8,14,13,36,6,6,8,4,36,18,60,12],_c [qfg,qaM,qad,qcn,qfh,qfi,qaW,qbz,qce,qaq,qbd,qfA,qgp,qgq] [11,112,28,46,12,40,14,14,28,40,42,11,14,20],_c [qfg,qaM,qcn,qal,qfh,qaW,qbz,qce,qbC,qea,qaq,qbd,qfA,qgr] [22,120,16,76,25,20,20,16,8,16,76,60,11,38],_c [qfg,qaM,qad,qbG,qal,qfl,qfi,qaW,qbz,qce,qbA,qaq,qcb,qbg,qbf] [1,11,2,1,2,2,2,7,5,2,2,6,7,9,7],_c [qbf,qdM] [1,1],_c [qal,qda,qfo] [1,1,1],_c [qfg,qad,qae,qbG,qfl,qfi,qaW,qbz,qaq,qbg,qgs,qgt,qgu] [23,254,30,40,84,102,104,20,100,254,47,85,34],_c [qfg,qab,qad,qae,qal,qa6,qfi,qaW,qbz,qa7,qaq,qcb,qbg,qgv,qgw] [2,22,18,6,16,18,16,11,11,18,16,22,40,14,18],_c [qfg,qaM,qae,qaN,qfk,qfi,qaW,qbz,qce,qbj,qbA,qaq,qgw,qgx] [40,79,3,11,52,60,374,10,20,11,20,8,15,30],_c [qfg,qaM,qaN,qag,qal,qfh,qfi,qaW,qbz,qce,qbj,qbA,qaq,qgy] [1,6,2,2,4,1,2,2,2,2,2,2,4,1],_c [qfg,qaM,qad,qag,qfk,qfl,qaW,qbz,qce,qbA,qaq,qbg,qgz] [7,7,7,15,4,12,50,10,5,5,20,7,3],_c [qfg,qaM,qac,qad,qag,qal,qah,qfl,qfi,qaW,qbz,qce,qbC,qaq,qcb,qbg,qgA] [4,4,8,10,20,2,2,10,2,25,15,4,2,22,4,18,4],_c [qfg,qaM,qad,qaJ,qag,qal,qfh,qaW,qbz,qce,qaq,qbg,qgB] [1,6,2,4,2,4,1,2,2,2,4,2,1],_c [qfg,qaM,qad,qag,qfl,qfi,qaW,qbz,qce,qbC,qaq,qcb,qbR,qbg,qgC] [3,4,4,9,8,8,18,10,2,3,16,6,2,16,2],_c [qfg,qaM,qaB,qag,qal,qaD,qfi,qaW,qbz,qce,qbC,qaq,qcb,qbT,qbg,qgD] [1,24,8,5,8,2,8,10,10,6,3,8,6,10,12,4],_c [qfg,qaM,qbl,qal,qa6,qfh,qaW,qbz,qce,qa7,qbA,qaq,qfn,qbd,qgE] [3,18,6,24,6,3,1,1,2,10,4,12,12,6,4],_c [qfg,qaM,qab,qae,qaN,qal,qa6,qfk,qaW,qbz,qbx,qa7,qaq,qfo,qfn,qgE,qfK] [26,152,64,6,64,472,138,20,163,23,18,174,88,256,108,36,64],_c [qb9,qfL] [1,1],_c [qfg,qaM,qbG,qal,qfl,qfi,qaW,qbz,qce,qbf,qa7,qbA,qaq,qcb,qbg,qgE,qfL] [12,174,12,42,18,42,89,71,34,96,8,38,78,102,108,8,6],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qaN,qag,qal,qfh,qfi,qaW,qbz,qce,qbj,qa7,qbA,qaq,qcb,qgE,qfL] [3,21,3,3,12,3,12,4,4,5,9,4,7,12,3,4,3],_c [qfg,qaM,qad,qag,qal,qa6,qbI,qfl,qaW,qaG,qbx,qa7,qbC,qaq,qfo,qfn,qgE,qfE] [9,60,4,41,172,40,16,12,12,16,2,120,3,60,100,36,16,22],_c [qfg,qaM,qbl,qag,qal,qan,qfl,qaW,qbx,qbf,qa7,qaq,qfo,qfn,qgE,qdQ,qfF] [3,20,66,27,204,3,4,4,70,46,40,20,180,12,40,46,112],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qab,qag,qal,qan,qfl,qaW,qbx,qbj,qa7,qaq,qfo,qfn,qgE,qdQ,qfF] [3,20,46,27,204,3,4,4,70,66,40,20,180,12,40,46,112],_c [qfg,qaM,qaa,qbl,qaN,qag,qal,qan,qfi,qbx,qa7,qbA,qaq,qgE,qdT,qfF] [1,14,2,58,4,13,8,1,8,10,20,24,8,20,2,52],_c [qaa,qbl,qfi,qbC,qgF,qfu,qbY,qdT,qfF] [3,2,8,1,3,8,8,1,1],_c [qfg,qaM,qaa,qaN,qaJ,qfl,qfh,qfi,qaW,qbz,qce,qa7,qbC,qaq,qfn,qgE,qb2] [31,126,16,8,28,6,35,54,15,9,10,12,8,102,36,12,126],_c [qfg,qaM,qaa,qaN,qaJ,qal,qfl,qfh,qfi,qaW,qbz,qce,qa7,qbC,qaq,qgE,qfX] [31,126,16,8,28,126,6,35,54,15,9,10,12,8,102,12,36],_c [qcn,qbn,qa6,qbF,qgG,qfF] [1,2,1,3,1,1],_c [qfg,qaM,qad,qaJ,qal,qfh,qaW,qbz,qce,qa7,qaq,qfn,qgH,qgI,qfF] [1,12,2,6,8,1,1,1,2,2,4,4,8,2,2],_c [qfg,qaa,qaB,qad,qcn,qaJ,qal,qbI,qfq,qfi,qaW,qaG,qce,qa7,qaq,qfn,qgE,qbJ,qgH] [40,15,52,60,36,108,384,15,52,48,104,15,60,72,216,168,12,379,132],_c [qb9,qfG] [1,1],_c [qfg,qaM,qaa,qaB,qag,qaD,qfi,qa7,qaq,qbd,qgE,qgA,qfu,qbY,qfG,qfJ,qdK] [1,32,12,4,12,1,44,20,8,4,20,32,36,28,12,20,34],_c [qaM,qaa,qbl,qfi,qce,qbA,qfu,qbY,qfG] [1,1,1,4,1,1,4,4,1],_c [qfg,qaM,qaa,qac,qal,qa6,qah,qfi,qaW,qbz,qce,qa7,qbC,qaq,qfn,qbd,qgA,qdJ] [3,8,8,36,44,48,9,4,6,6,8,48,4,24,20,12,8,10],_c [qfg,qaM,qad,qah,qfq,qfi,qaW,qbz,qce,qa7,qaq,qfn,qbd,qgE,qgA,qb2,qfJ] [3,20,2,1,4,4,9,1,2,2,16,12,8,2,2,28,6],_c [qfg,qaM,qaB,qad,qag,qal,qfq,qaW,qbz,qce,qaq,qbd,qfX,qfJ] [1,10,1,3,3,12,1,5,3,3,6,3,6,6],_c [qfg,qaM,qaB,qad,qag,qal,qaD,qaW,qbz,qce,qaq,qfn,qbd,qfW,qeF,qfJ] [1,20,4,8,12,20,1,10,10,8,8,10,4,2,1,16],_c [qfg,qaM,qad,qcn,qal,qaD,qfq,qaW,qbz,qce,qaq,qfn,qcp,qbd,qfJ,qgJ] [2,36,12,18,24,6,2,10,6,12,12,12,26,6,12,3],_c [qfg,qac,qal,qa6,qah,qfq,qaW,qa7,qaq,qfn,qbR,qbd,qfJ,qgK] [2,22,24,12,6,2,4,12,12,12,18,24,12,3],_c [qfg,qaM,qal,qaD,qfq,qaW,qbz,qce,qbA,qaq,qfn,qbT,qcp,qgD,qfJ] [1,18,12,3,1,5,3,6,3,6,6,3,13,6,6],_c [qfg,qaM,qaa,qbn,qal,qaD,qfq,qfi,qaW,qbz,qce,qbC,qaq,qbT,qcp,qgD] [19,216,48,48,108,27,22,108,80,36,48,24,108,102,130,54],_c [qfg,qaM,qaa,qaB,qag,qal,qaD,qaW,qbz,qce,qbA,qaq,qfn,qbd,qgD,qeA,qfG,qfJ] [4,84,4,16,48,64,4,40,40,36,18,32,32,16,14,3,4,36],_c [qfg,qaM,qab,qag,qal,qah,qaW,qbz,qaq,qfn,qbR,qcr,qbd,qfW,qeA,qe1] [1,4,4,16,36,3,10,10,8,18,4,12,8,10,3,4],_c [qfg,qaM,qbn,qal,qa6,qah,qfi,qaW,qbz,qce,qa7,qbC,qaq,qcb,qfn,qbT,qcr,qeA] [1,8,4,12,10,1,4,5,5,4,10,2,8,4,4,4,4,1],_c [qfg,qaM,qaB,qcn,qbn,qal,qa6,qaD,qfi,qa7,qaq,qcb,qeA,qe6,qgL] [1,2,16,17,27,8,20,4,8,20,8,3,3,3,7],_c [qfg,qaM,qaB,qad,qal,qaD,qaW,qbz,qce,qaq,qfo,qfn,qbR,qbd,qfJ,qdK,qgM] [1,56,4,20,20,1,10,10,20,8,4,8,12,40,40,14,6],_c [qfg,qaM,qaa,qcn,qal,qah,qfh,qfi,qaW,qbz,qce,qbC,qaq,qfn,qcr,qbd,qdJ] [23,72,8,8,108,9,28,36,6,6,8,4,72,36,36,36,18],_c [qfg,qaM,qad,qbn,qal,qa6,qfi,qaW,qbz,qce,qa7,qbC,qaq,qcb,qbT,qfJ,qe6] [1,12,2,6,8,8,8,6,6,6,8,2,8,5,5,4,1],_c [qfg,qaM,qaN,qag,qal,qfh,qfi,qaW,qbz,qce,qa7,qbA,qaq,qcb,qgE,qfG,qfJ] [6,42,6,6,24,6,24,11,11,16,2,8,24,6,2,6,18],_c [qfg,qaM,qad,qag,qal,qfl,qaW,qbz,qce,qbC,qaq,qfo,qbg,qdQ] [3,4,8,15,8,8,18,10,2,1,16,8,12,2],_c [qfg,qaM,qa6,qfl,qfi,qaW,qbz,qce,qa7,qbC,qaq,qcb,qcz,qbg,qfu,qbY,qdT] [14,40,22,32,128,81,49,20,22,26,80,64,64,104,112,96,12],_c [qfg,qaM,qad,qaN,qa6,qfh,qaW,qbz,qce,qa7,qaq,qfn,qb2,qfJ] [1,6,2,2,2,1,1,1,2,2,4,4,8,4],_c [qfg,qaM,qad,qaN,qal,qa6,qfh,qaW,qbz,qce,qa7,qaq,qfX,qfJ] [1,6,2,2,8,2,1,1,1,2,2,4,4,4],_c [qfg,qaM,qad,qaJ,qag,qal,qaW,qbz,qce,qbC,qaq,qcb,qfn,qaK,qbg] [1,12,4,10,11,16,10,10,6,1,8,2,8,8,8],_c [qfg,qaM,qad,qcn,qal,qcP,qaO,qck,qaW,qbz,qce,qbA,qaq,qfo,qgN] [30,163,66,22,240,3,94,26,40,40,80,80,188,240,240],_c [qfg,qaM,qaa,qaB,qad,qcn,qaJ,qal,qck,qfq,qaW,qbz,qce,qbC,qaq,qfo,qgN] [35,275,60,5,54,6,108,270,27,5,55,45,60,30,216,270,270]]
private theorem _k12:FQ.YKv 22 _c12=true:=by decide +kernel
@[reducible] private noncomputable def _c13:List FQ.C:=[_c [qaa,qca,qdC] [1,1,1],_c [qfg,qaM,qab,qad,qaN,qal,qa6,qbI,qfh,qaW,qaG,qbz,qce,qaq,qbM,qfn,qcf] [2,12,7,4,4,16,4,1,2,4,1,4,4,8,8,8,8],_c [qfg,qaM,qaa,qcn,qaJ,qfk,qfl,qfh,qaW,qbz,qce,qaq,qbA,qc7,qfn,qcg] [97,144,24,4,6,84,56,23,660,16,56,124,56,192,96,24],_c [qfg,qaM,qaa,qcn,qaJ,qfh,qaW,qbz,qce,qaq,qbC,qc7,qfn,qcg] [11,54,23,5,18,13,6,6,14,36,7,72,36,9],_c [qfg,qaM,qab,qad,qae,qbn,qag,qal,qbI,qfl,qaW,qaG,qaq,qa7,qfo,qfn,qdH] [2,8,1,10,2,4,14,28,5,4,4,5,12,20,20,4,6],_c [qfg,qaM,qaa,qcn,qaJ,qfk,qfl,qfh,qaW,qbz,qce,qaq,qbA,qc7,qfn,qdR] [97,144,24,4,6,84,56,23,660,16,56,124,56,192,96,24],_c [qfg,qaM,qaa,qcn,qaJ,qfh,qaW,qbz,qce,qaq,qbC,qc7,qfn,qdR] [11,54,23,5,18,13,6,6,14,36,7,72,36,9],_c [qfg,qad,qae,qbn,qfk,qfl,qaW,qbz,qbx,qaq,qdD,qfo,qbY,qgO,qfF] [86,138,10,134,76,114,651,5,6,118,16,22,46,34,12],_c [qfg,qaM,qaa,qad,qbn,qa6,qfk,qfl,qfi,qaW,qbz,qce,qaq,qa7,qdR,qgO,qfJ] [10,15,7,19,4,6,10,8,12,80,2,11,12,6,7,6,22],_c [qfg,qaM,qab,qad,qfk,qfl,qaW,qbz,qbx,qaq,qa7,qfo,qfn,qb2,qgO,qdQ,qgP] [384,208,98,194,432,224,3282,34,30,256,12,140,269,620,29,98,12],_c [qfg,qaM,qad,qcn,qa6,qbI,qfl,qaW,qaG,qbz,qce,qaq,qa7,qfn,qb2,qgO,qdQ,qgQ] [6,46,48,58,54,2,8,25,2,17,40,40,46,34,48,10,2,16],_c [qfg,qaM,qad,qbG,qfk,qfl,qfi,qaW,qbz,qaq,qfn,qb2,qgO,qfw] [128,32,128,20,140,88,60,1078,10,96,39,60,39,32],_c [qfg,qab,qad,qbn,qbI,qao,qfk,qfl,qaW,qaG,qaq,qa7,qfo,qbF,qfx,qgO,qfz,qe1] [498,15,388,796,5,70,496,528,3930,5,480,20,20,312,70,80,212,20],_c [qfg,qab,qad,qcn,qbG,qaW,qbz,qaq,qdD,qfo,qfn,qbJ,qb2,qfz,qe1] [1,4,6,19,3,10,10,8,13,8,8,36,24,17,4],_c [qfg,qaa,qac,qad,qbn,qag,qah,qfk,qfl,qfi,qaW,qaq,qbF,qgA,qgO,qfz,qe6] [19,1,8,16,13,1,2,20,16,8,156,16,2,4,4,1,1],_c [qfg,qaM,qaa,qaB,qcn,qbn,qaD,qfk,qfl,qfi,qaW,qbz,qce,qaq,qbA,qgD,qgO,qe6] [257,1656,8,868,180,336,217,220,308,64,1998,150,308,428,308,434,32,8],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qad,qcn,qbn,qfk,qfl,qfi,qaW,qbz,qce,qaq,qbC,qea,qgO,qe6] [230,40,190,24,134,242,190,120,1894,10,8,198,4,23,60,15],_c [qfg,qaa,qad,qcn,qbG,qbI,qfi,qaG,qaq,qa7,qdD,qfn,qbJ,qb2,qgO,qfz] [1,5,14,23,7,5,8,5,8,20,13,4,37,8,4,17],_c [qfg,qaM,qaa,qad,qcn,qaJ,qag,qa6,qaS,qaW,qaq,qa7,qfo,qfn,qfB,qgO,qdT] [1,42,2,18,22,4,2,2,9,9,8,2,2,14,9,6,2],_c [qfg,qac,qal,qah,qfk,qaW,qfn,qe8,qbd] [3,4,8,1,4,28,4,2,4],_c [qfg,qaM,qab,qal,qa6,qaD,qaW,qbz,qaq,qa7,qfo,qfn,qe9,qcp,qbd,qfK,qgR] [1,16,8,36,12,1,4,4,8,12,20,5,2,4,4,8,3],_c [qfg,qaM,qab,qal,qa6,qah,qfk,qaW,qbz,qaq,qa7,qfn,qcr,qbd,qfK,qgR,qgS] [19,16,8,64,12,5,24,172,4,8,12,29,20,28,8,3,5],_c [qfg,qaM,qab,qaB,qal,qa6,qaD,qaW,qbz,qaq,qa7,qfo,qfn,qbd,qfK,qgR,qgT] [1,20,8,4,40,12,1,4,4,8,12,24,5,4,8,3,1],_c [qfg,qab,qad,qae,qag,qfl,qaW,qbx,qaq,qfo,qbg,qbF,qfu,qfK,qgU] [1,3,3,1,1,4,4,4,4,8,8,4,4,3,8],_c [qfg,qaM,qad,qaN,qag,qal,qfh,qaW,qbz,qce,qaq,qfn,qgV] [1,6,2,2,2,8,1,2,2,2,4,4,4],_c [qfg,qab,qad,qaN,qbG,qal,qbI,qaG,qaq,qa7,qdD,qfo,qfn,qbJ,qfK,qgR] [1,1,2,17,1,32,5,5,8,20,13,16,6,38,6,2],_c [qfg,qaM,qab,qaN,qaJ,qal,qfk,qaW,qbz,qaq,qfo,qfX,qfK,qgR] [40,52,20,44,12,140,52,374,10,8,20,57,20,3],_c [qfg,qab,qad,qbn,qbI,qfl,qaW,qaG,qbx,qaq,qa7,qdD,qfo,qcz,qax,qfu,qgR,qfE] [40,101,18,256,5,156,156,5,138,164,20,52,296,276,316,181,33,106],_c [qfg,qab,qad,qbn,qbI,qfl,qaW,qaG,qbx,qaq,qa7,qdD,qfo,qcG,qfu,qgR,qfE,qgW] [40,101,18,256,5,156,156,5,138,164,20,52,296,236,181,33,106,276],_c [qb9,qfL] [1,1],_c [qfg,qaM,qbl,qbG,qa6,qfk,qfi,qaW,qbz,qce,qaq,qbA,qcb,qfu,qbY,qfL,qgX] [6,76,40,4,38,2,80,59,45,86,36,67,20,42,4,20,38],_c [qfg,qac,qbn,qa6,qah,qfi,qaW,qbz,qce,qaq,qa7,qbC,qdD,qcb,qfu,qbY,qfL,qgS] [2,64,20,6,16,96,17,17,12,16,6,6,4,32,80,64,20,16],_c [qfg,qaM,qae,qan,qfi,qbx,qaq,qa7,qdD,qcb,qfu,qbY,qfL,qgR,qgY,qgZ] [32,844,6,126,1884,18,256,640,144,272,1727,1372,272,99,640,100],_c [qfg,qaM,qab,qad,qae,qag,qaW,qbz,qaq,qcb,qfo,qfn,qb2,qgR,qfE] [1,16,11,3,1,9,10,10,8,4,20,6,36,2,7],_c [qfg,qaM,qab,qad,qal,qaD,qaW,qbz,qce,qaq,qfo,qfn,qcp,qbd,qfE,qgT,qgZ] [1,52,14,6,76,13,10,10,6,8,60,8,52,4,14,13,12],_c [qfg,qaM,qab,qad,qal,qbI,qaD,qfl,qaW,qaG,qbx,qaq,qa7,qfo,qcp,qcz,qbg,qfu,qfE,qgT] [7,52,21,18,76,5,19,24,24,5,6,32,20,108,76,12,44,16,26,19],_c [qfg,qaM,qaB,qbn,qal,qaD,qfl,qaW,qbx,qbf,qaq,qfo,qfu,qgR,qfE,qfF,qgT] [1,4,4,8,4,1,4,4,4,4,4,12,5,1,4,8,1],_c [qal,qda,qfo] [1,1,1],_c [qab,qbx,qbj,qbA,qfu,qgR,qfE,qfF] [1,1,3,1,1,1,1,4],_c [qfg,qaB,qag,qah,qfl,qfi,qaW,qbz,qbx,qbj,qaq,qbC,qcr,qgA,qfu,qgR,qfE,qfF] [6,68,81,27,8,48,48,40,34,48,40,11,176,54,51,27,22,112],_c [qfg,qaM,qab,qaB,qad,qbn,qaD,qfl,qaW,qbx,qaq,qfo,qgD,qfu,qfE,qfF] [1,4,2,4,2,8,1,4,4,2,4,8,2,4,2,4],_c [qfg,qab,qaB,qad,qa6,qfl,qaW,qbz,qbx,qaq,qa7,qfo,qbR,qcr,qcz,qcG,qfu,qfE] [14,14,10,36,38,48,49,1,12,64,38,64,88,10,24,50,32,14],_c [qfg,qaM,qaa,qaB,qal,qa6,qaD,qfi,qaW,qbz,qce,qaq,qa7,qbA,qbd,qfu,qfL,qfJ,qgT] [1,24,4,4,4,12,1,12,4,4,12,8,12,6,4,4,4,12,1],_c [qfg,qaM,qad,qal,qa6,qaW,qbz,qce,qaq,qa7,qbC,qfo,qfn,qbd,qfE,qfJ] [6,72,32,128,78,21,21,36,48,78,2,32,48,24,4,64],_c [qfg,qaM,qaB,qad,qag,qaD,qfl,qaW,qbz,qce,qaq,qbA,qcb,qbg,qfL,qfJ,qgT] [3,29,12,3,11,3,8,18,10,9,16,7,1,13,1,4,3],_c [qfg,qaM,qag,qfi,qaW,qbz,qce,qaq,qbC,qcb,qbT,qbg,qfu,qfL] [1,12,5,16,10,10,6,8,3,8,8,12,8,2],_c [qfg,qaM,qab,qad,qaJ,qal,qfk,qfl,qfh,qaW,qbz,qaq,qfo,qfX,qfE] [18,22,6,10,2,42,16,10,4,125,3,22,6,18,6],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qad,qcn,qfl,qaW,qbx,qaq,qbA,qdD,qbR,qcz,qbY,qg0] [1,15,1,2,4,4,1,4,1,1,7,4,8,4],_c [qfg,qaM,qad,qcn,qfl,qaW,qbx,qaq,qbC,qdD,qfo,qbR,qcz,qbY,qdQ,qg0] [3,42,4,5,12,12,6,12,1,3,4,21,16,20,2,12],_c [qfg,qaM,qaa,qad,qcn,qag,qfl,qfi,qaW,qaq,qbR,qbY,qdT,qg0,qg1] [1,26,1,4,7,1,4,4,4,4,8,12,1,7,1],_c [qfg,qaM,qad,qag,qal,qfl,qaW,qbx,qbf,qaq,qfo,qbR,qcz,qe1,qg0,qg2] [4,64,2,4,8,16,16,14,10,16,40,32,28,10,19,3],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qag,qfl,qaW,qbx,qbj,qaq,qbA,qbR,qcz,qbY,qg0,qg2] [4,64,4,16,16,4,8,16,10,32,28,32,19,3],_c [qfg,qaM,qad,qag,qal,qfl,qaW,qbx,qbf,qaq,qfo,qbR,qcz,qe1,qg0,qg2] [4,64,2,4,8,16,16,14,10,16,40,32,28,10,19,3],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qag,qfl,qaW,qbx,qbj,qaq,qbC,qfo,qbR,qcz,qbY,qe1,qg0,qg2] [7,92,7,28,28,22,4,28,5,20,56,64,36,10,32,4],_c [qfg,qaM,qaa,qcn,qag,qfl,qfi,qaW,qaq,qbA,qbR,qcz,qbY,qe6,qg0] [1,30,1,3,1,4,4,4,4,2,8,4,12,1,8],_c [qfg,qaM,qaa,qcn,qa6,qbI,qfl,qfi,qaW,qaG,qce,qaq,qbC,qbR,qbY,qe6,qg0,qg3] [12,1909,157,88,12,5,48,432,48,5,40,48,44,96,528,64,480,32],_c [qfg,qaM,qaa,qbl,qag,qfi,qbx,qaq,qa7,qbC,qbR,qcz,qbd,qbY,qg0,qg4] [1,280,42,76,13,80,34,8,20,21,70,212,74,64,72,20],_c [qfg,qaM,qaa,qag,qfl,qfi,qaW,qbx,qaq,qbC,qbR,qcz,qbg,qbY,qg0] [1,28,2,1,4,4,4,2,4,1,6,8,2,12,8],_c [qfg,qac,qad,qag,qah,qfl,qfi,qaW,qbz,qaq,qfn,qbR,qgA,qb2,qgR,qg0] [5,44,12,40,11,12,4,32,20,28,1,16,22,4,3,4],_c [qbf,qb2,qg5] [1,1,1],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qab,qaB,qaJ,qag,qaD,qaW,qbz,qaq,qfo,qfn,qgD,qb2,qgR,qdQ] [1,48,12,20,4,8,5,10,10,8,40,5,10,56,3,12],_c [qfg,qaM,qab,qad,qcn,qaJ,qa6,qaS,qaW,qbz,qaq,qa7,qfo,qfn,qb2,qe1,qg6] [1,22,4,6,4,4,10,3,5,2,8,10,14,8,24,4,3],_c [qfg,qaM,qab,qag,qao,qfl,qaW,qbj,qaq,qbR,qgR,qdT,qg5,qg0,qg7] [9,172,84,2,35,50,15,20,22,114,12,2,86,90,35],_c [qfg,qaM,qad,qa6,qfl,qaW,qbz,qaq,qa7,qfo,qfn,qbR,qb2,qgR,qg8,qe1] [6,38,10,48,10,21,11,38,48,70,10,6,84,8,22,22],_c [qb9,qfG] [1,1],_c [qfg,qaM,qfh,qaW,qbz,qbf,qaq,qcb,qfo,qfn,qb2,qfa,qg9] [1,8,1,2,2,4,4,2,4,4,16,2,4],_c [qal,qda,qfo] [1,1,1],_c [qfg,qaM,qfh,qaW,qbz,qaq,qcb,qfo,qfn,qbf,qb2,qfa,qg9] [1,8,1,2,2,4,2,4,4,4,16,2,4],_c [qfg,qaM,qfh,qfi,qaW,qbz,qce,qbj,qaq,qbA,qcb,qe6,qg0,qg9] [1,40,1,12,2,2,4,4,4,4,2,2,8,4],_c [qfg,qaM,qcn,qaJ,qfh,qfi,qaW,qbz,qce,qaq,qbC,qdM,qe6,qg0] [11,175,5,18,13,72,6,6,14,36,7,23,9,36],_c [qfg,qaM,qbl,qag,qfl,qfi,qaW,qbx,qaq,qa7,qdD,qcb,qbR,qha,qfb,qg0,qg9] [5,480,22,20,8,120,8,30,32,60,10,11,5,60,11,104,88],_c [qfg,qaM,qcn,qa6,qfl,qfh,qaW,qbz,qce,qaq,qbA,qfn,qbR,qb2,qhb] [7,24,4,12,8,5,18,10,20,28,14,12,6,24,12],_c [qfg,qaM,qaa,qad,qcn,qaJ,qa6,qfh,qfi,qaW,qbz,qce,qaq,qbC,qfn,qb2,qhb] [17,78,20,6,2,30,12,19,48,18,18,26,60,10,12,72,12],_c [qaM,qaa,qbI,qaG,qce,qbA,qfo,qgX,qhc] [1,1,1,1,4,2,4,4,4],_c [qaM,qaa,qad,qcn,qbI,qaG,qce,qbC,qfo,qgX,qhc,qcL] [1,7,14,6,3,3,10,2,12,12,12,8]]
private theorem _k13:FQ.YKv 22 _c13=true:=by decide +kernel
@[reducible] private noncomputable def _c14:List FQ.C:=[_c [qaM,qaa,qbI,qaG,qce,qbA,qfo,qgX,qhc] [1,1,1,1,4,2,4,4,4],_c [qfg,qaM,qaa,qcn,qaJ,qbI,qfh,qaW,qaG,qbz,qce,qaq,qbC,qfo,qfn,qgX,qhc,qcN] [77,360,224,116,126,72,91,42,72,42,296,252,76,36,252,288,540,144],_c [qfg,qaM,qcn,qag,qfl,qfh,qfi,qaW,qbx,qaq,qa7,qbR,qgR,qgY,qg0] [13,184,4,12,12,11,48,12,12,48,24,6,11,24,35],_c [qaM,qaa,qbl,qfi,qce,qbA,qbY,qfG,qg0] [17,1,1,4,1,1,4,1,4],_c [qfg,qaM,qa6,qfk,qfl,qfi,qaW,qbz,qce,qaq,qa7,qbA,qb2,qgR,qg0] [12,20,12,12,8,12,96,4,8,16,12,8,12,1,1],_c [qfg,qaM,qaa,qag,qfi,qaW,qbz,qce,qaq,qbC,qbT,qbY,qfG,qgk,qg0] [1,244,28,13,64,10,10,14,8,7,4,48,14,16,56],_c [qfg,qaM,qaa,qbn,qag,qal,qfi,qaW,qbz,qce,qaq,qbC,qbT,qgl] [3,32,14,14,39,24,24,30,30,14,24,7,26,8],_c [qfg,qaM,qaa,qbn,qag,qfi,qaW,qbz,qce,qaq,qbC,qbT,qb2,qgR,qg0] [3,40,14,6,39,24,30,30,14,24,7,18,24,2,2],_c [qb9,qfG] [1,1],_c [qfg,qac,qal,qah,qfk,qaW,qbd,qhd] [3,4,8,1,4,28,4,1],_c [qfg,qad,qbn,qaD,qfl,qaW,qaq,qcp,qcl,qbY,qhe] [1,4,8,1,4,4,4,4,4,8,1],_c [qfg,qbn,qaD,qfl,qaW,qaq,qcp,qbh,qbY,qcD,qhe] [1,8,1,4,4,4,4,4,8,1,1],_c [qfg,qaM,qbl,qal,qa6,qaD,qfi,qaW,qbz,qce,qaq,qa7,qbA,qcp,qbd,qcF,qhe] [1,16,8,4,12,1,12,4,4,8,8,12,8,4,4,3,1],_c [qfg,qaM,qal,qa6,qaD,qfi,qaW,qbz,qce,qaq,qa7,qbA,qcp,qbd,qbj,qcI,qhe] [1,16,4,12,1,12,4,4,8,8,12,8,4,4,8,12,1],_c [qfg,qac,qah,qfk,qfi,qaW,qbd,qb2,qgS] [3,4,1,4,4,28,4,4,1],_c [qfg,qal,qah,qfk,qfi,qaW,qcr,qbd,qgS] [3,4,1,4,4,28,4,4,1],_c [qfg,qaM,qad,qae,qal,qfl,qfi,qaW,qbz,qce,qaq,qbA,qcb,qbg,qbf] [1,11,2,1,2,2,2,7,5,3,6,3,7,9,7],_c [qbf,qdM] [1,1],_c [qal,qda,qfo] [1,1,1],_c [qfg,qad,qae,qaN,qal,qfl,qaW,qaq,qbF,qeG,qgs,qhf] [1,10,2,2,4,4,4,4,2,12,1,2],_c [qfg,qaM,qag,qal,qfk,qfi,qaW,qbz,qce,qbj,qaq,qbA,qbg,qeH] [2,8,6,6,2,6,19,5,4,4,4,4,2,6],_c [qfg,qaM,qaN,qfk,qfl,qfi,qaW,qbz,qce,qbj,qaq,qbA,qgs,qhg] [34,52,8,40,12,18,302,10,20,8,20,20,6,9],_c [qfg,qaM,qad,qag,qbI,qfl,qfh,qaW,qaG,qaq,qa7,qcb,qbg,qgv] [2,1,4,3,1,4,1,4,1,8,4,1,5,1],_c [qfg,qad,qaN,qbG,qal,qfl,qfi,qaW,qbz,qce,qaq,qbA,qdD,qbJ] [1,2,5,1,2,2,2,7,5,2,6,2,7,18],_c [qfg,qaM,qcn,qbn,qck,qaD,qfl,qaW,qbz,qce,qaq,qbA,qdD,qcp,qgT] [15,144,18,46,2,29,40,70,30,44,76,44,16,116,29],_c [qaB,qad,qae,qbn,qaD,qbx,qdD,qcr,qgA,qhh,qhi] [6,2,2,6,1,4,4,2,4,5,2],_c [qfg,qad,qae,qbG,qah,qfl,qaW,qbz,qaq,qcr,qbd,qcl,qhj,qgT] [3,144,32,20,17,8,18,10,16,68,52,204,32,15],_c [qfg,qaM,qaB,qal,qah,qfh,qaW,qbz,qce,qaq,qbA,qbd,qbh,qgT,qhk,qhl] [5,36,16,32,1,6,2,2,4,16,4,8,12,3,5,4],_c [qfg,qaM,qaB,qae,qbn,qaD,qfl,qaW,qaq,qbh,qbY,qhj,qhm] [2,2,4,2,14,1,8,8,8,6,16,1,2],_c [qfg,qaM,qbl,qal,qaD,qfi,qaW,qbz,qce,qaq,qbA,qdD,qcr,qbd,qgT,qhn] [1,40,8,8,1,8,10,10,8,8,8,12,8,16,1,3],_c [qfg,qaM,qaB,qal,qaD,qfi,qaW,qbz,qce,qaq,qbA,qbd,qbj,qcI,qhj,qgT] [1,80,28,8,7,8,10,10,20,8,20,16,20,12,6,13],_c [qfg,qaM,qbG,qfh,qfi,qaW,qbz,qce,qaq,qbA,qbd,qb2,qhj,qgT] [10,72,8,11,36,12,12,16,36,16,36,36,9,9],_c [qfg,qaM,qaB,qad,qag,qaD,qfk,qfl,qaW,qbz,qce,qaq,qbA,qbg,qgT] [7,28,12,4,12,3,4,12,50,10,8,20,8,16,3],_c [qfg,qaM,qad,qag,qal,qah,qfl,qfi,qaW,qbz,qce,qaq,qdD,qcr,qgA,qho] [4,28,14,12,2,4,10,2,25,15,4,22,14,16,12,2],_c [qfg,qaM,qaB,qcn,qbn,qa6,qaD,qfk,qfl,qaW,qbz,qce,qaq,qa7,qbA,qgD] [7,56,28,4,16,8,7,4,12,46,6,12,20,8,12,14],_c [qfg,qab,qad,qaJ,qal,qfk,qfl,qfh,qaW,qbz,qce,qaq,qbC,qbF,qhp,qfY] [387,84,200,82,864,332,200,101,2596,72,24,500,12,1228,432,108],_c [qb9,qfZ] [1,1],_c [qfg,qfk,qfl,qfh,qaW,qbx,qaq,qbC,qea,qbR,qbd,qgn] [25,4,40,15,68,24,76,8,16,62,4,20],_c [qfg,qac,qal,qah,qfk,qaW,qbd,qhd] [3,4,8,1,4,28,4,1],_c [qfg,qad,qbn,qaD,qfl,qaW,qaq,qbY,qhq,qhe] [1,4,8,1,4,4,4,8,4,1],_c [qaB,qae,qag,qah,qbx,qbC,qcb,qbd,qbF,qhr,qhi] [8,2,1,3,4,1,2,8,4,10,3],_c [qad,qae,qbn,qbF,qcl,qhs,qht] [3,1,1,1,6,2,1],_c [qfg,qaM,qaB,qad,qbn,qag,qaD,qfl,qaW,qbz,qce,qaq,qbT,qcl,qho] [3,42,20,18,34,10,5,8,18,10,10,16,22,16,5],_c [qfg,qbn,qal,qa6,qfi,qaq,qa7,qbT,qbF,qcI,qfy] [1,16,8,20,8,8,20,6,8,12,7],_c [qfg,qaM,qaa,qal,qa6,qfi,qaW,qbz,qce,qaq,qa7,qbC,qbd,qfA,qgk] [4,112,36,32,26,32,27,27,36,32,26,18,68,26,24],_c [qfg,qaM,qaa,qbn,qal,qa6,qfi,qaW,qbz,qce,qaq,qa7,qbC,qbT,qgl] [6,64,28,28,48,78,48,21,21,28,48,78,14,52,16],_c [qfg,qaM,qaa,qa6,qfk,qfi,qaW,qbz,qce,qaq,qa7,qbC,qbT,qbd,qb2] [14,32,12,22,16,32,121,9,12,16,22,6,20,4,32],_c [qfg,qac,qbn,qal,qa6,qah,qfl,qfi,qaW,qbz,qce,qaq,qa7,qbh,qgA,qgp] [2,8,7,1,13,2,5,1,6,1,2,11,13,7,4,1],_c [qfg,qaM,qal,qa6,qfh,qaW,qbz,qce,qaq,qa7,qbd,qbh,qga] [1,6,8,2,1,1,1,2,4,2,2,2,1],_c [qaa,qac,qbl,qcn,qag,qah,qfi,qbx,qbC,qbF,qbY,qgb,qhu] [2,4,4,2,1,1,4,2,1,4,4,2,1],_c [qfg,qbn,qaD,qfl,qaW,qaq,qcp,qbh,qbY,qhv] [1,8,1,4,4,4,4,4,8,1],_c [qfg,qaM,qcn,qaD,qfq,qfi,qaW,qbz,qce,qaq,qcp,qbd,qbh,qgD,qb2,qgp] [11,96,54,3,14,60,40,12,24,60,26,30,24,6,60,12],_c [qfg,qaM,qag,qal,qfh,qaW,qbz,qce,qaq,qbd,qbh,qga] [1,6,2,8,1,2,2,2,4,2,2,1],_c [qfg,qaM,qaB,qcn,qbn,qaD,qfl,qaW,qaq,qbh,qbY,qhw,qgb] [1,4,4,4,8,1,4,4,4,4,8,1,1],_c [qaa,qbl,qag,qah,qfi,qbx,qbC,qcr,qbF,qbY,qhx,qgb,qgp] [4,8,2,2,12,4,2,8,8,12,2,3,1],_c [qfg,qaM,qcn,qa6,qfh,qfi,qaW,qbz,qce,qaq,qa7,qbd,qbh,qb2,qgp] [1,6,4,2,1,4,1,1,2,4,2,2,2,4,1],_c [qfg,qac,qad,qbn,qal,qa6,qah,qfl,qfi,qaW,qbz,qce,qaq,qa7,qgS,qgp] [2,8,7,7,1,13,2,5,1,6,1,2,11,13,2,1],_c [qfg,qaM,qad,qcn,qbn,qaD,qfk,qfl,qaW,qbz,qce,qaq,qhq,qgT,qgp] [27,52,52,52,36,15,24,32,210,10,20,40,60,15,10],_c [qfg,qaM,qad,qcn,qbn,qag,qal,qaW,qbz,qce,qaq,qcp,qfy,qhs,qhy] [1,4,4,10,2,16,16,10,10,4,8,4,3,4,2],_c [qfg,qcn,qbn,qag,qfi,qaW,qbz,qbx,qaq,qcp,qbj,qbF,qfy,qhs,qhz] [1,2,18,24,16,10,10,4,8,20,4,20,11,20,2],_c [qfg,qad,qbn,qal,qa6,qah,qfl,qfi,qaW,qbz,qce,qaq,qa7,qcr,qgA,qgp] [2,7,7,1,13,2,5,1,6,1,2,11,13,8,4,1],_c [qfg,qaM,qaB,qad,qcn,qbn,qaD,qfl,qaW,qbz,qce,qaq,qcl,qgD,qgp] [3,112,60,28,52,12,15,8,18,10,20,16,36,30,10],_c [qfg,qaM,qad,qcn,qbn,qag,qal,qaW,qbz,qce,qaq,qcI,qfy,qhy] [1,4,4,10,2,16,16,10,10,4,8,4,3,2],_c [qfg,qcn,qbn,qag,qfi,qaW,qbz,qbx,qaq,qbj,qbF,qcI,qfy,qhz] [1,2,18,24,16,10,10,4,8,4,20,20,11,2],_c [qfg,qaM,qad,qcn,qaS,qfh,qaW,qaq,qbd,qgh,qgB] [1,12,4,6,2,1,2,4,2,2,1],_c [qal,qa6,qam,qao,qbz,qce,qa7,qbR,qbd,qbj,qbF,qgi] [4,2,1,2,1,2,2,2,2,2,6,2],_c [qaa,qfi,qbx,qbC,qbR,qbd,qbj,qbF,qgC,qhA] [4,12,2,2,6,6,10,2,3,4],_c [qfg,qaM,qad,qcn,qfl,qaW,qbz,qce,qaq,qbd,qfA,qgp,qhB] [3,52,64,22,8,18,10,20,16,18,15,10,36],_c [qfg,qaM,qad,qbn,qal,qa6,qfh,qfi,qaW,qbz,qce,qaq,qa7,qbT,qgp] [1,6,2,2,4,2,1,4,1,1,2,4,2,4,1],_c [qfg,qaM,qad,qaJ,qal,qa6,qaW,qbz,qce,qaq,qa7,qbC,qcb,qbg,qhy] [2,24,8,20,32,22,9,9,12,16,22,2,4,16,4],_c [qfg,qad,qfl,qfi,qaW,qbz,qbx,qaq,qbC,qcb,qbR,qbg,qbF,qbY,qhz] [6,2,22,22,27,5,8,26,6,12,28,26,16,58,10],_c [qfg,qaM,qad,qaJ,qa6,qfl,qfi,qaW,qbz,qce,qaq,qa7,qbC,qcb,qbg,qb2] [2,8,4,4,10,4,4,9,5,4,12,10,2,4,12,4],_c [qfg,qaM,qad,qal,qa6,qfl,qfi,qaW,qbz,qce,qaq,qa7,qbC,qcb,qbT,qbg] [2,8,4,4,10,4,4,9,5,4,12,10,2,4,4,12],_c [qfg,qaa,qad,qaN,qaJ,qal,qfl,qfi,qaW,qbz,qce,qaq,qbC,qdD,qbJ] [1,2,2,3,2,2,2,2,7,5,2,6,1,7,18],_c [qfg,qaM,qad,qcn,qaJ,qal,qa6,qaW,qbz,qce,qaq,qa7,qfo,qfn,qaK,qhC] [1,13,8,10,4,20,13,4,4,8,8,12,4,8,15,1],_c [qfg,qaM,qad,qaJ,qag,qal,qa6,qbI,qaG,qce,qaq,qa7,qfo,qfn,qaK,qhD,qdQ] [3,39,4,12,26,100,13,10,10,4,24,60,52,24,15,7,10],_c [qfg,qaM,qaa,qad,qcn,qaJ,qag,qa6,qfi,qaW,qbz,qce,qaq,qaK,qhC,qfu,qdT] [1,18,5,18,25,4,7,6,16,10,10,18,8,30,6,8,5],_c [qfg,qaM,qab,qad,qaJ,qag,qal,qaW,qbz,qce,qaq,qa7,qfo,qfn,qaK,qhD,qe1] [6,78,20,8,24,78,200,53,53,8,48,14,104,48,30,14,20],_c [qfg,qaM,qad,qcn,qaJ,qal,qao,qaD,qaW,qbz,qce,qaq,qfn,qcp,qaK,qhE,qhF] [1,52,20,48,4,44,14,13,10,24,48,8,8,52,120,7,6],_c [qfg,qaM,qac,qad,qaJ,qal,qaS,qah,qfh,qaW,qaq,qfn,qhG] [5,20,4,4,8,28,2,1,6,2,16,16,1]]
private theorem _k14:FQ.YKv 22 _c14=true:=by decide +kernel
@[reducible] private noncomputable def _c15:List FQ.C:=[_c [qfg,qaM,qab,qad,qaJ,qal,qbI,qfh,qaW,qaG,qbz,qce,qaq,qfo,qfn,qaK,qfa,qhH] [11,52,7,14,18,152,3,13,6,3,6,14,36,80,36,64,10,12],_c [qfg,qaM,qaa,qaB,qad,qcn,qaJ,qbI,qaD,qfi,qaW,qaG,qbz,qce,qaq,qaK,qfu,qfb,qdK,qhH] [8,907,75,416,256,548,32,7,104,128,80,7,80,256,64,596,64,68,208,28],_c [qfg,qaM,qad,qaJ,qal,qah,qfh,qfi,qaW,qbz,qce,qaq,qfn,qcr,qaK,qdJ] [5,20,4,8,28,1,6,4,2,2,4,16,12,4,8,2],_c [qfg,qaM,qaa,qaB,qcn,qaJ,qag,qaD,qfi,qaW,qbz,qaq,qa7,qhD,qfu,qe6,qhF,qhI] [2,174,1,84,47,8,5,21,32,2,2,16,36,6,16,1,21,30],_c [qfg,qaM,qaa,qac,qad,qcn,qaJ,qag,qah,qfi,qaW,qbz,qce,qaq,qfu,qe6,qhJ] [1,6,2,12,6,4,4,16,3,16,10,10,6,8,8,2,3],_c [qfg,qaM,qad,qcn,qaJ,qag,qal,qfh,qaW,qbz,qce,qaq,qaK,qfX] [1,6,2,2,2,2,8,1,2,2,2,4,4,4],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qfg,qay,qad,qbn,qbG,qal,qfl,qfi,qaW,qbz,qce,qbu,qbA,qdD] [1,6,2,1,1,2,2,2,7,5,2,6,2,1],_c [qfg,qay,qaa,qbn,qaJ,qal,qfl,qfi,qaW,qbz,qce,qbu,qbC,qhA] [7,48,22,22,26,32,8,32,58,50,22,67,11,8],_c [qfg,qay,qaa,qad,qbn,qaJ,qfl,qaW,qbz,qce,qbu,qbC,qbF,qhB] [9,48,10,32,42,6,24,54,30,10,45,5,32,8],_c [qfg,qay,qaa,qad,qaJ,qal,qfl,qfi,qaW,qbz,qce,qbu,qbC,qdD,qbJ] [1,6,2,2,2,2,2,2,7,5,2,3,1,4,6],_c [qfg,qay,qad,qa5,qaJ,qbG,qag,qal,qbI,qfk,qfl,qaW,qaH,qa7,qfn] [39,28,11,8,8,3,7,64,5,44,20,328,5,20,32],_c [qaa,qcn,qae,qcP,qbf,qem] [2,1,1,1,2,3],_c [qaf,qbG,qda,qem] [1,1,4,2],_c [qaa,qab,qac,qad,qae,qaf,qag,qah,qai,qem] [4,4,4,2,2,1,1,1,2,4],_c [qhK,qay,qaB,qcn,qae,qag,qal,qam,qan,qcP,qaD,qco,qem,qar] [1,30,80,103,54,1,1,9,1,61,21,42,165,28],_c [qar,qbc] [1,1],_c [qhK,qaB,qae,qag,qal,qam,qan,qcP,qaD,qaq,qaX,qco,qem,qbc] [4,84,40,63,240,36,63,68,25,120,236,50,132,124],_c [qhK,qaB,qad,qae,qag,qal,qam,qan,qaD,qb3,qaq,qa7,qbN,qco,qem,qbc] [6,92,136,94,103,6,54,103,29,388,180,388,388,58,164,220],_c [qhK,qaB,qcn,qal,qbI,qam,qcP,qaD,qaE,qb3,qaq,qa7,qhL,qco,qem,qbc] [3,252,13,3,146,27,21,66,146,572,90,572,12,132,9,488],_c [qhK,qaa,qab,qac,qcn,qbG,qa6,qbI,qam,qan,qcP,qaG,qaq,qa7,qhL,qc7,qem] [12,146,127,48,86,87,264,19,108,11,84,19,360,336,4,12,210],_c [qhK,qaa,qab,qac,qad,qcn,qbG,qag,qal,qa6,qam,qan,qaq,qa7,qhM] [3,5,5,12,21,11,6,2,63,64,27,8,90,84,10],_c [qal,qda,qdq] [1,1,1],_c [qhK,qaa,qac,qad,qcn,qbG,qag,qa6,qbI,qam,qaG,qaq,qa7,qbY,qem,qhN] [1,7,4,7,9,10,18,4,7,9,7,30,28,11,16,2],_c [qhK,qaB,qcn,qbn,qbG,qag,qa6,qbI,qam,qcP,qaD,qbH,qhO,qaH,qaq,qa7,qhL,qco] [78,208,214,270,81,79,160,80,612,52,43,12,78,80,1716,324,156,86],_c [qac,qaB,qad,qae,qcG,qem] [1,1,1,1,1,2],_c [qar,qbc] [1,1],_c [qhK,qay,qaB,qad,qae,qal,qam,qan,qaD,qbu,qaX,qco,qem,qbc] [3,90,76,38,17,167,27,44,22,44,164,44,22,80],_c [qhK,qay,qaB,qad,qcn,qbG,qal,qbI,qam,qbb,qaD,qaE,qb3,qa7,qco,qbc] [3,90,252,21,32,6,3,121,27,6,66,121,460,484,132,400],_c [qhK,qaa,qac,qaB,qcn,qbG,qal,qbI,qam,qan,qcP,qaG,qbu,qa7,qaq,qem] [1,7,9,5,7,7,1,7,9,1,7,7,22,28,30,17],_c [qhK,qay,qaa,qaB,qal,qbI,qam,qan,qcP,qaD,qaG,qb3,qbj,qa7,qdC,qco,qem,qbc] [2,60,25,168,2,25,18,2,167,44,25,100,153,100,102,88,159,44],_c [qhK,qay,qaa,qac,qad,qae,qaJ,qbG,qal,qbI,qam,qan,qcP,qaG,qa7,qdD,qem] [1,30,7,4,21,15,22,7,1,7,9,1,1,7,28,22,41],_c [qhK,qay,qac,qaB,qal,qbI,qam,qan,qcP,qaD,qaH,qb3,qbj,qbu,qa7,qco,qbc] [6,180,118,206,6,49,54,6,122,28,49,196,129,104,196,56,28],_c [qhK,qay,qad,qbn,qag,qam,qan,qbb,qck,qhO,qar,qbF,qcz] [5,108,7,16,10,40,7,3,1,5,10,130,24],_c [qhK,qay,qaB,qad,qbn,qag,qal,qam,qan,qck,qhO,qaX,qbF,qcz] [64,1362,12,80,212,104,95,509,104,11,67,98,1652,196],_c [qhK,qay,qad,qa5,qbn,qag,qa6,qam,qan,qck,qhO,qa7,qbN,qbF,qcz] [10,216,14,20,32,17,3,80,17,2,10,20,17,263,31],_c [qad,qaj,qen] [1,2,1],_c [qhK,qay,qad,qa5,qcn,qbn,qag,qa6,qam,qan,qhO,qbm,qa7,qhL,qbF] [3,66,6,12,10,9,1,14,21,1,3,3,12,2,79],_c [qhK,qay,qbn,qag,qa6,qam,qck,qhO,qbz,qbw,qbA,qhL,qbF,qau,qcz] [44,948,142,23,47,320,10,44,32,41,32,47,1209,52,187],_c [qhK,qay,qaa,qad,qbn,qag,qa6,qam,qck,qhO,qbz,qbw,qbC,qhL,qbF,qcz] [20,432,10,18,64,6,34,140,4,20,20,29,5,34,584,130],_c [qhK,qay,qcn,qbn,qag,qam,qck,qhP,qhO,qbz,qbA,qbF,qau] [22,432,32,80,38,145,2,6,22,19,19,504,38],_c [qhK,qay,qaa,qad,qcn,qbn,qag,qam,qck,qhO,qbx,qbC,qbF,qau] [30,642,10,18,63,99,15,240,9,30,20,5,752,10],_c [qad,qaj,qen] [1,2,1],_c [qhK,qay,qad,qa5,qcn,qbn,qam,qbe,qck,qbH,qbF,qau,qaK,qhQ] [15,432,3,15,68,69,115,15,9,20,497,70,60,15],_c [qhK,qay,qac,qad,qbn,qcs,qal,qbe,qah,qhO,qhR,qbF,qaK,qe8] [6,116,20,2,24,100,90,3,7,8,46,156,100,14],_c [qhK,qay,qad,qcn,qbn,qal,qbe,qaD,qhO,qhR,qbF,qau,qaK,qe9] [2,52,4,15,3,35,26,1,1,17,22,10,40,2],_c [qhK,qay,qac,qad,qa5,qcn,qbn,qa6,qam,qah,qhO,qhS,qbF,qaK,qbP,qhT] [7,146,4,9,19,19,24,20,45,2,8,10,171,4,4,1],_c [qhK,qay,qaB,qad,qcn,qbn,qam,qaD,qbH,qhO,qbF,qaK,qbU] [2,44,7,2,8,9,15,1,1,2,42,8,2],_c [qad,qaj,qen] [1,2,1],_c [qaa,qab,qbn,qaf,qag,qby] [2,2,2,1,1,1],_c [qaa,qbf,qbJ] [1,1,1],_c [qhK,qaa,qab,qac,qbn,qag,qam,qan,qah,qbH,qhO,qbh,qai,qbB,qaq] [2,9,9,5,5,1,15,1,2,1,2,2,4,2,44],_c [qhK,qay,qaa,qab,qac,qag,qal,qam,qan,qbe,qah,qbh,qai,qen,qar] [2,60,28,28,36,2,2,18,2,49,7,14,14,8,56],_c [qhK,qaa,qab,qac,qbl,qae,qal,qam,qah,qhP,qai,qbB,qbq,qbc,qhU] [1,46,46,44,16,19,1,1,10,4,20,4,2,8,84],_c [qar,qbc] [1,1],_c [qaq,qbq] [1,1],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qaa,qab,qaB,qag,qaC,qah,qcc,qhV,qbq,qhW,qhX] [10,8,4,4,2,1,2,2,14,2,5],_c [qhK,qaa,qab,qa5,qae,qag,qal,qaC,qam,qah,qhP,qcc,qbh,qhY,qbB,qbq,qhW,qhX] [29,532,529,124,16,6,29,3,115,33,104,3,219,62,104,552,66,229],_c [qaa,qab,qag,qal,qaC,qaG,qaX,qbq,qbc,qhX] [12,10,4,4,1,1,4,8,4,4],_c [qay,qaa,qab,qac,qae,qah,qbh,qhZ,qh0] [2,4,4,4,2,1,2,2,1],_c [qhK,qay,qaa,qab,qac,qal,qaC,qam,qah,qaE,qbh,qaX,qh1,qhW,qh0] [2,146,56,40,12,58,16,18,1,16,22,56,16,2,45],_c [qhK,qay,qaa,qab,qag,qal,qaC,qam,qaD,qaG,qbw,qbh,qaX,qh2,qh0] [2,126,48,38,9,58,5,18,2,5,11,14,56,4,33],_c [qhK,qay,qaa,qab,qaB,qa5,qag,qal,qam,qaD,qbx,qbh,qaX,qh2,qh1,qh0] [2,70,8,8,20,64,32,58,18,7,32,26,56,14,24,5],_c [qhK,qay,qaa,qaB,qbl,qag,qal,qaC,qam,qaD,qaH,qaX,qbJ,qh2,qhW,qh0] [2,58,16,20,2,32,58,16,18,7,16,56,20,20,6,5],_c [qhK,qay,qaB,qag,qal,qam,qan,qaD,qbh,qaz,qaX,qbJ,qh1,qh3] [1,86,52,8,29,9,8,14,11,21,28,3,8,28],_c [qaI,qav] [1,1],_c [qaa,qab,qac,qae,qah,qbh,qaL,qhZ] [2,2,4,2,1,2,1,2],_c [qhK,qay,qaa,qac,qal,qaC,qam,qah,qaE,qbh,qaX,qaL,qbJ,qh2,qhW] [2,48,16,12,58,16,18,1,16,14,56,45,58,4,6],_c [qhK,qay,qaa,qag,qal,qaC,qam,qaD,qaG,qbw,qbh,qaX,qaL,qbJ,qh2] [2,60,10,9,58,5,18,2,5,11,14,56,33,28,4],_c [qhK,qay,qaa,qaB,qag,qal,qaC,qam,qaD,qaH,qbw,qbh,qaX,qaL,qbJ,qh2] [2,60,10,20,14,58,10,18,7,10,6,4,56,23,48,14],_c [qhK,qay,qaB,qa5,qag,qal,qam,qaD,qbx,qbh,qaX,qaL,qbJ,qh2,qhW] [2,48,20,64,32,58,18,7,32,14,56,5,14,20,6],_c [qhK,qay,qaB,qag,qal,qam,qan,qaD,qbh,qaX,qaL,qbJ,qh1,qh3] [2,88,20,16,58,18,16,7,22,56,21,6,16,14],_c [qal,qaK,qaX,qbc] [1,1,1,1],_c [qhK,qay,qaa,qab,qac,qa5,qal,qa6,qam,qah,qbh,qa7,qai,qbc,qh4,qh1] [2,60,81,81,44,45,2,53,18,9,22,45,18,53,8,16],_c [qhK,qay,qaa,qab,qac,qa5,qae,qag,qal,qa6,qam,qan,qbh,qa7,qh5,qh6] [16,480,552,552,64,552,32,88,16,264,144,88,144,552,13,275],_c [qaq,qbq] [1,1],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qac,qaB,qa6,qaz,qhV,qav,qh7] [8,12,4,2,1,5,4],_c [qaq,qbq] [1,1]]
private theorem _k15:FQ.YKv 22 _c15=true:=by decide +kernel
@[reducible] private noncomputable def _c16:List FQ.C:=[_c [qhK,qay,qac,qa5,qal,qbI,qam,qan,qcc,qbh,qbt,qa7,qaL,qbJ,qh1] [1,30,4,28,1,7,9,1,7,11,15,28,22,16,8],_c [qhK,qay,qac,qaB,qa5,qal,qbI,qam,qah,qcc,qbh,qbu,qa7,qaL,qbP,qh1] [1,30,18,10,28,1,7,9,1,7,11,14,28,9,2,8],_c [qaI,qav] [1,1],_c [qaq,qbq] [1,1],_c [qhK,qay,qac,qa5,qal,qbI,qam,qan,qcc,qbh,qbt,qa7,qaL,qbJ,qh1] [1,30,4,28,1,7,9,1,7,11,15,28,22,16,8],_c [qhK,qay,qac,qaB,qa5,qal,qbI,qam,qah,qcc,qbh,qbu,qa7,qaL,qbP,qh1] [1,30,18,10,28,1,7,9,1,7,11,14,28,9,2,8],_c [qah,qaK,qhV,qai] [1,4,1,2],_c [qhK,qay,qac,qaB,qa5,qag,qal,qbI,qam,qan,qaD,qcc,qbh,qa7,qbU,qh1] [2,60,36,56,56,37,2,14,18,9,7,14,22,56,14,16],_c [qaq,qbq] [1,1],_c [qaa,qab,qaC,qah,qaG,qbt,qhV,qai] [4,2,1,1,1,4,1,2],_c [qhK,qay,qaa,qab,qac,qa5,qal,qbI,qam,qah,qaG,qcd,qbh,qbu,qa7,qbA,qai,qh1] [6,180,228,186,84,116,6,42,54,15,42,7,52,147,168,12,30,44],_c [qhK,qay,qaa,qab,qac,qa5,qal,qbI,qam,qah,qaG,qcd,qbh,qbu,qa7,qbC,qai,qh1] [2,60,84,66,36,36,2,14,18,7,14,1,16,51,56,2,14,12],_c [qhK,qay,qaa,qab,qac,qbG,qal,qbI,qam,qaG,qce,qbh,qbu,qa7,qbA,qh1] [1,30,28,21,4,1,1,7,9,7,5,4,22,28,7,8],_c [qhK,qay,qaa,qab,qac,qa5,qal,qbI,qam,qah,qaG,qce,qbh,qbu,qa7,qbC,qai,qh1] [2,60,84,64,36,28,2,14,18,7,14,2,14,51,56,3,14,12],_c [qar,qbc] [1,1],_c [qhK,qay,qaB,qa5,qag,qal,qan,qah,qaW,qbm,qbh,qhY,qai,qbJ,qh1] [2,60,160,98,2,2,2,7,10,77,43,49,14,76,58],_c [qaq,qbq] [1,1],_c [qhK,qay,qaB,qa5,qal,qan,qah,qaW,qbz,qbh,qbt,qhY,qai,qbJ,qh1] [2,60,168,260,2,2,7,10,79,124,160,51,14,84,220],_c [qhK,qay,qaa,qab,qaB,qa5,qal,qam,qan,qbz,qbh,qbu,qa7,qhY,qbN,qh1] [6,180,164,164,4,196,6,12,27,49,80,125,84,7,84,76],_c [qaq,qbq] [1,1],_c [qhK,qay,qaa,qab,qac,qa5,qbG,qal,qa6,qaW,qbz,qbh,qbu,qdC,qhL,qh1] [1,30,37,37,4,24,1,1,4,5,14,9,18,9,4,4],_c [qhK,qay,qaB,qa5,qal,qbI,qam,qhP,qaE,qbz,qbh,qa7,qdD,qhY,qhL,qbJ,qh1] [11,170,204,376,11,59,101,20,59,20,205,212,40,62,24,96,256],_c [qhK,qay,qaa,qab,qac,qa5,qal,qbI,qah,qhP,qaW,qaG,qbz,qcd,qbh,qbu,qdD,qhL,qai] [8,208,312,305,160,140,8,7,32,4,30,7,94,12,56,172,8,28,64],_c [qhK,qay,qaa,qab,qac,qbl,qaN,qal,qa6,qam,qbo,qbz,qce,qda,qbA,qdD,qhL] [2,52,31,31,3,7,6,1,16,1,1,17,23,48,18,11,16],_c [qhK,qay,qaa,qac,qa5,qaN,qal,qa6,qah,qaW,qbz,qce,qbh,qbC,qdD,qhL,qai,qbJ] [8,240,30,180,40,177,8,36,37,40,112,32,26,15,177,36,74,12],_c [qhK,qay,qaa,qab,qac,qa5,qal,qbI,qam,qhP,qaH,qbh,qa7,qdD,qhY,qhL,qbB,qh1] [20,208,86,86,52,147,20,41,89,49,41,177,133,82,7,31,8,156],_c [qaq,qbJ,qh8] [1,1,1],_c [qac,qaJ,qah,qax,qai,qbB] [4,2,1,4,2,1],_c [qhK,qay,qaa,qab,qac,qad,qaf,qag,qal,qam,qan,qaz,qau,qar] [1,30,7,7,4,3,21,22,1,9,1,7,8,28],_c [qaq,qbJ,qh8] [1,1,1],_c [qaa,qaB,qaC,qcc,qbt,qaz,qhV,qav,qbJ] [1,4,1,1,2,1,1,1,2],_c [qar,qbc] [1,1],_c [qhK,qay,qaa,qac,qad,qal,qaC,qam,qcc,qbt,qaX,qaL,qbJ,qau,qbc] [1,30,9,4,3,33,9,9,9,18,32,22,21,8,4],_c [qhK,qay,qaa,qac,qad,qal,qaC,qbI,qam,qcc,qb3,qbt,qa7,qaL,qbJ,qau,qbc] [1,30,1,4,3,1,1,8,9,9,32,18,32,22,13,8,4],_c [qaa,qab,qaC,qah,qaG,qbt,qhV,qai] [4,2,1,1,1,4,1,2],_c [qaa,qab,qaf,qbu,qav] [2,2,1,1,1],_c [qar,qbc] [1,1],_c [qhK,qay,qaa,qac,qad,qal,qaC,qam,qan,qaE,qbu,qaX,qaL,qh9,qbJ] [1,30,5,4,7,25,5,7,2,5,2,24,20,2,21],_c [qhK,qay,qaa,qab,qac,qad,qal,qaC,qam,qan,qaG,qbu,qaX,qaL,qh9] [2,60,18,8,8,14,50,5,14,9,5,29,48,15,4],_c [qhK,qay,qaa,qac,qad,qal,qaC,qam,qaH,qbu,qaX,qhV,qaL,qh9,qbJ] [2,60,10,4,4,30,10,4,10,20,28,1,23,14,28],_c [qhK,qay,qaa,qac,qad,qal,qaC,qbI,qam,qaE,qb3,qaz,qa7,qaL,qbJ,qau] [1,30,1,4,3,1,1,7,9,8,28,1,28,22,16,8],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qan,qah,qaG,qb3,qbu,qaz,qa7,qai,qh9] [1,30,37,31,16,7,1,6,7,1,3,6,24,25,1,24,6,2],_c [qhK,qay,qaa,qac,qad,qal,qaC,qbI,qam,qaH,qbm,qb3,qbu,qa7,qaL,qh9,qbJ] [2,60,2,8,5,2,2,7,4,9,2,28,18,28,26,12,22],_c [qaa,qab,qbm,qbj,qia,qau] [2,2,1,1,1,2],_c [qar,qbc] [1,1],_c [qhK,qay,qaa,qab,qac,qad,qbn,qal,qan,qhO,qbz,qb3,qbu,qaz,qaX,qau] [19,562,571,571,72,55,3,188,61,1,170,340,401,44,170,146],_c [qhK,qay,qaa,qab,qac,qad,qaf,qal,qbI,qan,qaE,qbz,qb3,qbu,qaz,qa7,qau] [2,60,65,65,8,6,6,2,5,2,5,18,56,44,9,20,16],_c [qaq,qbJ,qh8] [1,1,1],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qan,qaG,qbz,qb3,qbu,qa7,qdC,qau] [2,60,70,65,8,6,2,5,2,5,18,56,44,20,14,16],_c [qhK,qay,qac,qad,qaN,qbG,qal,qbI,qam,qan,qah,qaG,qbz,qb3,qa7,qdD,qai,qbJ,qcf] [1,30,12,7,24,2,1,3,1,1,2,3,8,20,12,24,4,12,3],_c [qhK,qay,qaa,qab,qac,qad,qa5,qbG,qal,qam,qan,qah,qbu,qa7,qbN,qai,qcg] [1,30,64,39,40,7,20,2,1,9,8,9,31,28,28,18,25],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qan,qah,qaG,qbz,qcd,qb3,qbu,qa7,qai,qcg] [2,60,104,89,56,14,2,5,2,12,5,18,4,40,56,20,24,10],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qhP,qaG,qce,qbu,qa7,qbA,qdD,qhL,qai] [19,250,216,166,160,88,19,50,91,21,40,50,41,79,172,45,80,28,42],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qaG,qce,qb3,qbu,qa7,qbC,qhL,qai] [8,240,372,277,180,26,8,65,72,37,65,32,40,213,224,15,36,74],_c [qhK,qay,qaa,qab,qac,qae,qal,qaC,qbI,qam,qaH,qbz,qb3,qbj,qbu,qa7,qau] [1,30,28,27,4,1,1,1,4,3,5,6,28,9,22,16,24],_c [qaI,qav] [1,1],_c [qaq,qbJ,qh8] [1,1,1],_c [qhK,qay,qaa,qac,qad,qcn,qal,qaC,qam,qaE,qar,qaL,qbJ,qau] [1,30,1,4,3,8,1,1,9,1,28,22,37,8],_c [qhK,qay,qaa,qac,qad,qcn,qal,qaC,qam,qaE,qaX,qaL,qbJ,qau] [1,30,8,4,3,1,29,8,9,8,28,22,23,8],_c [qhK,qay,qaa,qac,qad,qcn,qal,qaC,qbI,qam,qaE,qb3,qa7,qaL,qbJ,qau] [1,30,1,4,3,1,1,1,7,9,8,28,28,22,16,8],_c [qaa,qab,qaC,qah,qaG,qbt,qhV,qai] [4,2,1,1,1,4,1,2],_c [qhK,qay,qaa,qaB,qbn,qal,qaC,qah,qhO,qaH,qbm,qbj,qbt,qhV,qai,qbJ,qau] [4,104,67,208,6,2,67,10,2,67,34,159,134,64,20,133,220],_c [qhK,qay,qaa,qab,qac,qad,qbn,qal,qan,qah,qhO,qbz,qb3,qbt,qai,qaL,qau] [4,104,14,14,48,8,6,2,3,10,2,34,68,71,20,64,20],_c [qhK,qay,qac,qad,qcn,qal,qam,qan,qbu,qar,qaL,qbJ,qau] [1,30,4,3,7,1,9,1,1,28,21,35,8],_c [qhK,qay,qaa,qac,qad,qal,qaC,qam,qah,qaE,qaX,qai,qaL,qbJ,qau] [2,60,16,12,6,58,16,18,1,16,56,2,45,46,16],_c [qhK,qay,qaa,qab,qac,qad,qal,qaC,qam,qan,qaG,qbm,qbu,qaX,qaL] [2,60,10,4,8,14,42,3,10,9,3,8,21,40,23],_c [qhK,qay,qaa,qac,qal,qaC,qam,qah,qaH,qbm,qbu,qaX,qai,qaL,qbJ,qau] [10,300,38,68,122,38,6,7,38,84,76,112,14,151,32,64],_c [qhK,qay,qaa,qab,qac,qad,qal,qan,qah,qbz,qb3,qbu,qaX,qai,qaL,qau] [2,60,58,58,16,6,22,7,2,18,36,43,20,4,3,16],_c [qhK,qay,qac,qad,qal,qbI,qam,qan,qaE,qb3,qbu,qa7,qaL,qbJ,qau] [1,30,4,3,1,7,9,1,7,28,1,28,21,14,8],_c [qaq,qbJ,qh8] [1,1,1],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qan,qaG,qb3,qbu,qa7,qdC,qau] [1,30,35,28,4,3,1,7,9,1,7,28,22,28,7,8],_c [qhK,qay,qaa,qac,qad,qaN,qbG,qal,qbI,qam,qan,qah,qaG,qb3,qa7,qdD,qai,qbJ,qcf] [1,30,4,12,7,24,2,1,7,9,1,2,7,20,28,24,4,16,3],_c [qhK,qay,qaa,qab,qac,qad,qbG,qal,qam,qan,qah,qb3,qbu,qa7,qbN,qai,qcg] [1,30,64,39,40,7,2,1,9,8,9,20,31,28,28,18,25],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qaG,qcd,qb3,qbu,qa7,qhL,qai,qcg] [1,30,48,39,24,7,1,8,9,5,8,2,20,27,28,4,10,1],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qhP,qaG,qce,qbu,qa7,qbA,qdD,qhL,qai] [19,250,216,166,160,88,19,50,91,21,40,50,41,79,172,45,80,28,42],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qaG,qce,qbu,qa7,qbC,qhL,qai,qcg] [2,60,108,73,60,4,2,15,18,13,15,8,57,56,5,4,26,10],_c [qhK,qay,qaa,qab,qac,qae,qal,qaC,qbI,qam,qaH,qb3,qbu,qa7,qaL,qau] [1,30,16,15,4,7,1,1,7,9,8,28,16,28,6,12],_c [qah,qaK,qhV,qai] [1,4,1,2],_c [qhK,qay,qaB,qcn,qbG,qal,qam,qan,qar,qb3,qbj,qhY,qbJ,qau] [1,30,84,7,1,1,31,1,72,40,39,22,121,92],_c [qhK,qay,qaB,qag,qal,qan,qah,qaW,qbm,qb3,qbj,qhY,qai,qbJ,qau] [2,60,160,2,2,2,7,10,77,98,15,49,14,76,58]]
private theorem _k16:FQ.YKv 22 _c16=true:=by decide +kernel
@[reducible] private noncomputable def _c17:List FQ.C:=[_c [qaq,qbJ,qh8] [1,1,1],_c [qhK,qay,qaB,qal,qan,qah,qaW,qbz,qb3,qbj,qbt,qhY,qai,qbJ,qau] [2,60,168,2,2,7,10,79,260,96,160,51,14,84,220],_c [qhK,qay,qaB,qaf,qal,qam,qbb,qah,qb3,qbj,qbu,qar,qhY,qai,qau] [6,180,20,109,6,86,12,21,64,46,121,232,32,42,176],_c [qhK,qay,qaa,qab,qac,qad,qal,qan,qah,qaW,qbz,qb3,qbu,qaX,qai,qau] [4,120,140,140,44,12,32,11,7,6,42,84,95,28,14,32],_c [qaq,qbJ,qh8] [1,1,1],_c [qhK,qay,qaa,qab,qac,qad,qal,qan,qaW,qbz,qb3,qbu,qdC,qau] [1,30,35,35,4,3,1,1,5,14,28,22,7,8],_c [qhK,qay,qaa,qab,qac,qad,qbG,qal,qan,qah,qaW,qbz,qb3,qbu,qai,qcf] [1,30,36,39,12,7,2,1,1,2,5,14,20,24,4,3],_c [qhK,qay,qaa,qab,qac,qad,qa5,qbG,qal,qam,qan,qah,qbu,qa7,qbN,qai,qcg] [1,30,64,39,40,7,20,2,1,9,8,9,31,28,28,18,25],_c [qhK,qay,qaa,qab,qac,qad,qa5,qal,qbI,qam,qah,qaE,qbu,qa7,qhL,qai,qau,qcg] [1,30,120,75,96,3,28,1,8,9,23,8,45,28,4,46,8,45],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qan,qah,qaG,qcd,qb3,qbu,qa7,qai,qcg] [1,30,52,40,28,7,1,7,9,1,6,7,2,20,28,28,12,5],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qhP,qaG,qce,qbu,qa7,qbA,qdD,qhL,qai] [19,250,216,166,160,88,19,50,91,21,40,50,41,79,172,45,80,28,42],_c [qhK,qay,qaa,qab,qac,qad,qal,qbI,qam,qah,qaG,qce,qb3,qbu,qa7,qbC,qhL,qai] [8,240,372,277,180,26,8,65,72,37,65,32,40,213,224,15,36,74],_c [qhK,qay,qaa,qab,qac,qad,qae,qbG,qal,qbI,qam,qah,qaH,qbu,qa7,qhL,qai,qcg] [1,30,64,42,40,2,3,7,1,8,9,9,8,31,28,4,18,22],_c [qhK,qaa,qab,qac,qad,qbn,qaf,qam,qah,qbH,qhO,qbw,qai,qbB,qib] [2,51,51,5,2,3,1,15,2,1,2,1,4,3,44],_c [qhK,qaa,qab,qac,qbn,qag,qam,qah,qbH,qhO,qbx,qb3,qai,qbB,qau,qib] [2,55,55,5,7,2,15,2,1,2,2,4,4,1,4,44],_c [qhK,qay,qaB,qad,qcn,qag,qal,qam,qan,qaD,qar,qco,qbJ,qau] [1,30,80,3,49,1,1,9,1,21,28,42,115,8],_c [qhK,qay,qaB,qad,qcn,qag,qal,qam,qan,qaD,qaX,qco,qbJ,qau] [1,30,52,3,21,8,29,9,8,14,28,28,59,8],_c [qhK,qay,qaa,qaB,qad,qa5,qcn,qal,qaC,qbI,qam,qaD,qaE,qa7,qco,qbJ,qau] [1,30,1,84,3,28,45,1,1,7,9,22,8,28,44,100,8],_c [qhK,qay,qab,qaB,qad,qa5,qcn,qal,qbI,qam,qan,qaD,qaG,qb9,qa7,qco,qbJ,qau] [1,30,22,84,3,28,22,1,7,9,1,22,7,29,28,44,122,8],_c [qhK,qay,qaB,qad,qa5,qcn,qag,qal,qam,qan,qaD,qa7,qbN,qco,qbJ,qau] [1,30,52,3,28,21,8,1,9,8,14,28,28,28,59,8],_c [qhK,qab,qac,qaB,qad,qcn,qbn,qa6,qbI,qam,qbH,qhO,qaG,qaq,qhL,qfK] [8,9,20,32,8,12,36,4,3,60,4,8,3,176,16,12],_c [qaa,qbf,qbJ] [1,1,1],_c [qhK,qaa,qab,qaB,qbl,qbn,qbG,qag,qam,qbH,qhO,qda,qbA,qaq,qhL,qfL,qic] [6,22,12,9,8,27,7,3,45,3,6,56,14,132,2,10,2],_c [qhK,qaa,qab,qaB,qbl,qbn,qag,qam,qbH,qhO,qda,qbC,qaq,qhL,qfL,qic] [2,26,4,3,12,9,1,15,1,2,56,7,44,3,8,3],_c [qb3,qda] [1,1],_c [qb3,qbY,qid] [2,2,1],_c [qhK,qaa,qab,qaB,qad,qcn,qbn,qa6,qbI,qam,qan,qhO,qaG,qcd,qa7,qaq,qie,qif] [204,96,89,192,168,452,756,204,7,1584,62,252,7,30,168,4104,64,24],_c [qhK,qaa,qac,qbn,qal,qa6,qbI,qam,qhO,qaG,qce,qbj,qa7,qbA,qaq,qbJ,qau] [8,7,16,12,4,108,7,68,4,7,28,36,136,40,208,11,64],_c [qaa,qab,qbn,qag,qbx,qbj,qbC,qau,qax,qf2] [12,10,6,3,4,6,1,8,6,3],_c [qhK,qaa,qac,qad,qcn,qaJ,qag,qal,qbI,qam,qaG,qce,qa7,qaq,qbJ,qcl,qf3] [1,7,4,17,7,16,14,1,7,9,7,14,28,30,34,20,8],_c [qaa,qab,qac,qag,qah,qbx,qbj,qbC,qax,qcI,qig] [12,10,12,3,3,4,6,1,12,8,6],_c [qhK,qaa,qac,qad,qal,qa6,qbI,qam,qaG,qce,qa7,qbC,qaq,qbJ,qau,qcG] [6,41,24,6,6,132,9,54,9,20,168,16,180,11,8,42],_c [qhK,qaa,qab,qac,qad,qcn,qag,qal,qa6,qam,qan,qa7,qaq,qau,qih,qif] [3,225,225,12,9,7,10,87,56,27,10,84,90,24,28,42],_c [qhK,qaB,qad,qcn,qbn,qam,qaD,qbH,qhO,qaq,qbJ,qii] [2,7,2,8,9,15,1,1,2,44,2,2],_c [qhK,qaa,qab,qaB,qad,qcn,qbn,qag,qbI,qam,qbH,qhO,qaG,qaq,qfL,qij] [18,45,39,27,18,59,81,9,1,135,9,18,1,396,5,4],_c [qaa,qca,qdC] [1,1,1],_c [qaa,qbf,qbJ] [1,1,1],_c [qhK,qay,qab,qa5,qaN,qaJ,qal,qbI,qam,qaD,qhP,qaG,qbh,qa7,qdD,qhL,qco,qcf] [1,14,2,10,1,2,1,3,5,1,2,3,7,10,7,2,2,5],_c [qhK,qay,qaa,qac,qa5,qaN,qaJ,qal,qbI,qam,qaG,qbw,qcd,qbh,qa7,qdD,qhL,qbJ] [5,150,36,20,100,73,37,5,36,45,36,4,10,35,140,110,4,79],_c [qhK,qay,qaa,qac,qa5,qaN,qaJ,qal,qbI,qam,qaG,qbx,qcd,qbh,qa7,qdD,qhL,qbJ] [5,150,36,20,100,73,37,5,36,45,36,8,14,35,140,110,4,79],_c [qaa,qbl,qce,qda,qbA,qbJ,qcg] [1,1,1,4,1,1,1],_c [qhK,qay,qaa,qac,qaN,qaJ,qal,qbI,qam,qaG,qce,qda,qbh,qa7,qbC,qdD,qhL,qbJ] [5,150,64,20,73,37,5,36,45,36,20,12,7,140,14,110,4,107],_c [qhK,qay,qab,qac,qad,qaN,qbG,qal,qbI,qam,qaG,qb3,qa7,qdD,qhL,qbJ,qau,qdH] [1,30,1,4,5,22,1,1,8,9,8,24,28,22,4,16,4,9],_c [qhK,qay,qaa,qac,qad,qaN,qaJ,qal,qbI,qam,qaG,qbw,qcd,qb3,qa7,qdD,qbJ,qdR] [1,30,8,4,7,14,8,1,7,9,7,1,2,20,28,22,16,1],_c [qhK,qay,qaa,qac,qad,qaN,qaJ,qal,qbI,qam,qaG,qbw,qce,qb3,qa7,qdD,qbJ,qdR] [1,30,8,4,7,14,8,1,7,9,7,3,4,20,28,22,16,1],_c [qhK,qay,qaa,qac,qad,qaN,qaJ,qal,qbI,qam,qaG,qbx,qcd,qb3,qa7,qdD,qbJ,qdR] [1,30,8,4,7,14,8,1,7,9,7,2,3,20,28,22,16,1],_c [qhK,qay,qaa,qac,qaN,qal,qbI,qam,qah,qaG,qce,qbj,qa7,qbA,qdD,qbJ,qau,qik] [3,90,21,16,67,3,21,27,1,21,17,16,76,21,67,71,32,2],_c [qhK,qay,qaa,qaN,qal,qbI,qam,qan,qaD,qaG,qce,qa7,qbA,qdD,qbJ,qil] [1,30,7,21,1,7,9,4,1,7,11,36,7,21,21,2],_c [qhK,qaa,qac,qaN,qal,qbI,qam,qah,qaG,qbx,qbj,qa7,qbC,qdD,qbJ,qau,qbR,qim] [12,178,228,405,12,84,108,45,84,20,78,336,47,309,556,136,96,90],_c [qhK,qay,qaa,qaB,qad,qaJ,qal,qbI,qam,qaD,qaG,qce,qa7,qbC,qdD,qbJ,qin,qio] [3,182,31,24,21,57,3,21,27,9,21,22,84,5,57,8,20,18],_c [qhK,qaa,qac,qaN,qal,qbI,qam,qah,qaG,qbx,qbj,qa7,qbC,qdD,qbJ,qbR,qig,qip] [4,78,188,275,4,28,36,43,28,44,82,112,25,131,148,144,86,120],_c [qhK,qay,qaa,qac,qad,qaN,qal,qbI,qam,qaG,qce,qa7,qbC,qdD,qbJ,qau,qbT] [3,90,37,12,3,45,3,21,27,21,10,84,8,66,64,4,21],_c [qhK,qay,qaa,qac,qad,qaN,qaJ,qal,qbI,qam,qaD,qaG,qce,qa7,qbC,qdD,qbJ,qii] [2,60,24,4,4,25,18,2,14,18,1,14,8,56,5,43,44,2],_c [qhK,qay,qaB,qcn,qbG,qag,qal,qbI,qam,qan,qaD,qaH,qa7,qco,qbJ,qen] [1,30,52,21,7,8,1,7,9,1,14,7,28,28,59,4],_c [qiq,qay,qcn,qae,qbn,qaf,qag,qam,qcP,qir,qar,qaj] [2,19,11,1,12,61,61,4,57,3,80,86],_c [qiq,qaM,qay,qcn,qae,qbn,qaf,qag,qam,qir,qar,qau] [2,57,19,11,1,12,61,61,4,3,80,28],_c [qar,qbc] [1,1],_c [qar,qbc] [1,1],_c [qiq,qay,qaa,qab,qad,qae,qbn,qag,qal,qam,qan,qir,qaX,qbc,qaj] [2,19,176,176,333,112,12,61,244,4,61,3,244,164,416],_c [qiq,qay,qaa,qad,qa5,qae,qbn,qag,qaC,qam,qbe,qis,qcc,qaX,qaY,qit,qau] [4,56,24,57,244,23,24,110,24,32,54,12,55,96,31,232,8],_c [qar,qbc] [1,1],_c [qiq,qaM,qay,qbn,qal,qam,qbe,qis,qcc,qbm,qaY,qbc,qiu,qiv,qbt] [1,11,14,6,38,5,41,3,8,3,8,2,3,19,16],_c [qaa,qad,qaW,qbm,qbf,qiw] [2,1,1,1,2,2],_c [qal,qda,qiu] [1,1,1],_c [qiq,qaM,qay,qbn,qal,qam,qbe,qis,qcc,qb3,qbj,qaY,qbc,qiv,qbt] [1,17,14,6,35,8,41,3,8,3,3,8,2,25,16],_c [qad,qaW,qbm,qiw,qbF] [1,1,1,2,2],_c [qiq,qaa,qad,qbn,qaf,qag,qal,qaC,qis,qaW,qcc,qbm,qaX,qiu,qau,qbJ,qaq] [2,16,17,12,50,82,76,16,6,7,16,23,64,6,4,32,28],_c [qaq,qbq] [1,1],_c [qaa,qab,qal,qan,qax,qaX,qbc,qbt] [2,2,4,1,2,4,4,1],_c [qiq,qay,qaa,qaB,qbn,qal,qaC,qam,qis,qcc,qb3,qbj,qaz,qaY,qhV,qau,qbJ,qbt] [4,56,164,656,24,232,164,32,12,219,12,12,141,55,164,100,655,438],_c [qiq,qay,qaa,qaB,qae,qbn,qal,qaC,qir,qcc,qbm,qb3,qbj,qaX,qhY,qau,qbJ,qbt] [2,19,18,244,8,12,72,18,3,18,65,122,36,72,61,114,250,36],_c [qiq,qay,qaa,qad,qbn,qal,qaC,qis,qaW,qcc,qbm,qaI,qaX,qiu,qau,qbJ,qbt] [2,28,16,17,12,76,16,6,7,16,23,82,64,6,4,168,32],_c [qal,qaK,qaX,qbc] [1,1,1,1],_c [qiq,qay,qaa,qad,qbn,qag,qal,qaC,qis,qaW,qcc,qbm,qaX,qaY,qiu,qau,qb8] [2,28,12,17,12,82,76,12,6,7,16,23,48,4,6,4,50],_c [qiq,qay,qaa,qab,qae,qbn,qag,qal,qck,qix,qis,qcc,qbz,qaY,qiu,qau] [30,268,256,256,8,256,692,912,33,43,4,106,240,106,484,302],_c [qiq,qaM,qay,qbl,qa5,qbn,qag,qal,qam,qbe,qcc,qaY,qbc,qiy,qiv] [1,17,14,3,3,6,16,35,8,25,8,8,2,3,25],_c [qad,qae,qag,qal,qcc,qaY,qiw,qeo,qbF] [3,1,2,4,1,1,4,2,8],_c [qiq,qay,qaa,qaf,qag,qal,qaC,qam,qan,qck,qir,qcc,qaX,qau,qbR,qbJ] [4,32,12,40,77,100,12,8,13,3,6,12,100,34,27,12],_c [qaa,qab,qae,qbn,qau,qbp,qbT] [1,1,1,1,2,3,1],_c [qaa,qbf,qbJ] [1,1,1]]
private theorem _k17:FQ.YKv 22 _c17=true:=by decide +kernel
@[reducible] private noncomputable def _c18:List FQ.C:=[_c [qiq,qay,qaa,qaB,qa5,qae,qbn,qag,qal,qaC,qam,qcc,qbh,qaX,qhV,qiy,qbv,qbJ] [4,56,73,72,12,5,24,146,232,73,32,73,43,220,18,12,40,121],_c [qiq,qay,qaa,qaB,qa5,qae,qbn,qag,qal,qaC,qam,qcc,qbh,qaX,qhY,qiy,qbv,qbJ] [8,112,137,216,132,73,48,274,572,137,118,137,149,548,54,24,62,305],_c [qiq,qaa,qaB,qad,qae,qbn,qag,qal,qaC,qam,qcc,qb3,qaq,qaY,qhV,qiy,qau,qbJ] [4,18,72,3,5,24,146,232,18,32,73,12,56,55,18,12,80,122],_c [qiq,qay,qaa,qaB,qbn,qal,qaC,qam,qcc,qb3,qbj,qbt,qaY,qhV,qiy,qau,qbT,qbJ] [4,56,164,656,165,232,164,32,219,12,12,438,55,164,12,100,141,655],_c [qiq,qay,qaa,qaB,qad,qae,qbn,qal,qaC,qam,qcc,qb3,qbu,qaY,qhV,qiy,qau,qbJ] [4,56,18,72,3,5,24,232,18,32,73,12,146,55,18,12,80,66],_c [qiq,qay,qaB,qad,qae,qbn,qag,qal,qam,qcc,qb3,qaY,qhY,qiy,qau,qbJ] [8,112,216,87,73,48,274,572,118,137,132,137,54,24,124,168],_c [qiq,qaM,qay,qad,qa5,qae,qbn,qag,qal,qam,qcc,qaY,qiy,qau,qer] [4,84,56,57,12,23,24,110,232,32,55,55,12,8,54],_c [qiq,qay,qaa,qad,qa5,qbn,qbG,qag,qaC,qan,qix,qir,qis,qaG,qaX,qaY,qiz] [8,44,58,34,120,58,21,206,4,11,10,16,204,54,60,50,232],_c [qiq,qay,qaa,qad,qae,qbn,qag,qal,qam,qaG,qaY,qfn,qbc,qaj,qiA] [4,56,41,111,41,97,164,188,32,41,41,12,90,64,73],_c [qiq,qaM,qay,qaa,qae,qbn,qag,qal,qam,qaG,qaY,qfn,qbc,qau,qiA] [4,37,56,41,4,60,164,188,32,41,41,12,16,84,36],_c [qiq,qay,qaa,qab,qad,qae,qag,qal,qam,qan,qir,qaX,qbc,qaj,qiB] [2,19,164,164,297,100,61,244,4,61,3,244,140,368,12],_c [qiq,qay,qaa,qad,qae,qbn,qag,qal,qam,qan,qaG,qaX,qaY,qfn,qau,qiB] [14,196,121,51,31,47,574,928,112,90,121,360,121,42,226,37],_c [qiq,qaa,qab,qad,qae,qbn,qag,qal,qa6,qam,qan,qir,qaX,qbD,qbc,qaq] [2,1,1,8,8,12,9,36,52,4,9,3,36,13,8,19],_c [qiq,qay,qaa,qab,qad,qag,qal,qa6,qam,qan,qck,qix,qaX,qbD,qbc,qbR] [40,264,516,516,39,192,768,68,320,192,88,60,768,17,516,388],_c [qiq,qay,qaa,qab,qae,qbn,qa6,qix,qbm,qbD,qbc,qbp,qbT] [8,88,155,155,15,127,316,12,64,79,28,6,67],_c [qay,qaa,qbf,qbq] [1,1,1,1],_c [qaa,qab,qae,qbn,qbh,qbp,qbT] [1,1,1,1,1,2,1],_c [qiq,qay,qaa,qab,qad,qae,qbn,qag,qal,qa6,qan,qis,qbz,qb3,qaX,qbD,qbT] [12,168,131,131,128,75,131,248,260,244,56,36,96,228,224,61,59],_c [qiq,qay,qaa,qab,qad,qae,qbn,qbG,qag,qal,qa6,qam,qan,qis,qaX,qbD,qbv] [12,168,72,72,12,10,72,9,44,248,448,96,53,36,212,112,112],_c [qar,qbc] [1,1],_c [qiq,qay,qaa,qab,qad,qae,qbn,qbG,qag,qbI,qam,qir,qcc,qa7,qbc,qaj] [2,19,176,176,272,51,12,61,61,61,4,3,61,244,164,416],_c [qiq,qaM,qa5,qae,qbn,qag,qal,qa6,qam,qix,qcc,qaq,qa7,qaY,qbc,qau] [2,2,49,2,15,30,60,49,16,3,15,22,49,15,5,36],_c [qiq,qay,qaa,qa5,qae,qbn,qal,qa6,qam,qix,qcc,qbf,qbt,qa7,qaY,qbc,qau] [2,22,50,79,2,15,60,79,16,3,15,50,30,79,15,35,36],_c [qiq,qay,qaa,qab,qbl,qaf,qag,qal,qir,qcc,qaY,qbc,qau,qbR,qfu] [1,8,5,5,1,7,27,38,2,10,10,5,13,6,1],_c [qiq,qay,qaa,qab,qa5,qae,qbn,qal,qa6,qam,qix,qcc,qbh,qbt,qa7,qaY,qbT] [8,88,131,131,316,44,131,100,316,64,12,25,108,50,316,25,71],_c [qiq,qay,qaa,qab,qbn,qal,qa6,qam,qix,qcc,qb3,qbj,qbt,qa7,qaY,qbc,qau] [2,22,42,42,15,52,79,16,3,13,79,6,26,79,13,27,44],_c [qiq,qay,qaa,qab,qa5,qae,qbn,qaf,qal,qa6,qam,qis,qcc,qbu,qa7,qaY,qau] [1,14,6,6,22,1,6,4,39,19,8,3,9,22,19,9,21],_c [qar,qbc] [1,1],_c [qaa,qag,qal,qaG,qbf,qaY,qbc,qeo] [12,4,4,1,11,1,4,4],_c [qiq,qay,qaa,qad,qa5,qbn,qbG,qag,qam,qix,qis,qaG,qbf,qb9,qaY,qit] [2,26,13,18,68,13,12,81,16,1,4,27,1,15,27,112],_c [qiq,qay,qaa,qad,qae,qbn,qal,qa6,qbI,qam,qix,qis,qaG,qbf,qb9,qa7,qiu] [8,104,52,120,48,52,464,324,27,64,4,16,27,133,108,432,448],_c [qiq,qaM,qbW,qad,qae,qbn,qam,qix,qaG,qbf,qb9,qaY,qaj,qer,qfu] [6,235,38,645,221,97,48,61,52,156,208,52,856,185,104],_c [qiq,qaM,qay,qaa,qa5,qbn,qag,qal,qam,qan,qaG,qa7,qaY,qiy,qau,qbN,qer,qiC] [4,20,56,36,88,18,163,156,32,19,36,76,36,12,76,76,1,6],_c [qaa,qad,qae,qbn,qbf,qiD] [1,1,1,1,1,1],_c [qiq,qaM,qay,qaa,qad,qbn,qag,qal,qam,qaG,qcd,qb9,qaY,qiy,qer,qfu] [4,101,56,23,38,24,113,144,32,55,25,32,55,100,51,88],_c [qiq,qaM,qay,qaa,qad,qbn,qbG,qag,qal,qa6,qam,qaG,qce,qaY,qbA,qiy,qbM,qfu] [4,31,56,55,4,24,24,160,8,4,32,55,36,55,34,236,4,224],_c [qiq,qay,qaa,qad,qbn,qag,qal,qa6,qam,qaG,qce,qbf,qb9,qaY,qbC,qiy,qbM,qfu] [4,56,24,22,24,96,80,68,32,55,50,19,66,55,8,164,68,152],_c [qiq,qay,qaa,qac,qaB,qa5,qbn,qbG,qag,qam,qir,qis,qaG,qbh,qb9,qaY,qit] [2,25,11,1,1,64,12,11,75,12,1,4,25,17,14,25,104],_c [qal,qda,qiu] [1,1,1],_c [qiq,qay,qaa,qac,qaB,qbn,qbG,qag,qal,qam,qaG,qda,qbh,qb9,qaY,qbc,qiy] [16,224,93,7,7,96,100,656,932,128,221,352,152,128,221,4,48],_c [qiq,qay,qab,qac,qaB,qad,qae,qbn,qal,qa6,qbI,qam,qix,qis,qaG,qb3,qb9,qa7] [8,104,81,52,52,120,48,52,16,324,27,64,4,16,27,448,108,432],_c [qiq,qaM,qay,qaa,qad,qa5,qbn,qbG,qag,qam,qan,qix,qca,qa7,qbc,qbN] [6,22,66,167,48,280,45,33,237,48,103,9,167,412,100,412],_c [qiq,qbW,qaa,qad,qa5,qbn,qag,qa6,qam,qix,qaG,qcd,qbf,qa7,qaY,qiE,qfu] [4,8,76,6,16,56,77,58,32,32,26,9,50,52,26,3,52],_c [qiq,qay,qaa,qab,qcn,qbn,qag,qal,qam,qix,qaG,qcd,qda,qbh,qca,qaY] [2,22,36,2,21,15,79,104,16,3,26,11,44,16,8,26],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qa6,qbI,qam,qix,qaG,qcd,qb3,qca,qa7] [8,88,144,87,64,84,60,316,25,64,12,25,44,240,32,416],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qag,qal,qa6,qam,qix,qaG,qbm,qce,qa7,qaY,qbM] [6,66,103,58,48,58,45,161,180,76,1,9,45,47,19,38,45,38],_c [qiq,qaM,qae,qbn,qal,qa6,qam,qis,qbz,qce,qaq,qa7,qbA,qbM,qfu,qiC] [2,18,10,10,4,82,1,8,15,30,28,80,29,2,2,2],_c [qiq,qad,qae,qbn,qal,qa6,qam,qis,qbz,qce,qaq,qa7,qbA,qbM,qfu,qiD] [2,18,28,28,4,82,1,8,15,30,28,80,29,2,2,16],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qiq,qay,qaa,qad,qbn,qbG,qal,qbI,qis,qaW,qaG,qbz,qce,qbu,qa7,qbA,qbM,qfu] [2,28,12,2,12,12,4,12,8,16,12,32,18,82,46,17,2,2],_c [qiq,qaM,qaa,qbl,qcn,qbn,qag,qal,qa6,qix,qaG,qbz,qce,qaq,qaY,qbC,qda,qbM] [10,138,184,14,81,75,363,360,32,15,90,80,110,110,90,47,436,32],_c [qiq,qaa,qbl,qcn,qbn,qag,qa6,qix,qir,qaW,qbz,qce,qaq,qbC,qbY,qbM,qfu] [14,94,18,68,119,436,26,35,11,227,295,107,93,47,100,26,50],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qbG,qix,qaW,qaG,qbz,qce,qbu,qaY,qbC,qfu] [4,36,56,26,2,22,34,7,10,60,4,92,26,154,4,13,8],_c [qiq,qaM,qay,qaa,qad,qa5,qcn,qbn,qbG,qam,qix,qaG,qa7,qaY,qbc,qiF,qfu] [18,1952,154,22,122,1026,95,157,88,144,49,22,1378,22,574,689,44],_c [qiq,qa5,qbn,qbG,qag,qa6,qbI,qam,qck,qis,qcc,qaq,qa7,qbD,qbc,qit] [2,11,13,10,16,51,13,16,1,6,13,26,39,16,13,6],_c [qiq,qaa,qab,qad,qae,qbn,qag,qal,qa6,qbI,qir,qcc,qaq,qa7,qbc,qiu,qfu] [4,18,18,35,13,24,58,158,50,29,8,29,32,166,26,166,4],_c [qiq,qbl,qbn,qbG,qag,qa6,qbI,qam,qck,qcc,qaq,qa7,qbD,qbc,qiy,qfu] [8,11,52,40,64,204,52,64,4,52,104,112,75,52,48,24],_c [qiq,qaa,qab,qa5,qbn,qbG,qa6,qbI,qam,qck,qis,qcc,qaq,qbt,qbD,qbc,qit] [12,8,8,52,100,5,72,12,96,28,36,12,112,19,30,20,36],_c [qiq,qay,qaa,qa5,qae,qbn,qa6,qbI,qam,qis,qcc,qbf,qbt,qa7,qbD,qbc,qit] [4,56,196,164,25,24,164,57,32,12,57,196,114,140,63,172,12],_c [qiq,qay,qaa,qab,qam,qck,qir,qbh,qcG,qbc,qbR,qcl] [30,163,228,228,60,61,45,77,208,20,241,130],_c [qaa,qab,qae,qbn,qbh,qbT,qcl] [1,1,1,1,3,1,4],_c [qiq,qay,qaa,qab,qbl,qa5,qbn,qa6,qbI,qam,qis,qcc,qcG,qbt,qa7,qit,qcI] [2,28,21,21,6,122,12,82,7,16,6,7,9,14,110,6,50],_c [qiq,qay,qaa,qab,qad,qae,qbn,qa6,qbI,qam,qis,qcc,qb3,qbt,qa7,qbc,qit] [4,56,196,196,63,25,24,164,57,32,12,57,416,114,392,172,12],_c [qiq,qay,qaa,qab,qad,qa5,qae,qbn,qaf,qbG,qbI,qam,qis,qcc,qbu,qbD,qit] [4,56,24,24,6,16,23,24,56,2,55,32,12,55,164,55,12],_c [qiq,qay,qaa,qab,qad,qae,qbn,qal,qa6,qbI,qam,qix,qcc,qbt,qa7,qbc,qiu] [2,22,86,86,27,11,15,175,79,24,16,3,24,48,175,71,175],_c [qiq,qbl,qcn,qbn,qbG,qa6,qbI,qam,qck,qcc,qaq,qbt,qbD,qbc,qiy,qfu] [40,33,32,316,60,500,60,320,76,60,408,60,185,60,240,120],_c [qiq,qay,qbl,qa5,qae,qbn,qa6,qbI,qam,qcc,qbt,qbD,qbc,qiy,qbF,qfu] [4,56,35,24,25,24,164,57,32,57,114,98,172,24,196,12],_c [qaa,qbf,qbJ] [1,1,1],_c [qiq,qay,qaa,qab,qa5,qa6,qbI,qam,qck,qcc,qbh,qcG,qbt,qa7,qiy,qbR,qfu] [8,72,69,69,88,28,3,64,20,3,16,69,6,40,48,68,24],_c [qiq,qay,qaa,qab,qa5,qae,qbn,qa6,qbI,qam,qcc,qbh,qbt,qa7,qiy,qbT,qfu] [4,56,67,67,244,25,67,164,14,32,14,63,28,220,24,43,12],_c [qiq,qay,qaa,qab,qad,qae,qbn,qa6,qbI,qam,qcc,qb3,qbt,qa7,qbc,qiy,qfu] [4,56,196,196,63,25,24,164,57,32,57,416,114,392,172,24,12],_c [qiq,qay,qaa,qab,qad,qa5,qae,qbn,qaf,qbG,qbI,qam,qcc,qbu,qbD,qiy,qfu] [4,56,24,24,6,16,23,24,56,2,55,32,55,164,55,24,12],_c [qiq,qay,qaa,qab,qad,qae,qbn,qaf,qa6,qbI,qam,qir,qcc,qbu,qbD] [2,19,12,12,1,8,12,17,8,18,4,3,18,53,20],_c [qar,qbc] [1,1],_c [qiq,qay,qaa,qad,qae,qbn,qam,qck,qix,qbf,qbc,qbp] [30,172,324,45,42,304,240,79,45,324,20,149],_c [qiq,qay,qaa,qcn,qbn,qa6,qck,qix,qbm,qbf,qbD,qbc,qcl] [46,428,922,182,384,1232,39,69,368,922,308,356,114],_c [qiq,qay,qaa,qad,qbn,qbG,qag,qa6,qis,qaW,qbz,qbf,qb9,qbD,qit,qbv] [4,56,24,1,24,24,16,148,12,4,36,56,32,37,12,2],_c [qiq,qay,qaa,qad,qae,qbn,qal,qa6,qam,qix,qbz,qbf,qb9,qa7,qiu,qcl] [4,44,30,60,24,30,208,158,7,6,25,80,50,158,208,8],_c [qiq,qay,qaa,qad,qbn,qbG,qag,qa6,qaW,qbz,qbf,qb9,qbD,qiy,qbv,qfu] [4,56,24,1,24,24,16,148,4,36,56,32,37,24,2,12]]
private theorem _k18:FQ.YKv 22 _c18=true:=by decide +kernel
@[reducible] private noncomputable def _c19:List FQ.C:=[_c [qiq,qa5,qbn,qam,qck,qis,qbh,qaq,qbR,qcl,qiG,qiH] [4,24,10,32,11,24,10,34,25,10,1,12],_c [qiq,qay,qac,qaB,qa5,qa6,qam,qck,qir,qbh,qcG,qa7,qbR,qcl] [10,57,72,72,20,20,20,19,15,23,72,20,79,30],_c [qaf,qbu,qiG] [1,1,1],_c [qac,qaB,qae,qbn,qbh,qbT,qcl] [1,1,1,1,3,1,4],_c [qiq,qaa,qab,qbn,qal,qam,qck,qbh,qbc,qcl,qiG,qfu,qiI] [2,170,170,26,12,16,14,22,170,90,128,7,13],_c [qiq,qay,qaa,qac,qaB,qbn,qbG,qbI,qam,qix,qaG,qda,qbh,qb9,qa7,qcl,qiJ] [2,22,13,2,2,15,91,26,16,3,26,260,176,13,104,320,79],_c [qiq,qay,qac,qaB,qad,qae,qbn,qag,qal,qbI,qam,qix,qis,qaG,qb3,qb9,qa7] [2,26,13,13,30,12,13,81,4,27,16,1,4,27,112,27,108],_c [qiq,qay,qab,qac,qaB,qa5,qbn,qa6,qbI,qam,qix,qaG,qcd,qb9,qa7,qbD,qcI] [8,88,27,60,60,320,60,316,25,64,12,25,16,52,384,8,112],_c [qiq,qay,qaa,qbl,qa5,qbn,qag,qal,qa6,qbI,qam,qis,qaG,qbm,qce,qa7,qbA,qcI] [1,14,6,8,20,6,16,3,25,6,5,3,6,3,8,49,8,19],_c [qiq,qaM,qa5,qbn,qbG,qa6,qam,qis,qbz,qce,qaq,qa7,qbD,qbA,qit,qcI] [1,8,1,6,6,41,1,3,7,8,14,37,1,8,3,1],_c [qiq,qay,qaa,qbl,qa5,qbn,qag,qa6,qbI,qam,qis,qaG,qce,qbt,qa7,qbA,qit,qcI] [1,14,6,11,29,6,10,31,6,8,3,6,8,6,55,8,3,25],_c [qiq,qay,qaa,qa5,qae,qbn,qbI,qis,qaW,qaG,qbz,qce,qbu,qa7,qbD,qbA,qit,qcI] [2,28,12,2,12,12,12,6,15,12,31,28,82,40,2,28,6,2],_c [qiq,qay,qab,qac,qaB,qad,qae,qbn,qag,qal,qbI,qam,qis,qaG,qb9,qa7,qiu,qcI] [4,56,1,24,24,60,24,24,164,244,55,32,12,55,56,220,232,4],_c [qiq,qaM,qbn,qbG,qal,qa6,qam,qbz,qce,qaq,qa7,qbD,qbA,qiy,qcI,qfu] [1,8,6,6,1,41,1,7,8,14,37,1,8,5,1,2],_c [qiq,qay,qaa,qbl,qa5,qbn,qag,qal,qa6,qbI,qam,qaG,qce,qbt,qa7,qbA,qiy,qcI] [1,14,6,11,26,6,10,3,31,6,8,6,8,6,55,8,3,25],_c [qiq,qay,qaa,qae,qbn,qal,qbI,qaW,qaG,qbz,qce,qbu,qa7,qbD,qbA,qiy,qcI,qfu] [2,28,12,12,12,2,12,15,12,31,28,82,40,2,28,10,2,4],_c [qiq,qay,qaa,qac,qaB,qbl,qa5,qbn,qa6,qbI,qam,qix,qaG,qce,qb9,qa7,qbC,qcI] [8,88,5,55,55,24,224,60,316,25,64,12,25,32,52,416,16,112],_c [qiq,qaa,qad,qbn,qag,qa6,qbI,qam,qan,qix,qaG,qcd,qaq,qca,qa7,qbA,qcz] [4,82,2,30,70,88,30,32,9,6,30,37,44,52,208,30,96],_c [qiq,qaM,qaa,qad,qbn,qbG,qa6,qbI,qam,qck,qis,qaG,qce,qaq,qca,qa7,qbA,qit] [8,85,33,2,52,40,268,23,64,4,24,23,62,104,10,360,62,24],_c [qal,qda,qiu] [1,1,1],_c [qiq,qaa,qad,qbn,qbG,qa6,qbI,qir,qaG,qce,qaq,qa7,qbA,qiK,qbY,qiu,qcl,qfu] [15,18,61,90,44,293,18,46,18,28,72,493,28,64,17,77,77,47],_c [qiq,qaa,qcn,qbn,qag,qal,qa6,qis,qbm,qaq,qca,qa7,qbA,qiK,qcI,qcz] [3,80,52,18,80,9,43,9,61,42,80,117,26,37,5,52],_c [qiq,qaM,qbn,qbG,qal,qa6,qir,qis,qbz,qce,qaq,qa7,qbA,qiK,qiu,qiC] [4,32,18,16,16,150,2,8,25,34,50,152,34,1,8,6],_c [qiq,qaa,qad,qbn,qbG,qal,qa6,qam,qis,qbz,qaq,qca,qa7,qcI,qiD] [2,1,18,29,29,6,82,2,6,14,28,1,82,2,17],_c [qiq,qaM,qaa,qad,qbn,qa6,qbI,qam,qan,qck,qaG,qce,qaq,qca,qa7,qbA,qiy,qfu] [8,85,33,2,52,268,23,64,40,4,23,142,104,10,360,62,48,24],_c [qiq,qaa,qad,qbn,qag,qal,qa6,qbI,qam,qan,qis,qaG,qcd,qaq,qca,qa7,qbC,qcz] [8,160,10,48,72,24,256,46,64,23,24,46,50,112,48,440,33,224],_c [qiq,qaa,qac,qbl,qbn,qa6,qbI,qam,qck,qah,qir,qaG,qce,qaq,qca,qa7,qbC,qe8,qcz] [286,1347,868,21,2044,4020,215,572,328,217,429,215,648,2061,236,4880,448,434,496],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qbI,qam,qix,qaG,qcd,qbu,qca,qa7,qbD] [2,22,36,2,1,21,15,26,16,3,26,11,79,8,44,15],_c [qiq,qaM,qay,qaa,qad,qbn,qbG,qal,qbI,qam,qis,qaG,qce,qbu,qca,qa7,qbA,qcz] [12,94,168,170,15,72,76,36,165,96,36,165,97,492,5,660,99,4],_c [qiq,qay,qaa,qac,qad,qbn,qbG,qbI,qam,qah,qir,qaG,qce,qbu,qa7,qbC,qe8,qcz] [2,19,32,8,1,12,5,20,4,2,3,20,6,63,80,6,4,12],_c [qiq,qay,qaB,qad,qcn,qbn,qag,qa6,qan,qaD,qix,qbm,qa7,qbD,qiK,qiL,qcz] [8,88,132,4,32,60,43,240,43,33,12,88,48,60,24,66,172],_c [qiq,qaB,qcn,qbn,qag,qal,qan,qaD,qis,qbz,qcd,qaq,qa7,qbD,qiK,qda,qiL,qcz] [16,76,52,96,637,48,57,19,48,440,100,224,16,152,312,80,38,228],_c [qaM,qaa,qbl,qce,qca,qbA,qda] [1,1,1,1,1,1,4],_c [qiq,qaM,qaa,qbl,qbn,qag,qa6,qix,qbz,qce,qaq,qca,qa7,qbC,qda,qcz] [2,16,93,48,15,7,72,3,16,22,22,29,72,32,196,84],_c [qda,qb3] [1,1],_c [qiq,qbW,qaB,qcn,qbn,qag,qaD,qix,qir,qbz,qa7,qiK,qbY,qb3,qfu,qiM,qiL] [4,46,52,1,57,34,13,33,12,17,66,33,156,34,78,19,26],_c [qiq,qaa,qab,qad,qcn,qbn,qal,qa6,qis,qbz,qcd,qaq,qa7,qiK,qb3,qcz,qhb] [8,38,38,76,64,48,24,328,24,75,50,112,312,11,416,38,38],_c [qiq,qaM,qaa,qaB,qbl,qa5,qbn,qal,qa6,qbI,qaD,qis,qaG,qbz,qce,qaq,qa7,qbA,qiL,qhb] [4,253,29,96,92,12,24,12,140,29,24,12,29,32,180,56,156,130,48,100],_c [qiq,qaa,qbl,qbn,qa6,qix,qis,qbz,qce,qaq,qa7,qbC,qiK,qbY,qfu,qcz,qhb] [8,134,73,63,313,15,76,76,85,82,282,67,12,88,82,153,55],_c [qiq,qaM,qaB,qbn,qbG,qag,qa6,qan,qaD,qis,qbz,qaq,qa7,qbY,qfu,qiN,qiL,qha] [4,40,4,24,6,75,88,17,1,76,32,56,156,52,64,38,2,68],_c [qaa,qcn,qbt,qca] [1,1,1,1],_c [qiq,qay,qaa,qaB,qad,qbn,qbG,qbI,qan,qaD,qix,qaG,qbz,qbu,qa7,qbD,qiL,qcz,qcf] [8,88,8,28,4,60,44,72,1,7,12,72,64,309,48,60,14,4,64],_c [qiq,qay,qaa,qac,qaB,qad,qcn,qbn,qbG,qbI,qix,qaG,qbz,qbu,qa7,qcl,qcg] [2,22,19,10,10,46,14,15,26,18,3,18,16,79,72,60,1],_c [qiq,qay,qaa,qad,qcn,qbn,qbI,qan,qix,qaG,qbz,qcd,qbu,qa7,qbD,qiO,qcz] [6,66,54,3,17,45,54,11,9,54,48,33,224,36,45,13,44],_c [qiq,qbW,qay,qaa,qad,qbn,qbG,qal,qbI,qix,qis,qaG,qbz,qce,qbu,qa7,qbA,qcg] [2,7,33,20,2,13,12,4,19,1,4,19,16,16,81,76,16,1],_c [qiq,qay,qaa,qbl,qcn,qbn,qbI,qck,qix,qaG,qbz,qce,qbu,qa7,qbC,qcI,qcz] [38,382,534,116,155,303,252,18,57,252,304,244,1231,1008,141,168,76],_c [qaa,qac,qaB,qcn,qbu,qiP,qcg] [1,4,4,1,1,1,1],_c [qiq,qaM,qaa,qad,qcn,qbn,qa6,qbI,qam,qix,qaG,qcd,qaq,qca,qa7,qbD] [8,1,57,4,84,60,316,25,64,12,25,44,88,32,176,60],_c [qiq,qay,qaa,qab,qad,qbn,qa6,qbI,qam,qix,qaG,qcd,qcG,qca,qa7,qbD] [8,88,144,87,4,60,316,25,64,12,25,44,84,32,176,60],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qbI,qam,qix,qaG,qcd,qbu,qca,qa7,qbD] [2,22,36,2,1,21,15,26,16,3,26,11,79,8,44,15],_c [qa5,qa7,qbc,qbN,qaK] [1,1,1,1,1],_c [qiq,qay,qaa,qad,qcn,qbn,qa6,qbI,qam,qck,qix,qaG,qce,qa7,qbA,qbM,qaK] [78,758,267,14,505,635,2331,267,624,50,117,267,1068,3056,460,343,873],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qa6,qix,qbm,qce,qca,qa7,qbD,qiK,qbM] [8,88,150,131,4,90,60,316,12,69,19,19,48,60,5,38],_c [qiq,qaM,qaa,qad,qcn,qbn,qag,qa6,qix,qbz,qce,qaq,qa7,qbC,qbM,qaK] [4,23,30,2,40,30,5,153,6,32,44,44,144,15,9,19],_c [qiq,qay,qaa,qad,qbn,qag,qa6,qbI,qix,qaG,qbz,qce,qcG,qa7,qbD,qbC,qaK] [2,22,12,1,15,31,48,6,3,6,16,22,29,36,9,3,32],_c [qiq,qaM,qay,qaa,qad,qcn,qbn,qbI,qix,qaG,qbz,qce,qbu,qa7,qbD,qbC,qaK] [2,12,22,24,1,29,15,18,3,18,16,22,79,36,9,3,32],_c [qiq,qaa,qab,qae,qbn,qag,qal,qam,qan,qcP,qix,qca,qa7,qiQ,qbc,qfu] [2,47,3,2,26,68,52,16,24,7,14,44,96,48,14,22],_c [qar,qbc] [1,1],_c [qiq,qay,qaa,qad,qae,qbn,qal,qam,qck,qir,qbf,qcl,qiR] [2,15,17,8,1,17,8,12,5,1,17,10,4],_c [qiq,qay,qaa,qab,qbn,qaf,qbG,qag,qal,qa6,qam,qaE,qda,qbh,qa7,qaY,qiR] [4,56,24,24,24,97,25,72,152,92,32,32,8,38,92,32,12],_c [qiq,qay,qaa,qab,qcn,qbn,qbG,qal,qam,qbe,qaG,qda,qbh,qaY,qcl,qiR] [4,56,56,1,32,24,220,244,32,164,55,880,428,55,780,12],_c [qiq,qay,qaa,qab,qbn,qaf,qbG,qag,qal,qa6,qam,qaH,qda,qbh,qa7,qaY,qiR] [4,56,24,24,24,17,41,8,88,156,32,16,8,22,156,16,12],_c [qiq,qay,qaa,qab,qad,qae,qbn,qal,qa6,qbI,qam,qaE,qb3,qa7,qbc,qiR] [4,56,196,196,63,25,24,24,164,57,32,57,392,392,172,12],_c [qiq,qaa,qab,qad,qbn,qbG,qal,qa6,qbI,qam,qck,qir,qaG,qaq,qa7,qcl,qiR] [24,12,7,92,200,20,96,60,5,144,56,12,5,188,80,112,48],_c [qaa,qab,qbI,qaG,qb3,qbt,qa7,qbc] [4,3,1,1,4,4,4,4],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qbG,qbI,qam,qir,qaG,qb3,qbu,qa7,qcl] [2,19,22,2,35,10,12,19,20,4,3,20,4,61,80,44],_c [qiq,qay,qaa,qab,qae,qbn,qag,qal,qa6,qbI,qam,qcP,qaH,qb3,qbj,qa7,qiR] [2,28,41,41,12,12,28,12,54,14,16,29,14,110,12,110,6],_c [qiq,qay,qaa,qab,qbl,qa5,qbn,qaf,qag,qal,qa6,qam,qaE,qa7,qaY,qcI,qiR] [1,14,6,6,3,23,6,18,18,38,23,8,8,23,8,25,3],_c [qiq,qay,qaa,qab,qad,qcn,qbn,qag,qal,qa6,qam,qaG,qcd,qa7,qaY,qcI,qiR] [12,168,168,59,76,96,72,268,508,224,96,109,56,224,109,76,36],_c [qiq,qaM,qaa,qad,qbn,qbG,qal,qa6,qbI,qam,qis,qaG,qce,qaq,qa7,qbA,qcI,qiR] [2,23,7,2,12,12,10,82,7,16,2,7,16,28,110,16,2,4],_c [qiq,qaM,qaa,qcn,qbn,qal,qa6,qbI,qam,qck,qix,qaG,qce,qaq,qa7,qbC,qcI,qiR] [2,9,11,6,16,8,36,3,16,3,1,3,8,20,48,4,2,4],_c [qiq,qay,qaa,qab,qbl,qcn,qbn,qag,qal,qam,qaG,qbt,qaY,qcI,qiR] [4,56,56,1,12,32,24,164,244,32,55,56,55,100,12],_c [qiq,qaM,qay,qaa,qad,qcn,qbn,qbG,qal,qbI,qam,qis,qaG,qce,qbu,qa7,qbA,qiR] [4,30,56,55,7,1,24,25,20,55,32,4,55,31,164,220,31,8],_c [qiq,qaM,qay,qaa,qad,qcn,qbn,qbG,qal,qbI,qam,qir,qaG,qce,qbu,qa7,qbC,qiR] [2,13,25,39,3,14,12,4,8,25,12,1,25,14,75,100,7,4],_c [qiq,qay,qaa,qab,qbl,qa5,qae,qbn,qag,qal,qa6,qam,qaH,qa7,qaY,qcI,qiR] [1,14,6,6,6,27,6,6,14,34,27,8,7,27,7,29,3],_c [qiq,qaa,qab,qad,qcn,qbn,qal,qa6,qam,qck,qaq,qbD,qav,qiR] [4,12,12,3,2,34,24,20,32,10,36,5,6,12],_c [qiq,qay,qaa,qab,qae,qbn,qal,qa6,qam,qcG,qbD,qbc,qav,qiR] [4,56,289,289,25,24,24,252,32,57,63,32,88,12],_c [qaa,qab,qaf,qbu,qav] [2,2,1,1,1],_c [qiq,qay,qbl,qae,qbn,qal,qa6,qbI,qam,qaE,qbD,qbc,qaL,qiR] [12,168,56,75,72,72,296,171,96,171,245,320,196,36]]
private theorem _k19:FQ.YKv 22 _c19=true:=by decide +kernel
@[reducible] private noncomputable def _c20:List FQ.C:=[_c [qiq,qay,qaa,qad,qcn,qbn,qal,qa6,qbI,qam,qck,qaG,qcd,qa7,qbD,qaL,qiR] [52,724,240,103,410,314,312,1860,240,416,2,240,320,1280,385,242,156],_c [qiq,qay,qad,qcn,qbn,qal,qa6,qck,qbm,qbD,qbc,qaL,qiR] [60,732,89,318,414,360,1276,54,480,319,16,374,180],_c [qiq,qaM,qad,qbn,qbG,qal,qa6,qir,qbz,qce,qaq,qa7,qbA,qiK,qiR] [4,26,6,24,22,16,150,2,25,28,50,152,28,1,8],_c [qiq,qaM,qaa,qad,qcn,qbn,qag,qal,qa6,qck,qix,qbz,qce,qaq,qa7,qbC,qiR] [10,20,30,6,21,83,115,40,20,18,5,80,30,94,20,15,20],_c [qiq,qay,qaa,qbl,qa5,qcn,qae,qbn,qal,qbI,qaG,qbz,qbt,qbD,qbc,qaL,qiR] [12,168,403,214,192,171,75,72,72,403,403,96,1804,403,1144,492,36],_c [qiq,qay,qaa,qad,qae,qbn,qal,qbI,qix,qaG,qbz,qce,qbu,qa7,qbA,qiK,qiR] [2,26,13,3,12,13,8,13,1,13,28,27,81,76,27,12,4],_c [qiq,qay,qaa,qcn,qae,qbn,qal,qbI,qcP,qix,qaG,qbz,qce,qbu,qa7,qbC,qiK,qiR] [2,26,32,17,2,13,8,14,2,1,14,26,18,81,76,9,10,4],_c [qiq,qay,qad,qae,qbn,qal,qa6,qam,qan,qck,qce,qa7,qbD,qiQ,qaL,qiR] [68,856,347,70,456,1348,1840,544,470,48,470,1880,225,470,228,204],_c [qiq,qay,qad,qae,qbn,qag,qal,qa6,qbI,qam,qck,qaH,qbD,qaL,qiR] [52,544,58,330,404,470,312,80,235,416,92,235,255,202,156]]
private theorem _k20:FQ.YKv 22 _c20=true:=by decide +kernel
end
set_option maxRecDepth 9000
set_option maxHeartbeats 39850500 in
theorem K7e {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (I:0<=i)
  (p0:0<=b)
  (A:0<=i-b)
  (p:0<= -i+e)
  (Q:0<=1-e)
  (a0:0<=H)
  (D:0<=1-i-H)
  (d1:0<= -2*d+o)
  (q:0<=1+2*d-o)
  (b6:0<=g)
  (S:0<=a)
  (d4:0<= -a-2*d+3*o+i)
  (d5:0<=Z)
  (M:0<=1-Z)
  (w:0<=a-Z)
  (b7:0<=m)
  (e1:0<=2*o+4*g-m)
  (y:0<=k+2*i-m)
  (j8:0<=s)
  (f:0<=t)
  (z:0<=k+3*i+T)
  (b9:0<=1+4*R-e+C)
  (x:0<=1+4*T+C)
  (h:0<= -l+2*s-o)
  (a7:0<=2*a+2*i+4*R+m)
  (k7:0<=k+2*i)
  (f1:0<=1+2*d+i)
  (p1:0<=a+i+2*R+m)
  (c8:0<= -d+o-Z+i)
  (e4:0<=15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (F:0<=l+2*a-o-2*t+2*J)
  (c0:0<= -l-2*a+o+2*t-2*J)
  (N:0<= -k+2*a-4*H+2*W)
  (L:0<=k-2*a+4*H-2*W)
  (d8:0<=9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (e0:0<=17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c9:0<=9*k-12*s+2*a+4*d-2*Z+30*i+2*H)
  (c5:0<=10*k-2*l-7*s+3*a+5*d-3*o-2*Z+33*i-4*b+2*t+R+2*H+v)
  (r:0<=4-R-T+v)
  (b2:0<= -s\/0<=l-2*s+o)
  (c:0<=a+3*i-C\/0<=4*i-e+4*m-C\/0<=2*a+2*d-3*o+2*i+2*m-C)
  (i1:0<=a+3*i+2*m-C\/0<=4*i-e+4*m-C)
  (a6:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m)
  (a1:0<=2*a+2*i+4*R-m\/0<=a-o+i+2*R-2*g+m)
  (V:0<=2*o+4*g-3*m\/0<=a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
  (K:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o)
  (g0:0<= -b\/0<= -1+a\/0<= -1+k+2*i-m)
  (j:0<= -b\/0<= -m\/0<= -1+k+2*i-m)
  (b0:0<= -b\/0<= -a\/0<= -2+a\/0<=1+k\/0<=R)
  (a8:0<=a-i+e-m\/0<= -2-a+i-e+m)
  (n:0<= -s\/0<= -s-t-R\/0<= -s-T-g)
  (G:0<= -s\/0<= -4*s-4*t+C\/0<= -4*s+2*d-o-4*T)
  (B:0<=2*a+2*d-2*o+2*R+2*g\/0<=2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (e2:0<= -g\/0<=a+2*d-i+4*g+e-m)
  (c4:0<= -b\/0<=a-m\/0<=k+Z-m)
  (a5:0<=a-i+e-m\/0<=k-Z+i+e-m)
  (O:0<= -R-T+v\/0<= -4-R+T\/0<= -4+R-T)
  (f3:0<= -R+T\/0<= -4+R-T)
  (b4:0<=t-g\/0<= -4-t+g)
  (d2:0<= -4+2*R-W\/0<= -2*R+W)
  (u:0<= -8+2*T-v\/0<= -2*T+v)
  (a4:0<= -2-W\/0<=W)
  (g1:0<= -4-k-2*Z\/0<=k+2*Z)
  (h3:0<= -g\/0<= -1+g)
  (g2:0<= -1-J\/0<=J)
  (b5:0<= -1-d\/0<=d)
  (f4:0<= -o\/0<= -1+o)
  (d6:0<= -4-2*R-W\/0<=2*R+W)
  (g9:0<= -2+2*d-W\/0<= -2*d+W)
  (l9:0<= -2+2*J-W\/0<= -2*J+W)
  (g5:0<= -2*R+W\/0<= -4+2*R-W)
  (m0:0<=1-s\/0<= -2+s)
  (d7:0<= -a+Z\/0<= -2+a-Z)
  (d0:0<= -2-k\/0<=k)
  (a9:0<= -i\/0<= -1+i)
  (d3:0<= -b\/0<= -1+b)
  (c3:0<= -e\/0<= -1+e)
  (e3:0<= -k-2*Z\/0<= -4+k+2*Z)
  (b3:0<= -Z\/0<= -1+Z)
  (i6:0<=k-2*d\/0<= -2-k+2*d)
  (k8:0<= -k-2*a\/0<= -4+k+2*a)
  (f6:0<=k-2*Z\/0<= -4-k+2*Z)
  (i3:0<= -4-2*k+4*d-4*Z\/0<=2*k-4*d+4*Z)
  (i4:0<= -2*k-2*R+3*W\/0<= -4+2*k+2*R-3*W)
  (d9:0<= -d\/0<= -1+d)
  (e7:0<= -8+8*d\/0<= -8*d)
  (m1:0<= -1+d-2*J\/0<= -d+2*J)
  (m2:0<= -1-3*d+o\/0<=3*d-o)
  (m3:0<=1-T\/0<= -2+T)
  (k9:0<=8*J-4*W\/0<= -8-8*J+4*W)
  (j9:0<= -1-l-T\/0<=l+T)
  (p2:0<= -T\/0<= -1+T)
  (m4:0<= -k-2*T\/0<= -2+k+2*T)
  (E:0<= -4-2*R+J\/0<=2*R-J)
  (k0:0<= -2-k-2*b\/0<=k+2*b)
  (k1:0<= -1+s-2*T\/0<= -s+2*T)
  (g3:0<= -4-2*R-4*e+J\/0<=2*R+4*e-J)
  (m5:0<= -4*s-2*R+J\/0<= -4+4*s+2*R-J)
  (m6:0<= -4-4*s+J-W\/0<=4*s-J+W)
  (m7:0<= -4+2*k+4*d-3*J+W\/0<= -2*k-4*d+3*J-W)
  (m8:0<= -12-12*s+4*d-8*R-2*J\/0<=8+12*s-4*d+8*R+2*J)
  (b1:0<= -s\/0<= -1+s)
  (l0:0<=k-4*s+2*Z\/0<= -4-k+4*s-2*Z)
  (j2:0<= -2-2*s+2*J-W\/0<=2*s-2*J+W)
  (h7:0<= -s-o\/0<= -1+s+o)
  (k2:0<= -s+2*d-o\/0<= -1+s-2*d+o)
  (m9:0<= -s+o-J\/0<= -1+s-o+J)
  (h4:0<= -4+t-g\/0<= -t+g)
  (n0:0<= -1-l-s\/0<=l+s)
  (a2:0<= -H\/0<= -1+H)
  (f7:0<= -m\/0<= -1+m)
  (l1:0<= -2+d-Z\/0<=1-d+Z)
  (i7:0<= -4+2*k-4*d-8*R+2*J\/0<= -2*k+4*d+8*R-2*J)
  (b8:0<=2*R-W\/0<= -4-2*R+W)
  (f5:0<= -s+g\/0<= -1+s-g)
  (j1:0<= -b+g\/0<= -1+b-g)
  (n1:0<= -k\/0<= -2+k)
  (n2:0<= -l-2*d+o\/0<= -2+l+2*d-o)
  (g6:0<=4*R-2*W\/0<= -8-4*R+2*W)
  (k3:0<=2-k\/0<= -4+k)
  (j3:0<= -J\/0<= -1+J)
  (n3:0<= -4*s+R-T\/0<= -4+4*s-R+T)
  (c6:0<=2*T-v\/0<= -8-2*T+v)
  (n4:0<= -1-m-J\/0<=m+J)
  (e8:0<= -8-2*T+v\/0<=2*T-v)
  (l2:0<= -8*d-2*T-7*v\/0<= -8+8*d+2*T+7*v)
  (e5:0<= -8+4*R+2*W\/0<= -4*R-2*W)
  (n5:0<=4-4*d\/0<= -8+4*d)
  (h8:0<= -4*R+6*W\/0<= -8+4*R-6*W)
  (l3:0<= -8+8*l+8*d\/0<= -8*l-8*d)
  (e6:0<= -t\/0<= -1+t)
  (f9:0<= -4-5*t+g\/0<=5*t-g)
  (e9:0<= -3*t-g\/0<= -4+3*t+g)
  (h0:0<= -4+J-W\/0<= -J+W)
  (j4:0<= -3*J-W\/0<= -4+3*J+W)
  (i8:0<= -2-l-o-2*T\/0<=l+o+2*T)
  (k4:0<= -4-2*k-2*R+J\/0<=2*k+2*R-J)
  (f8:0<= -R\/0<= -1+R)
  (c1:0<= -1-R\/0<=R)
  (P:0<=2+a-i+e-m\/0<= -4-a+i-e+m)
  (l4:0<=4*d-2*o-W\/0<= -2-4*d+2*o+W)
  (j5:0<= -3*d+o\/0<= -1+3*d-o)
  (n6:0<= -5*d+2*o\/0<= -1+5*d-2*o)
  (h9:0<=4*d-4*o-4*R+2*J\/0<= -4-4*d+4*o+4*R-2*J)
  (l5:0<= -8+J+W\/0<=4-J-W)
  (h5:0<= -4-4*d-4*R+2*J\/0<=4*d+4*R-2*J)
  (i2:0<=2*R+v+2*W\/0<= -8-2*R-v-2*W)
  (g4:0<= -a\/0<= -1+a)
  (j6:0<= -W\/0<= -2+W)
  (i5:0<= -4*R\/0<= -4+4*R)
  (k5:0<= -1-o\/0<=o)
  (n7:0<= -2+2*o-W\/0<= -2*o+W)
  (c7:0<= -4+J+W\/0<= -J-W)
  (n8:0<= -8+4*s-4*d-8*R+2*J\/0<=4-4*s+4*d+8*R-2*J)
  (n9:0<= -k+2*d\/0<= -2+k-2*d)
  (o0:0<= -1-d-i\/0<=d+i)
  (h1:0<=J+W\/0<= -4-J-W)
  (i9:0<=1-R\/0<= -2+R)
  (a3:0<= -8+4*W\/0<= -4*W)
  (g8:0<= -2*k+2*W\/0<= -4+2*k-2*W)
  (g7:0<= -8*s+4*W\/0<= -8+8*s-4*W)
  (j7:0<= -1-H+g\/0<=H-g)
  (f0:0<=10+a-i+e-m\/0<= -12-a+i-e+m)
  (o1:0<= -t-e\/0<= -1+t+e)
  (c2:0<=4+a-i+e-m\/0<= -6-a+i-e+m)
  (k6:0<= -2-2*s+2*d\/0<=2*s-2*d)
  (h2:0<= -8-8*s-6*T-v\/0<=8*s+6*T+v)
  (o2:0<= -1-Z+g\/0<=Z-g)
  (o3:0<= -1-Z+i\/0<=Z-i)
  (o4:0<=4-4*s+4*d-2*J\/0<= -8+4*s-4*d+2*J)
  (o5:0<= -8-8*g+4*W\/0<=8*g-4*W)
  (o6:0<= -8-8*o+4*W\/0<=8*o-4*W)
  (l6:0<= -1-R-g\/0<=R+g)
  (o7:0<= -1-R-e\/0<=R+e)
  (l7:0<= -1+Z-e\/0<= -Z+e)
  (h6:0<=12+a-i+e-m\/0<= -14-a+i-e+m)
  (f2:0<= -2*R+J\/0<= -4+2*R-J)
  (l8:0<=4*d-2*W\/0<= -4-4*d+2*W)
  (U:0<=4-R+T\/0<= -12+R-T\/0<= -R-T+v)
  (i0:0<=14+a-i+e-m\/0<= -16-a+i-e+m)
  (j0:0<= -d+g\/0<= -1+d-g)
  (o8:0<= -d+Z\/0<= -1+d-Z)
  (o9:0<=2*R+J\/0<= -4-2*R-J) :
    0<=8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v:=by
 by_contra! hneg
 have hc:8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v<= -1:=by clear * - hneg;omega
 let _F := fun {cs} (h:FQ.YKv 22 cs=true) (idx:Nat) => @FQ.f22 k l s a d o Z i b t R H T v g e m C J W 0 0 cs h idx
 obtain a4|a4:=a4
 ·obtain b5|b5:=b5
  ·exact _F _k0 0 p Q a0 q d4 b7 y N a4 b5
  ·rcases u with u|u
   ·rcases G with G|G|G
    {obtain g2|g2:=g2;{obtain e3|e3:=e3;{obtain d0|d0:=d0;{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k0 1 hc q b7 y f h a7 F r b0 G u g2 b5 d0 e3};{exact _F _k0 2 p Q a0 b7 y N b0 a4};{rcases c with c|c|c;{obtain d2|d2:=d2;{exact _F _k0 3 hc A p Q a0 q b7 y f h N r b0 G d2 u e3};{exact _F _k0 4 p D b7 y b9 L c b0 d2 d0}};{exact _F _k0 5 hc A p Q b7 y f b9 h F r c b0 G u g2 b5 e3};{exact _F _k0 6 hc A p a0 D d4 b7 y f b9 h r c b0 G u b5 e3}};{exact _F _k0 7 b0 d0};{exact _F _k0 8 hc A a0 w b7 y f h F N r b0 G u a4 g2 b5 e3}};{exact _F _k0 9 hc A q b7 y f h a7 F r G u g2 b5 d0 e3}};{exact _F _k0 10 hc I A q M y f h a7 c8 F r G u g2 e3}};{obtain f6|f6:=f6;{exact _F _k0 11 hc A a0 q b7 y f h a7 N r G u a4 f6};{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k0 12 hc a0 q M b7 y f h a7 N r b0 G u a4 f6};{exact _F _k0 13 p Q a0 b7 y N b0 a4};{rcases c with c|c|c;{obtain d2|d2:=d2;{exact _F _k0 14 hc A p Q a0 q M b7 y f h N r b0 G d2 u};{exact _F _k0 15 p D M b7 y b9 L c b0 d2 f6}};{exact _F _k0 16 hc A p Q q M b7 y f b9 h r c b0 G u};{exact _F _k0 17 hc A p M b7 y b9 c8 c0 r c b0 G u g2 b5}};{exact _F _k0 18 M b0 f6};{exact _F _k0 19 hc A a0 q w b7 y f h N r b0 G u a4}}}}
    ·obtain d2|d2:=d2
     {rcases c with c|c|c;{rcases n with n|n|n;{exact _F _k0 20 hc A p Q a0 q M w b7 y f h N r n d2 u};{obtain m3|m3:=m3;{obtain m4|m4:=m4;{obtain k1|k1:=k1;{obtain b2|b2:=b2;{exact _F _k0 21 hc A p Q a0 q M b7 y f h N r b2 d2 u k1};{obtain m8|m8:=m8;{exact _F _k0 22 hc A p Q q M b7 y f b9 h F r c u k1 m8};{exact _F _k0 23 p Q q f c0 r b2 c n G u k1 m8}}};{exact _F _k0 24 hc A a0 D q M b7 y f h N r d2 u m4 k1}};{exact _F _k0 25 hc A a0 q M b7 y f h N r c G d2 u m3 m4}};{exact _F _k0 26 hc A p Q a0 q M b7 y f h N r c n G d2 m3}};{exact _F _k0 27 hc A p Q a0 q b6 M b7 y f z h N r n d2 u}};{exact _F _k0 28 hc A p Q a0 q M w b7 y f h N r c G d2 u};{exact _F _k0 29 hc A p Q a0 q M b7 y f b9 N c5 r c G d2 u}}
     ·obtain b1|b1:=b1
      {obtain g2|g2:=g2;{rcases E with E|E;{rcases c with c|c|c;{exact _F _k0 30 hc A p D q M b7 y f b9 h L r c d2 u g2 E b1};{exact _F _k0 31 hc A p Q q M y f b9 h a7 r c u g2 E b1};{exact _F _k0 32 hc A p Q d4 y b9 c8 c0 r c u g2 b5 E b1}};{exact _F _k0 33 hc A b7 y f h c8 F r d2 u a4 b5 E b1}};{obtain f6|f6:=f6;{exact _F _k0 34 hc A a0 q b7 y f h a7 N r u a4 f6 b1};{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k0 35 hc a0 q M b7 y f h p1 N r b0 u a4 f6 b1};{exact _F _k0 36 p Q w b7 y b0 f6};{rcases c with c|c|c;{exact _F _k0 37 p D M b7 y b9 L c b0 d2 f6};{exact _F _k0 38 hc A p D q M y f b9 h L r c b0 d2 u a4 b1};{exact _F _k0 39 hc A p M b7 y b9 c8 c0 r c b0 u g2 b5 b1}};{exact _F _k0 40 M b0 f6};{exact _F _k0 41 b0 d2 a4}}}}
      ·obtain b2|b2:=b2
       ·exact _F _k0 42 b2 b1
       ·obtain a6|a6:=a6
        ·obtain d3|d3:=d3
         {rcases E with E|E;{rcases n with n|n|n;{exact _F _k0 43 n b1};{rcases c with c|c|c;{obtain b3|b3:=b3;{exact _F _k0 44 hc p a0 q b7 y f b9 h N r c G u a4 d3 b3 b1};{obtain e3|e3:=e3;{rcases K with K|K|K;{exact _F _k0 45 p k7 K e3 b3};{exact _F _k0 46 hc p w b7 y f b9 h r c K.2 G u d3 e3 b3};{obtain i7|i7:=i7;{exact _F _k0 47 hc p Q q b9 c0 r b2 c n u d3 e3 b3 b1 i7};{exact _F _k0 48 D b7 y f h F L K.2 n d2 e3 b3 b1 i7}}};{exact _F _k0 49 hc I p a0 q M f b9 h N r c G u a4 d3 e3}}};{exact _F _k0 50 hc I p a0 q M y f b9 h a7 N r c G u a4 d3};{exact _F _k0 51 hc p d1 d4 y b9 a7 c8 c0 r b2 c a6 G u d3 E b1}};{exact _F _k0 52 hc q b6 M y f z h a7 r n u d3 b1}};{exact _F _k0 53 hc I D q d4 M f h F c5 r a6 u d3 E b1}}
         {obtain f4|f4:=f4;{exact _F _k0 54 hc p Q a0 d4 d5 y h a7 N e0 r u a4 b5 f4 d3 b1};{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k0 55 b0 d3};{exact _F _k0 56 p Q a0 b7 y N b0 a4};{obtain k8|k8:=k8;{exact _F _k0 57 p Q b7 y b0 k8};{rcases c with c|c|c;{exact _F _k0 58 hc A p D q M f b9 h L r c G d2 u d3 k8};{rcases j with j|j|j;{exact _F _k0 59 j d3};{exact _F _k0 60 p Q f c j G b1};{exact _F _k0 61 hc A p Q q M f h a7 r c j G u k8}};{rcases j with j|j|j;{exact _F _k0 62 j d3};{exact _F _k0 63 hc A p D d1 d4 M f b9 L r c a6 j G d2 u f4 d3};{exact _F _k0 64 hc A p D d1 d4 M f b9 h L r c a6 j G d2 u f4}}}};{obtain f6|f6:=f6;{rcases n with n|n|n;{exact _F _k0 65 n b1};{obtain a1|a1:=a1;{rcases c with c|c|c;{exact _F _k0 66 hc A p a0 q d5 f b9 h N r c G u a4 d3 f6};{exact _F _k0 67 hc A p q d5 y f h r c a1 n G u d3 f6};{exact _F _k0 68 hc A p d5 y f b9 r b2 c a6 a1 G u b5 d3 f6}};{exact _F _k0 69 hc A b6 d5 y f r b2 a6 a1 n u b5 d3 f6}};{exact _F _k0 70 hc A p Q q b6 d5 y f z h a7 r n u f6}};{exact _F _k0 71 M b0 f6}};{exact _F _k0 72 b0 d2 a4}}}
        {obtain g1|g1:=g1;{exact _F _k0 73 p Q d5 b7 y g1};{rcases B with B|B;{rcases j with j|j|j;{exact _F _k0 74 hc q b6 M y f a7 N c5 r b2 a6 j B u a4 b5 b1};{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k0 75 hc b6 M y f a7 r b2 a6 j b0 B u b5 b1};{exact _F _k0 76 a0 w N b0 a4 g1};{rcases c with c|c|c;{exact _F _k0 77 hc A p D b6 M f b9 L r b2 c a6 j b0 B d2 u b5 b1};{exact _F _k0 78 hc A p D b6 M f b9 L r b2 c a6 j b0 B d2 u b5 b1};{exact _F _k0 79 hc A p D b6 d4 M f b9 L r b2 c a6 j b0 d2 u b5 b1}};{exact _F _k1 0 hc A b6 M f a7 r b2 a6 j b0 B u b5 b1};{exact _F _k1 1 b0 d2 a4}};{exact _F _k1 2 hc A p Q b6 M f a7 r b2 a6 j B u b5 b1}};{rcases j with j|j|j;{exact _F _k1 3 hc p a0 M y f a7 k7 N r b2 a6 j B u a4 b1};{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k1 4 hc p a0 M b7 y f a7 N r b2 a6 b0 B u a4 b1};{exact _F _k1 5 a0 w N b0 a4 g1};{rcases c with c|c|c;{exact _F _k1 6 hc A p D b6 M f b9 L r b2 c a6 j b0 B d2 u b1};{exact _F _k1 7 hc A p D q M f b9 h L r c j b0 G d2 u b1};{exact _F _k1 8 hc A p D b6 d4 M f b9 L r b2 c a6 j b0 d2 u b5 b1}};{exact _F _k1 9 hc A p a0 b6 M f a7 N r b2 a6 j b0 B u a4 b1};{exact _F _k1 10 b0 d2 a4}};{exact _F _k1 11 hc A p Q a0 M b7 f a7 N r b2 a6 j B u a4 b1}}}}
    ·exact _F _k1 12 hc A p Q q M b7 y f z h a7 r G u
   ·obtain a9|a9:=a9
    {obtain b1|b1:=b1;{exact _F _k1 13 hc A a0 q M b7 y f z h a7 N u a4 a9 b1};{obtain b2|b2:=b2;{exact _F _k1 14 b2 b1};{rcases G with G|G|G;{exact _F _k1 15 G b1};{rcases c with c|c|c;{exact _F _k1 16 hc A p q M b7 y f z b9 h c G u a9 b1};{obtain a1|a1:=a1;{exact _F _k1 17 hc A p a0 q M y f z h N c a1 G u a4 a9};{rcases B with B|B;{exact _F _k1 18 hc A a0 q M e1 y f z N c5 r b2 a1 B u a4 a9};{exact _F _k1 19 hc A p a0 q M y f z h N d8 r c a1 G B u a4 a9}}};{exact _F _k1 20 hc A p M y f z b9 x a7 N c5 b2 c u a4 b5 a9 b1}};{obtain a1|a1:=a1;{exact _F _k1 21 hc A a0 q M b7 f z h N r a1 G u a4 a9};{rcases B with B|B;{exact _F _k1 22 hc A a0 q M e1 y f z N c5 r b2 a1 B u a4 a9};{exact _F _k1 23 hc A p a0 q M y f z h N c5 r a1 G B u a4 a9}}}}}}
    ·obtain b1|b1:=b1
     {obtain b0|b0|b0|b0|b0:=b0;{exact _F _k1 24 hc a0 q w b7 y f z h a7 N b0 u a4 a9 b1};{exact _F _k1 25 p Q a0 b7 y N b0 a4};{rcases c with c|c|c;{exact _F _k1 26 hc A p Q q M b7 y f z b9 h c b0 u b1};{exact _F _k1 27 hc A p Q q M b7 y f b9 x h c b0 u b1};{exact _F _k1 28 hc A p Q M b7 y f z b9 x h c b0 u b5 b1}};{exact _F _k1 29 hc A a0 q M y f z h a7 N b0 u a4 a9 b1};{rcases O with O|O|O;{exact _F _k1 30 hc A p Q a0 q M b7 y f z h N b0 O a4 b1};{exact _F _k1 31 hc A p Q a0 q M b7 y f h N b0 O u a4 b1};{exact _F _k1 32 hc A p Q a0 q M b7 y f z h N O u a4 b1}}}
     ·obtain b2|b2:=b2
      ·exact _F _k1 33 b2 b1
      ·obtain g1|g1:=g1
       ·exact _F _k1 34 p Q d5 b7 y g1
       ·obtain f4|f4:=f4
        ·exact _F _k1 35 hc p Q a0 d4 z N e0 c5 b2 u a4 g1 b5 f4 b1
        ·obtain f7|f7:=f7
         ·rcases K with K|K|K
          ·exact _F _k1 36 p K a9
          ·obtain e7|e7:=e7
           ·obtain b8|b8:=b8
            ·rcases n with n|n|n
             ·exact _F _k1 37 n b1
             {obtain d3|d3:=d3;{exact _F _k1 38 hc M b7 y f z h a7 K.2 n u a9 d3};{obtain f3|f3:=f3;{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k1 39 b0 d3};{exact _F _k1 40 a0 w N b0 a4 g1};{rcases c with c|c|c;{obtain g5|g5:=g5;{exact _F _k1 41 hc A p D M f b9 h L c K.2 b0 n f3 u g5 a9};{exact _F _k1 42 hc A p Q a0 M b7 y f z h N K.2 n u g5}};{exact _F _k1 43 p Q f b9 c n b1 f7};{exact _F _k1 44 hc A p Q d1 M y f z b9 h c n u e7}};{rcases c with c|c|c;{exact _F _k1 45 hc A p a0 M f b9 h N c K.2 b0 n f3 u a9 b8};{exact _F _k1 46 hc A p a0 M f b9 x h N c K.2 b0 n u a4 a9 f7};{exact _F _k1 47 hc A p d1 M f z b9 h c b0 n u a9 e7 f7}};{exact _F _k1 48 f b0 n b1}};{exact _F _k1 49 hc A p Q a0 M f z h N r K.2 n f3 a4 b8}}}
             {obtain n3|n3:=n3;{exact _F _k1 50 hc A p Q w b7 y f z h K.2 u g1 b1 n3};{obtain d3|d3:=d3;{exact _F _k1 51 hc p Q a0 b6 M f z h N K.2 n u a4 d3 b8};{obtain d7|d7:=d7;{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k1 52 b0 d3};{exact _F _k1 53 a0 w N b0 a4 g1};{exact _F _k1 54 M b0 d7};{exact _F _k1 55 a0 M N b0 a4 d7};{exact _F _k1 56 p Q a0 b6 M z N b0 n a4 d7 n3}};{rcases c with c|c|c;{obtain g5|g5:=g5;{exact _F _k1 57 hc A p D b6 f b9 x h L c K.2 n u g1 g5 d7 a9};{exact _F _k1 58 hc A p Q a0 b6 f z x h N c K.2 n u g1 g5 d7}};{exact _F _k1 59 hc A p Q b6 f z b9 x h c K.2 n u g1 d7 f7};{exact _F _k1 60 hc A p Q d1 b6 f z b9 x h c n u d7 e7 f7}}}}}
            {rcases c with c|c|c;{rcases n with n|n|n;{exact _F _k1 61 n b1};{exact _F _k1 62 hc A p D M f b9 x h L c K.2 n u a4 a9 b8};{exact _F _k1 63 hc A D b6 M f x h a7 L c K.2 n u a4 a9 f7 b8}};{exact _F _k1 64 p Q b9 c a4 f7 b8};{exact _F _k1 65 hc A p D d1 d4 M f b9 x h L e0 c u a9 e7 f7 b8}}
           ·exact _F _k1 66 K.2 f4 e7
          ·obtain f3|f3:=f3
           ·obtain j9|j9:=j9
            {obtain e7|e7:=e7;{rcases n with n|n|n;{exact _F _k1 67 n b1};{rcases c with c|c|c;{obtain e6|e6:=e6;{obtain b8|b8:=b8;{obtain k0|k0:=k0;{obtain m0|m0:=m0;{obtain g5|g5:=g5;{obtain i7|i7:=i7;{exact _F _k1 68 p0 p Q q b9 c0 b2 c k0 b1 i7 e6};{exact _F _k1 69 D b7 y f h F L K.2 n g5 a9 b1 i7}};{exact _F _k1 70 hc p Q a0 q M b7 y f h N n f3 u g5 m0 k0}};{exact _F _k1 71 hc p Q q M b7 y f z b9 h c n u m0 k0}};{obtain d0|d0:=d0;{obtain b0|b0|b0|b0|b0:=b0;{exact _F _k1 72 b0 d0 k0};{exact _F _k1 73 w b0 g1 d0};{obtain g5|g5:=g5;{exact _F _k1 74 p D b9 L c b0 g5 d0 a9};{exact _F _k1 75 hc A p Q a0 q M b7 y f z h N n u g5}};{exact _F _k1 76 b0 d0};{exact _F _k1 77 f b0 n b1}};{exact _F _k1 78 hc A p a0 q M f b9 x h N c n u d0 a9 b8}}};{exact _F _k1 79 hc A p D q M f b9 x h a7 L c n u a9 f7 b8}};{exact _F _k2 0 hc A p Q q M b7 y z b9 h c n u b1 e6}};{exact _F _k2 1 p Q f b9 c n b1 f7};{exact _F _k2 2 hc A p Q M y f z b9 h c K.2 n u e7}};{exact _F _k2 3 hc A p Q q M f z h a7 K.1 n f3 u b1 f7}};{exact _F _k2 4 hc A p Q q M f z a7 b2 f3 u e7 j9 b1 f7}}
            {rcases E with E|E;{rcases n with n|n|n;{exact _F _k2 5 n b1};{exact _F _k2 6 hc A p Q D q y h a7 c0 N e0 n u a4 g1 j9 E f7};{exact _F _k2 7 hc A p Q M z h a7 c0 K.1 n f3 u b5 f4 j9 E f7}};{obtain h0|h0:=h0;{exact _F _k2 8 hc A p Q a0 q b7 y h c0 N e0 f3 u a4 g1 j9 E h0};{obtain a6|a6:=a6;{obtain d0|d0:=d0;{exact _F _k2 9 hc p Q D d4 f z h F L e0 u g1 f4 d0 h0};{exact _F _k2 10 hc A D q M f F L b2 a6 f3 u a4 d0 a9 E h0}};{exact _F _k2 11 p Q b2 a6 K.1 b1 f7}}}}
           {rcases n with n|n|n;{exact _F _k2 12 n b1};{exact _F _k2 13 hc A p Q a0 q M f z h a7 N n f3 u a4 f7};{rcases c with c|c|c;{exact _F _k2 14 hc A p Q q M f z x h c K.1 n f3 u b1};{exact _F _k2 15 p Q x c K.1 n b1 f7};{exact _F _k2 16 hc A p Q M f z x h c K.1 n f3 u f4 b1 f7}}}
         ·obtain d0|d0:=d0
          ·exact _F _k2 17 p Q y d0 f7
          ·rcases j with j|j|j
           {obtain f3|f3:=f3;{rcases n with n|n|n;{exact _F _k2 18 n b1};{exact _F _k2 19 hc q M y f z h a7 j n u d0 a9};{exact _F _k2 20 hc q b6 M y f z h a7 j n f3 u d0 a9}};{rcases n with n|n|n;{exact _F _k2 21 n b1};{exact _F _k2 22 hc p Q a0 q M y f z h a7 N r j n f3 a4};{rcases c with c|c|c;{exact _F _k2 23 hc a0 q b6 M f x h N c j n f3 u a4 d0 a9};{obtain a8|a8:=a8;{exact _F _k2 24 hc Q q b6 M f z x h c j a8 n f3 u a9};{rcases B with B|B;{obtain a5|a5:=a5;{exact _F _k2 25 a8 a5};{exact _F _k2 26 hc Q a0 q f z x h a7 N c5 r c j n B a5 u a4}};{exact _F _k2 27 hc p Q a0 q M y f z h N r j a8 n B f3 a4}}};{exact _F _k2 28 hc a0 d4 M y f x N c5 r b2 c j f3 a4 f4 d0 a9}}}}
           ·exact _F _k2 29 j f7
           {obtain i1|i1:=i1;{rcases G with G|G|G;{exact _F _k2 30 G b1};{exact _F _k2 31 hc A p Q a0 q M f x h a7 N i1 j G u a4 d0};{exact _F _k2 32 hc A p Q a0 q M f x h a7 N i1 j G u a4 d0}};{rcases n with n|n|n;{exact _F _k2 33 n b1};{exact _F _k2 34 hc A p Q q M f x h a7 i1 j n u d0};{rcases B with B|B;{rcases O with O|O|O;{exact _F _k2 35 hc A p Q b6 M f x h i1 j n B O f4};{exact _F _k2 36 hc A p Q q b6 M f b9 h a7 i1 j n O u b1};{rcases V with V|V;{exact _F _k2 37 hc A p Q a0 q b6 M f x h N i1 V j n B O u a4};{rcases P with P|P;{exact _F _k2 38 hc A p a0 D q M f x h i1 V.2 j n B O u P};{exact _F _k2 39 hc A p Q a0 q M e1 f x h a7 N r i1 j n B a4 P}}}};{exact _F _k2 40 hc A p Q a0 q b6 M f x h N i1 j n B u a4}}}}
 ·rcases u with u|u
  ·obtain g3|g3:=g3
   ·obtain m2|m2:=m2
    ·exact _F _k2 41 hc I A p D q M w b7 y a7 c0 c9 r u m2 g3
    ·obtain d9|d9:=d9
     ·exact _F _k2 42 hc A p w b7 y a7 c8 e4 c0 r u d9 m2 g3
     ·rcases G with G|G|G
      {obtain m9|m9:=m9;{obtain l4|l4:=l4;{obtain a2|a2:=a2;{exact _F _k2 43 hc I A S w y f h a7 L r G u a4 a2 l4};{exact _F _k2 44 hc A D M b7 y f h a7 N r G u a2 l4}};{obtain h9|h9:=h9;{obtain b8|b8:=b8;{exact _F _k2 45 j8 a4 m9 b8 l4 h9};{exact _F _k2 46 hc I A D M w y a7 c0 L r G u b8 h9}};{exact _F _k2 47 hc I A q M w b7 y f h F r G u h9}}};{exact _F _k2 48 hc A D q d5 w b7 y a7 c0 L r G u a4 m9}}
      {rcases c with c|c|c;{obtain k2|k2:=k2;{obtain c1|c1:=c1;{exact _F _k2 49 hc A p D d1 M b7 y f b9 h L r c u a4 k2 c1};{exact _F _k2 50 hc A d1 S w b7 y f h r c G u k2 c1}};{obtain h5|h5:=h5;{obtain c1|c1:=c1;{exact _F _k2 51 hc A p D q M b7 y f b9 c0 L r c G u a4 c1 h5};{exact _F _k2 52 hc A D q S w b7 y f c0 L r c G u a4 c1 h5}};{obtain b1|b1:=b1;{exact _F _k2 53 hc I A M w b7 y f h F r u b1 k2 h5};{exact _F _k2 54 hc A D M w f h F L r c G u a4 b1 k2 h5}}}};{obtain n5|n5:=n5;{exact _F _k2 55 hc I A p q w y f b9 a7 c0 r c G u g3 n5};{obtain d6|d6:=d6;{obtain a1|a1:=a1;{exact _F _k2 56 hc I A p D q M f b9 h L r c a1 G u a4 d6};{exact _F _k2 57 hc I A p D b6 M y a7 c8 c0 N e0 r c a1 G u d6 g3 n5}};{obtain h9|h9:=h9;{obtain g0|g0|g0:=g0;{exact _F _k2 58 hc I p w y f b9 a7 c0 r c g0 G u h9};{exact _F _k2 59 hc I A p D w y f b9 c0 L r c g0 G u d6 h9};{exact _F _k2 60 hc A p D S w f b9 a7 c0 L r c g0 G u d6 h9}};{rcases n with n|n|n;{exact _F _k2 61 hc I A q M w b7 y f h F r n u h9};{exact _F _k2 62 hc A p D q M b7 y f h F L r c n G u d6 h9};{exact _F _k2 63 hc I A D q b6 w y j8 f h a7 L r n u d6}}}}};{exact _F _k2 64 hc I A p b7 y f b9 a7 c8 e4 c0 r c G u d9 g3}}
      ·exact _F _k2 65 hc I A D d1 M y j8 f h a7 L r G u a4
   ·obtain d0|d0:=d0
    ·exact _F _k2 66 D d5 w b7 y L a4 d0
    ·obtain a9|a9:=a9
     {rcases E with E|E;{rcases K with K|K|K;{exact _F _k2 67 K E g3};{rcases n with n|n|n;{rcases c with c|c|c;{exact _F _k2 68 hc A S w b7 y f b9 h r c K.2 n u a9 E g3};{exact _F _k2 69 hc A S w b7 y f b9 h r c K.2 n u a9 E g3};{exact _F _k2 70 hc A w b7 y b9 a7 c8 c0 r c K.2 n u a9 E g3}};{rcases c with c|c|c;{obtain b1|b1:=b1;{exact _F _k2 71 hc A w b7 y f b9 h a7 r c K.2 u a9 E g3 b1};{exact _F _k2 72 hc A D M f b9 h L r c K.2 n u a4 a9 E g3 b1}};{exact _F _k2 73 hc A M w y f b9 h a7 r c K.2 n u a9 E g3};{exact _F _k2 74 hc A w y b9 p1 c8 e4 c0 r c K.2 u a9 E g3}};{exact _F _k2 75 hc I A D b6 M y j8 f h a7 L r K.2 n u a4}};{obtain j5|j5:=j5;{obtain l0|l0:=l0;{rcases c with c|c|c;{exact _F _k2 76 hc A q M w b7 y b9 c0 r c u a9 E g3 l0 j5};{exact _F _k2 77 hc A q w y b9 a7 c0 r c u a9 E g3 l0 j5};{exact _F _k2 78 hc A q w b7 y b9 a7 c8 e4 c0 r c u a9 E g3}};{exact _F _k2 79 hc A D q d5 y a7 c0 L c9 r u a4 a9 E l0 j5}};{rcases n with n|n|n;{exact _F _k3 0 hc I A Q M w b7 y f h F r K.2 n u g3 j5};{obtain b8|b8:=b8;{exact _F _k3 1 hc I A Q w f h F r K.2 n u a4 d0 g3 b8 j5};{exact _F _k3 2 hc I A D q M y f h a7 L r n u a4 b8}};{exact _F _k3 3 hc I A D q M y j8 f h a7 L r K.1 n u a4}}}};{obtain b8|b8:=b8;{exact _F _k3 4 hc A q j8 f h F N d8 c5 r u a4 d0 a9 E b8};{exact _F _k3 5 hc A D q y f h a7 c8 F L c5 r u a9 E b8}}}
     {rcases n with n|n|n;{exact _F _k3 6 hc A D q w y f h a7 L r n u a4 d0 a9};{exact _F _k3 7 hc A D q w y f h a7 L r n u a4 d0 a9};{exact _F _k3 8 hc A D q b6 w y f h a7 L r n u a4 d0 a9}}
  ·rcases E with E|E
   ·obtain f5|f5:=f5
    {obtain b1|b1:=b1;{obtain h5|h5:=h5;{obtain g0|g0|g0:=g0;{exact _F _k3 9 hc I q d5 w b7 y z a7 c0 g0 u b1 h5};{exact _F _k3 10 hc A D q w b7 y z a7 c0 L g0 u a4 b1 h5};{exact _F _k3 11 hc A D q d5 w b7 z a7 c0 L g0 u a4 b1 h5}};{rcases O with O|O|O;{exact _F _k3 12 hc A w b7 y f z h F O b1 h5};{exact _F _k3 13 hc I A M w b7 y f h a7 F O u b1 h5};{exact _F _k3 14 hc A D q d5 w b7 y f z h L O u a4 b1}}};{obtain b2|b2:=b2;{exact _F _k3 15 b2 b1};{obtain a1|a1:=a1;{rcases n with n|n|n;{exact _F _k3 16 n b1};{rcases c with c|c|c;{exact _F _k3 17 hc A p D q M f z b9 x h L c n u a4 b1};{exact _F _k3 18 hc A p D q M y f z b9 h L c a1 n u a4 b1};{exact _F _k3 19 hc A p D d1 w y b9 x c8 c0 L b2 c a1 n u a4 E b1}};{rcases c with c|c|c;{exact _F _k3 20 hc A D q S w f x h a7 L c a1 n u a4 b1 f5};{rcases j with j|j|j;{exact _F _k3 21 hc I q S w f z h a7 a1 j n u b1 f5};{exact _F _k3 22 hc A p D q S w f x h L c a1 j n u a4 b1 f5};{exact _F _k3 23 hc A p D q S w f x h L c a1 j n u a4 b1 f5}};{exact _F _k3 24 hc A D S w y z x e4 c0 L c a1 n u a4 E b1 f5}}};{exact _F _k3 25 hc A D q d5 w y z f1 c0 L a1 u a4 E b1 f5}}}}
    ·obtain b2|b2:=b2
     ·exact _F _k3 26 b6 b2 f5
     ·rcases n with n|n|n
      ·exact _F _k3 27 b6 n f5
      {rcases O with O|O|O;{obtain a1|a1:=a1;{rcases c with c|c|c;{exact _F _k3 28 hc A p D q b6 M f z b9 h L c n O u a4 f5};{exact _F _k3 29 hc A p D q b6 M y f z b9 h L c a1 n u a4 f5};{exact _F _k3 30 hc A p D d1 b6 M w y b9 x c0 L b2 c a1 n O a4 E f5}};{exact _F _k3 31 hc A p Q D q b6 w y z a7 c0 L b2 a1 n O a4 E}};{exact _F _k3 32 hc I A D q M y f h a7 k7 L n O u a4};{exact _F _k3 33 hc A a0 D q M w y f z h a7 n O u}}
      ·rcases c with c|c|c
       ·exact _F _k3 34 hc A p D q b6 S w f b9 x h L c n u a4 f5
       ·rcases O with O|O|O
        {rcases j with j|j|j;{obtain a1|a1:=a1;{rcases G with G|G|G;{exact _F _k3 35 b6 G f5};{obtain a8|a8:=a8;{obtain c1|c1:=c1;{exact _F _k3 36 hc p D q b6 M y f z h L c a1 j G O a4 f5 c1};{exact _F _k3 37 hc I q b6 w y f z h c j a8 G O f5 c1}};{exact _F _k3 38 hc I p q S w y f z h c a1 j a8 G O}};{exact _F _k3 39 hc p D q b6 S w f z x h L c a1 j G O a4 f5}};{exact _F _k3 40 hc I D q b6 S w y f z h a7 c0 e0 a1 j O E}};{exact _F _k3 41 hc A p D q b6 S w f x h a7 L c j n O a4 f5};{rcases B with B|B;{exact _F _k3 42 hc A p D w x a7 c8 c0 L c j n B O a4 E f5};{exact _F _k3 43 hc A p Q D q S w f x h a7 L c j n B O a4}}}
        ·exact _F _k3 44 hc A p D q b6 w y j8 f b9 h a7 L c n O u a4
        ·rcases j with j|j|j
         ·obtain a5|a5:=a5
          ·exact _F _k3 45 hc I Q q b6 M y f x h c j n a5 O u
          ·obtain a8|a8:=a8
           ·exact _F _k3 46 hc I Q q b6 y f x h c j a8 n a5 O u
           ·obtain h8|h8:=h8
            ·obtain d2|d2:=d2
             ·exact _F _k3 47 hc I q b6 S w f z h r j n d2 h8
             ·obtain a3|a3:=a3
              ·rcases G with G|G|G
               ·exact _F _k3 48 b6 G f5
               {rcases P with P|P;{obtain g7|g7:=g7;{exact _F _k3 49 hc I D q S w f z h L j O d2 u g7};{obtain a2|a2:=a2;{exact _F _k3 50 hc I Q q S w f x h L c j G O u a2 P a3};{obtain e9|e9:=e9;{obtain i9|i9:=i9;{obtain a1|a1:=a1;{obtain g6|g6:=g6;{exact _F _k3 51 hc D q d5 y f z h N r c j a8 G a5 a2 g6 i9};{exact _F _k3 52 hc I p D q w f x h L r c a1 j G O g6 g7}};{exact _F _k3 53 hc I Q q b6 M y z c0 b2 a1 j O u E e9 P}};{exact _F _k3 54 hc I Q D q w f x h L r c j G d2 P i9 g7}};{exact _F _k3 55 hc I Q q M z h c j n G O u e9 P}}}};{rcases B with B|B;{exact _F _k3 56 hc I S w y x a7 c0 r c j n B a5 u E};{obtain a1|a1:=a1;{obtain c6|c6:=c6;{exact _F _k3 57 hc I p q S y f h r a1 j n B a5 c6 P};{exact _F _k3 58 hc I p q S w f z h r c a1 j n G B c6}};{exact _F _k3 59 hc I p S y x c0 r b2 c a1 j G B a5 E P}}}}
               {obtain g7|g7:=g7;{exact _F _k3 60 hc I D q S w f z h L j a8 a5 O u g7};{obtain a2|a2:=a2;{rcases P with P|P;{exact _F _k3 61 hc I Q q S w f x h L c j G O u a2 P a3};{rcases B with B|B;{exact _F _k3 62 hc I M w y z a7 c0 r j n B u E};{obtain c6|c6:=c6;{obtain a1|a1:=a1;{exact _F _k3 63 hc I p q S d5 f h r a1 j G a5 c6 P};{exact _F _k3 64 hc I S d5 y z c0 c9 r a1 j B a5 E a2 P}};{obtain a1|a1:=a1;{exact _F _k3 65 hc q S w y f z x h r c a1 j G a5 c6};{exact _F _k3 66 hc I q S d5 y x h c0 L e0 r c a1 j B a5 d2 E a2 c6}}}}};{rcases P with P|P;{obtain h4|h4:=h4;{exact _F _k3 67 hc I Q q b6 z x h c j G a5 O u h4 P};{obtain e6|e6:=e6;{obtain i9|i9:=i9;{obtain g6|g6:=g6;{exact _F _k3 68 hc D q f z h N r j a8 G a5 u a2 g6 i9};{obtain a1|a1:=a1;{exact _F _k3 69 hc I p D q w f x h L r c a1 j G O g6 g7};{exact _F _k3 70 hc I Q q b6 M y z c0 b2 a1 j O u E e6 P}}};{exact _F _k3 71 hc I Q D S w f x h L r c j G d2 P i9 g7}};{exact _F _k3 72 hc I Q q z x h c j n a5 O u h4 e6 P}}};{rcases B with B|B;{exact _F _k3 73 hc I S w y x a7 c0 r c j n B a5 u E};{obtain a1|a1:=a1;{obtain c6|c6:=c6;{exact _F _k3 74 hc I p q S d5 f h r a1 j G a5 c6 P};{exact _F _k3 75 hc p D q S w f z x h r c a1 j G a2 c6}};{exact _F _k3 76 hc I D S d5 y x c0 c9 r c a1 j B a5 E P}}}}}}
              ·obtain j2|j2:=j2
               ·rcases B with B|B
                ·exact _F _k3 77 hc Q a0 z x c0 N c j a8 n B a5 O u E j2 f5 a3
                ·obtain b3|b3:=b3
                 ·obtain l5|l5:=l5
                  ·obtain b4|b4:=b4
                   ·obtain l3|l3:=l3
                    {rcases P with P|P;{obtain a9|a9:=a9;{obtain c1|c1:=c1;{exact _F _k3 78 hc p z x h c j n B O b4 u a9 b3 c1 P};{rcases G with G|G|G;{exact _F _k3 79 b6 G f5};{exact _F _k4 0 hc a0 y f z h c0 N r c j G B b4 a9 b3 l3 c1 P l5 a3};{exact _F _k4 1 hc a0 f z h c0 N r j G u a9 b3 l3 c1 l5 a3}}};{exact _F _k4 2 hc Q D x h L c j n B O b4 u a9 b3 h8 P a3}};{exact _F _k4 3 hc a0 D d5 z x h N r c j n B a5 b4 P a3}}
                    {rcases P with P|P;{obtain h3|h3:=h3;{obtain k4|k4:=k4;{obtain a9|a9:=a9;{obtain l2|l2:=l2;{exact _F _k4 4 hc p a0 z c0 N r j a8 n B O h3 a9 b3 l2 k4 a3};{obtain h2|h2:=h2;{exact _F _k4 5 hc p a0 q f z x h N c j B u h3 a9 b3 a3 h2};{obtain c6|c6:=c6;{obtain m5|m5:=m5;{obtain e6|e6:=e6;{obtain m7|m7:=m7;{obtain a1|a1:=a1;{exact _F _k4 6 hc I p a0 b6 f z h F N r a1 j a8 n u b3 m5 m7 a3};{exact _F _k4 7 d1 b6 d5 y c0 b2 a1 a8 a5 O a9 c6 l2 h8 e6 k4 a3 h2}};{obtain m6|m6:=m6;{obtain n8|n8:=n8;{obtain a1|a1:=a1;{exact _F _k4 8 hc p y c0 r b2 a1 j a8 n B h3 a9 b3 c6 e6 n8};{exact _F _k4 9 b6 y c0 b2 a1 O a9 m6 c6 h8 e6 k4 a3 h2}};{exact _F _k4 10 hc a0 b6 f z h F N j n O u a9 b3 h8 n8 a3}};{exact _F _k4 11 a0 q b6 z c0 N b2 n O a9 m6 m7 h8 e6 a3}}};{exact _F _k4 12 hc p a0 q b6 z x h N c j n B u a9 b3 e6 a3}};{exact _F _k4 13 hc I d1 b6 f z h F r j n b3 m5 c6 l2}};{exact _F _k4 14 hc p a0 q b6 f z x h N c j n B a9 b3 c6 a3}}}};{exact _F _k4 15 hc Q D f x h L c j n B O u h3 a9 b3 h8 P a3}};{exact _F _k4 16 hc I p f z F b2 j a8 B u h3 b3 h8 l3 k4 a3}};{exact _F _k4 17 hc a0 q y z x h N c j n B O b4 u h3 b3 P a3}};{exact _F _k4 18 hc a0 D d5 z x h N r c j n B a5 b4 P a3}}
                   ·exact _F _k4 19 hc Q a0 q f z x h a7 N r c j n a5 b4 a3
                  ·exact _F _k4 20 hc a0 D q f z h N j O u b3 j2 h8 l5 a3
                 ·exact _F _k4 21 hc Q a0 q f z x h N r c j a8 n B a5 u b3 a3
               {obtain a1|a1:=a1;{obtain k6|k6:=k6;{exact _F _k4 22 hc a0 d1 b6 y f z x h F N r c a1 j a8 n a5 j2 a3 k6};{rcases K with K|K|K;{exact _F _k4 23 hc p a0 q b6 z x c0 N r c a1 K j a8 n a5 E a3 k6};{rcases P with P|P;{obtain a9|a9:=a9;{exact _F _k4 24 hc a0 b6 z x c0 N r c a1 K.2 j a8 n a5 u a9 E a3 k6};{exact _F _k4 25 hc Q D b6 x c0 L c K.2 j n a5 O u a4 a9 E j2 P k6}};{exact _F _k4 26 hc a0 D b6 d5 f z x h r c a1 K.2 j n a5 h8 P a3}};{exact _F _k4 27 hc a0 D q y f z x h r c a1 K.1 j n a5 E j2 a3}}};{exact _F _k4 28 hc Q a0 D q b6 y x a7 c0 N c9 r c a1 j a5 u E a3}}
            ·exact _F _k4 29 hc a0 q b6 S y f z x h N r c j a8 n a5 a4 h8
         ·exact _F _k4 30 hc A p D q b6 S w f x h L c j n O u a4 f5
         ·obtain a8|a8:=a8
          ·exact _F _k4 31 hc A Q D q b6 M w f x h L c j a8 n O u a4
          ·rcases B with B|B
           ·exact _F _k4 32 hc A p Q M w x a7 c0 r c j n B O E
           ·obtain e3|e3:=e3
            ·exact _F _k4 33 p Q S d5 j a8 e3
            ·rcases G with G|G|G
             ·exact _F _k4 34 b6 G f5
             {obtain a1|a1:=a1;{rcases K with K|K|K;{exact _F _k4 35 hc A p q S w f x h r c a1 K j G u};{rcases P with P|P;{obtain i8|i8:=i8;{exact _F _k4 36 hc A Q D M w f x L b2 c K.2 j O u a4 i8 P};{obtain f8|f8:=f8;{exact _F _k4 37 hc A Q D M f h L c K.2 j G O u a4 i8 f8 P};{exact _F _k4 38 hc A p D w f x h L r c K.2 j G a4 e3 f8 P}}};{obtain f8|f8:=f8;{exact _F _k4 39 hc A p Q M f x h r c a1 K.2 j G f8 P};{exact _F _k4 40 hc A p Q S w f x h r c K.2 j G f8}}};{exact _F _k4 41 hc A p Q q w f x h r c a1 K.1 j n u e3}};{exact _F _k4 42 hc A p Q D w x c0 L r b2 c a1 j G B a4 e3 E}}
             {obtain a1|a1:=a1;{rcases K with K|K|K;{exact _F _k4 43 hc A p q S w f x h r c a1 K j G u};{obtain a9|a9:=a9;{exact _F _k4 44 hc A p b6 S w f x h r c a1 K.2 j n u a9};{rcases P with P|P;{obtain h4|h4:=h4;{exact _F _k4 45 hc A D b6 w x h L r c a1 K.2 j n u a4 e3 h4 P};{obtain i8|i8:=i8;{exact _F _k4 46 hc A D w f x L b2 c a1 K.1 K.2 j B u a4 e3 i8 P};{obtain o4|o4:=o4;{exact _F _k4 47 hc A p d1 M f h F j a8 O u a9 i8 o4};{exact _F _k4 48 Q x c0 b2 c K.2 n h4 P o4}}}};{obtain f8|f8:=f8;{exact _F _k4 49 hc A p Q b6 M f x h r c a1 K.2 j n f8 P};{obtain c4|c4|c4:=c4;{exact _F _k4 50 hc p b6 S w f x h r c a1 K.2 j n c4 a9 P};{exact _F _k4 51 p c4 P};{exact _F _k4 52 hc A p b6 w f x h r c K.2 j n c4 f8}}}}};{exact _F _k4 53 hc A p a0 D q w f x h r c a1 K.1 j n u e3}};{exact _F _k4 54 hc A p Q w x c0 r c a1 j n G B u e3 E}}
       ·exact _F _k4 55 hc A D b6 S w e1 y x h a7 c0 L e0 c n u a4 E f5
   ·rcases O with O|O|O
    ·obtain d0|d0:=d0
     ·exact _F _k4 56 D d5 w b7 y L a4 d0
     ·obtain a8|a8:=a8
      {obtain b1|b1:=b1;{obtain b3|b3:=b3;{obtain g0|g0|g0:=g0;{exact _F _k4 57 hc q S f z h e4 F g0 O b3 E};{exact _F _k4 58 hc A q y f z h a7 e4 F g0 u d0 b3 E b1};{exact _F _k4 59 hc A q S b7 f z h a7 g0 O d0 b3 b1}};{exact _F _k4 60 hc I A q w f z h c8 F u d0 b3 E b1}};{obtain b2|b2:=b2;{exact _F _k4 61 b2 b1};{obtain d3|d3:=d3;{rcases c with c|c|c;{exact _F _k4 62 hc p D q M w f b9 x h F d8 c5 c O d3 E b1};{obtain a3|a3:=a3;{rcases K with K|K|K;{exact _F _k4 63 hc I D q w f x h e4 F L c9 c K a8 O d3 E b1 a3};{exact _F _k4 64 hc D w f z h c8 e4 F c9 K.2 O d3 E};{obtain a6|a6:=a6;{exact _F _k4 65 hc D q w f z h F c9 a6 O d3 E b1};{exact _F _k4 66 hc Q D q y f x a7 c8 F L b2 c a6 K.1 a8 O d3 E b1 a3}}};{exact _F _k4 67 hc q M w y f z h a7 F N c5 O d0 d3 E b1 a3}};{exact _F _k4 68 hc D q y f z x h a7 c8 e4 F c5 c O d3 E b1}};{obtain a6|a6:=a6;{rcases c with c|c|c;{exact _F _k4 69 hc A D q w f x h F L e0 c a6 O a4 d0 d3 E};{exact _F _k4 70 hc A Q D q w f x h F L e0 c a6 a8 O a4 d0 d3 E};{exact _F _k4 71 hc A Q D q w f b9 x L b2 c a6 a8 O a4 d0 d3}};{exact _F _k4 72 hc A Q D q b6 w e1 f z F L b2 a6 a8 O a4 d0 d3 E}}}}}
      {obtain h7|h7:=h7;{exact _F _k4 73 hc A p d4 d5 w y f z h a7 f1 a8 O d0 h7};{rcases n with n|n|n;{exact _F _k4 74 hc A p q d5 w y f z h F a8 n O E h7};{exact _F _k4 75 hc A p D q w y f z h a7 F L a8 n O a4 E h7};{rcases j with j|j|j;{rcases B with B|B;{exact _F _k4 76 hc p q w y f z h a7 f1 c8 e4 j a8 n B O};{exact _F _k4 77 hc I p q w f z h a7 e4 F j a8 n B O E}};{exact _F _k4 78 p d5 w j a8};{rcases c with c|c|c;{exact _F _k4 79 hc A p q b6 S w f x h a7 c j a8 n u d0};{rcases B with B|B;{exact _F _k5 0 hc A p Q D q M w e1 f x h a7 L c j n B O a4};{exact _F _k5 1 hc A p Q q d5 w f x h a7 c j a8 n B O}};{exact _F _k5 2 hc A p Q S d4 w e1 f x h a7 c j a8 n O h7}}}}}
    ·exact _F _k5 3 hc A D d5 w b7 y f h a7 f1 F L c5 O u a4 E
    ·obtain a8|a8:=a8
     {rcases n with n|n|n;{exact _F _k5 4 hc A D q S w b7 y f z h L r n O a4};{exact _F _k5 5 hc A p Q D q w f z h a7 L r a8 n O a4};{rcases c with c|c|c;{rcases K with K|K|K;{exact _F _k5 6 hc A p q b6 S w f z x h c K n O u};{exact _F _k5 7 hc A D b6 S w f z x h L c K.2 n O u a4};{exact _F _k5 8 hc A D q S w f z x h L c K.1 n O u a4}};{obtain a2|a2:=a2;{exact _F _k5 9 hc A Q q b6 w f z x h L r c a8 n O a4 a2};{exact _F _k5 10 hc A Q D q b6 M f z x h r c a8 n O a2}};{exact _F _k5 11 hc A Q D S d4 w y f x h f1 e4 L r c a8 O a4}}}
     ·rcases G with G|G|G
      ·exact _F _k5 12 hc A p Q q d5 w y f z h r a8 G O
      ·obtain a3|a3:=a3
       ·rcases j with j|j|j
        ·obtain a2|a2:=a2
         ·obtain b8|b8:=b8
          {obtain e8|e8:=e8;{exact _F _k5 13 hc p Q q S w f z h F N d8 r j E a2 b8 e8};{rcases n with n|n|n;{exact _F _k5 14 hc I q S w f z h L j n u a2 b8 a3};{exact _F _k5 15 hc I q S w f z h L j n u a2 b8 a3};{exact _F _k5 16 hc I q b6 S w f h L r j n a2 b8 e8 a3}}}
          ·obtain c1|c1:=c1
           ·obtain c2|c2:=c2
            ·rcases c with c|c|c
             ·exact _F _k5 17 hc S w f x h f1 F L c j G O u E a2 b8 a3
             ·obtain e5|e5:=e5
              ·exact _F _k5 18 hc I Q q S w f x h L c j G u a2 e5 c1 c2
              ·obtain b5|b5:=b5
               ·exact _F _k5 19 hc Q q S w f x f1 e4 L c5 c j O u b5 a2 a3 c2
               ·obtain d7|d7:=d7
                ·obtain h1|h1:=h1
                 ·obtain c3|c3:=c3
                  {obtain b3|b3:=b3;{exact _F _k5 20 p a0 z x N c O d7 c3 b3 e5 c2};{obtain c6|c6:=c6;{obtain b2|b2:=b2;{exact _F _k5 21 hc I q w f z h F L b2 j u b5 b3 E a2 a3};{obtain g9|g9:=g9;{rcases B with B|B;{obtain a6|a6:=a6;{exact _F _k5 22 hc p w f z F L b2 a6 j u g9 c3 E a2 e5 a3};{exact _F _k5 23 hc I d1 w f L r b2 a6 j B g9 c3 b3 a2 c6 a3 c2}};{obtain a6|a6:=a6;{exact _F _k5 24 hc p w f z F L b2 a6 j u g9 c3 E a2 e5 a3};{exact _F _k5 25 hc I d1 w f F L r b2 a6 j B g9 c3 b3 E a2 c6 a3 c2}}};{exact _F _k5 26 hc I q w c0 L r b2 c j G g9 c3 b3 E a2 c6 h1 a3 c2}}};{exact _F _k5 27 hc p q M w f z x h F N d8 c j c3 E a2 c6 e5 c2}}}
                  {rcases P with P|P;{exact _F _k5 28 hc I Q q w f x h L c j G O u a2 b8 P a3};{rcases K with K|K|K;{exact _F _k5 29 K c3};{rcases V with V|V;{exact _F _k5 30 hc w f x h F L r c V K.1 K.2 j G u c3 E a2 b8 c2};{exact _F _k5 31 f h F c V.2 K.1 G c3 E}};{obtain o6|o6:=o6;{exact _F _k5 32 hc I Q w x a7 c0 L c9 c K.2 j u b5 a2 e5 h1 c2 o6};{obtain a9|a9:=a9;{obtain b3|b3:=b3;{exact _F _k5 33 Q a0 z x N c O d7 a9 b3 e5 c2};{obtain c6|c6:=c6;{rcases n with n|n|n;{exact _F _k5 34 hc I w y f z h F L j n u b5 c3 b3 E a2 b8 P};{exact _F _k5 35 hc a0 M y f z h F N j n u b5 d7 a9 c3 E P o6};{exact _F _k5 36 hc I q w y f h L r K.1 j n c3 b3 E a2 c6 P h1}};{exact _F _k5 37 hc Q q M w f z x h F N d8 c j a9 E a2 c6 e5 c2}}};{exact _F _k5 38 hc Q q S w f x h L r c j G a9 E a2 h1 a3 c2}}}}}
                 ·exact _F _k5 39 hc Q M f x h c8 F L c5 c j O u b5 d7 a2 h1 a3 c2
                {rcases n with n|n|n;{exact _F _k5 40 hc I q S f z h L j n O u d7 a2 a3};{exact _F _k5 41 hc I y f z h a7 F L j n O u b5 d7 E a2 a3};{rcases B with B|B;{exact _F _k5 42 hc I Q d5 e1 f x h a7 L r c j n B b5 d7 a2 a3 c2};{exact _F _k5 43 hc I Q q d5 f x h a7 L r c j n B d7 a2 a3 c2}}}
             ·exact _F _k5 44 hc S d4 y f x h f1 c8 L c j G O u a2 b8 a3
            ·obtain e8|e8:=e8
             {obtain j4|j4:=j4;{obtain f0|f0:=f0;{rcases c with c|c|c;{exact _F _k5 45 hc q S w f x h L c j G O u a4 a2 b8};{exact _F _k5 46 hc Q q M w f z x h F e0 c9 c j E a2 e8 c1 f0};{exact _F _k5 47 hc p S d4 y f x h a7 f1 c8 L e0 c j a2 e8 a3 c2}};{obtain a9|a9:=a9;{rcases V with V|V;{obtain a6|a6:=a6;{exact _F _k5 48 hc p a0 q w y f z F N c9 r a6 j a9 E e8 j4 f0};{exact _F _k5 49 hc p a0 q w y f z F N e0 r a6 V j a9 E e8 j4 f0}};{rcases B with B|B;{exact _F _k5 50 hc w y f z f1 c8 c9 c5 r V.1 j B a9 a2 e8};{exact _F _k5 51 hc I p q S w y f z c9 c5 r V.1 j B a2 e8}}};{obtain b4|b4:=b4;{rcases B with B|B;{exact _F _k5 52 hc p Q q S w e1 y z h a7 e0 r j B b4 a2 e8};{exact _F _k5 53 hc p S w z h F N c9 r j B b4 a9 E a2 e8 j4 f0}};{obtain a1|a1:=a1;{exact _F _k5 54 hc p Q q M f z h F L d8 r a1 j a2 b8 j4 c1 f0};{exact _F _k5 55 hc p Q q S w e1 y f z h e0 c5 r a1 j b4 a2}}}}};{exact _F _k5 56 hc I q S w f z h F L e0 r j E a2 j4 c1}}
             {obtain o0|o0:=o0;{exact _F _k5 57 I f1 o0};{obtain e9|e9:=e9;{rcases B with B|B;{exact _F _k5 58 hc I p d1 e1 f h c8 L d8 r j B a2 b8 e8 e9 a3 c2};{exact _F _k5 59 hc I p d1 w f h F L d8 r j B E a2 b8 e8 e9 c1 c2}};{rcases n with n|n|n;{exact _F _k5 60 hc I p S w y f z h f1 F L j n u E a2 b8 c2};{exact _F _k5 61 hc p d4 w y f z h f1 F j n u E c2};{exact _F _k5 62 hc I p S w e1 y h a7 F r j n E e8 e9 o0 c2}}}}
           {rcases U with U|U|U;{exact _F _k5 63 hc I q S w f h F L d8 j u E a2 b8 c1 U};{obtain i5|i5:=i5;{obtain i2|i2:=i2;{exact _F _k5 64 hc I q S w f z h F L c5 j E a2 i2 i5 U};{obtain b3|b3:=b3;{exact _F _k5 65 hc p Q a0 q f z h F N c9 r j b3 E c1 i2 U};{exact _F _k5 66 hc q w f z h F L d8 r j b3 E a2 b8 c1 U}}};{exact _F _k5 67 hc I q S w f z h F L e0 r j E a2 b8 i5}};{exact _F _k5 68 hc I q S w f z h F L c5 j E a2 b8 c1 U}}
         ·rcases V with V|V
          ·rcases n with n|n|n
           ·exact _F _k5 69 hc I p q S w y f z h j a8 n O u
           ·exact _F _k5 70 hc q w y f z h a7 c8 F j n O u E
           ·rcases c with c|c|c
            ·exact _F _k5 71 hc p D q S w y f z h r c j a8 G O a2
            {obtain b4|b4:=b4;{obtain g7|g7:=g7;{exact _F _k5 72 hc I p D q S w y f z h L j a8 O u g7};{rcases U with U|U|U;{obtain e8|e8:=e8;{exact _F _k5 73 hc I p D q S w y f x h F c5 c V j b4 E e8 U};{obtain j3|j3:=j3;{obtain o1|o1:=o1;{obtain g6|g6:=g6;{exact _F _k5 74 p y f h F N c V a8 n G b4 a2 g6 j3 o1 U};{exact _F _k5 75 hc I p D q M f x h F L c V j G b4 u E g6 j3}};{exact _F _k5 76 hc D q M z h F r c V j a8 n G b4 E a2 j3 e8 o1}};{obtain k9|k9:=k9;{rcases P with P|P;{obtain e6|e6:=e6;{obtain d7|d7:=d7;{obtain a5|a5:=a5;{exact _F _k5 77 a8 a5};{rcases K with K|K|K;{exact _F _k5 78 hc I q f x h N c K j G a5 O u d7 a2 P g7};{obtain g6|g6:=g6;{exact _F _k5 79 hc D y f h N c K.2 j a8 G a5 u d7 a2 g6 g7 U};{exact _F _k6 0 hc I Q D w f x h L c K.2 j G u k9 E g6 P g7}};{exact _F _k6 1 K.1 b4 e6}}};{exact _F _k6 2 hc I p q b6 d5 y f h r j a8 n d7 E j3 e8}};{exact _F _k6 3 hc I q M w y z h N r c j G u k9 E a2 e6 P}};{exact _F _k6 4 hc I p q S w y f h F r V j n b4 E e8 P}};{exact _F _k6 5 hc I p D q w f x h F L r c V j G b4 u k9 E j3}}}};{exact _F _k6 6 hc I p D q S w f z h F c9 r c V j G b4 E U};{exact _F _k6 7 hc I p D q S w y f x h F c9 c V j O b4 E U}}};{exact _F _k6 8 hc I p q S w f z x h F r c V j n b4 u E}}
            ·exact _F _k6 9 hc p D q w y f z x h e4 c V j a8 n O u a2
          ·obtain f9|f9:=f9
           {rcases U with U|U|U;{exact _F _k6 10 hc D q w y f z h f1 c8 e4 r V.1 j a2 f9 U};{obtain b5|b5:=b5;{exact _F _k6 11 D f1 b5 a2};{rcases n with n|n|n;{exact _F _k6 12 hc I q S w f z h k7 j n u U};{exact _F _k6 13 hc I M w e1 y f z h F V.1 j n u b5 E U};{obtain e2|e2:=e2;{exact _F _k6 14 f e2 f9};{obtain b3|b3:=b3;{rcases B with B|B;{exact _F _k6 15 hc I S y f z h e4 r V.1 j n B b5 b3 U};{exact _F _k6 16 hc I S f z h r V.1 j n B e2 b5 b3 f9}};{obtain l6|l6:=l6;{rcases B with B|B;{exact _F _k6 17 hc M f z h c8 e4 r j n B b5 l6 U};{exact _F _k6 18 hc p D f z h c8 r V.1 j n B b5 a2 f9 l6}};{exact _F _k6 19 hc I q w f z h r j n b3 f9 l6}}}}}};{exact _F _k6 20 hc I D q S w e1 y f z h d8 V.1 j f9 U}}
           ·rcases n with n|n|n
            ·exact _F _k6 21 hc I p q S w y f z h j a8 n O u
            ·exact _F _k6 22 hc D f z h f1 c8 F r j n O E a2
            ·obtain b4|b4:=b4
             ·obtain n0|n0:=n0
              ·exact _F _k6 23 hc I p q b6 S w y f z F r j a8 n E n0
              ·rcases c with c|c|c
               ·exact _F _k6 24 p D S f x h c V.2 a8 n G O n0 a2
               ·obtain e3|e3:=e3
                ·exact _F _k6 25 p D S d5 y a8 e3 a2
                {obtain a5|a5:=a5;{exact _F _k6 26 a8 a5};{rcases P with P|P;{obtain b8|b8:=b8;{exact _F _k6 27 hc I q w f x h F N r c V.2 j G a5 b4 e3 E a2 b8 P};{exact _F _k6 28 hc I D q x h F L c V.2 j G a5 O b4 u E b8 f9 P a3}};{obtain j7|j7:=j7;{rcases B with B|B;{exact _F _k6 29 hc I w y z h a7 f1 e4 r c V.2 j G B a5 b4 a2 j7};{exact _F _k6 30 hc I q w z h f1 e4 F r c V.2 j G B a5 b4 E a2 j7}};{rcases U with U|U|U;{obtain m1|m1:=m1;{obtain c1|c1:=c1;{obtain c2|c2:=c2;{obtain g4|g4:=g4;{exact _F _k6 31 x h F c V.2 G O b4 E c1 g4 c2};{obtain e5|e5:=e5;{exact _F _k6 32 hc I D q w f h F L r c V.2 j n G E e5 c1 g4 c2 U};{rcases B with B|B;{exact _F _k6 33 hc I D d1 z h c V.2 j G B a5 O b4 u P j7};{obtain d9|d9:=d9;{exact _F _k6 34 I p D z x N c V.2 B O d9 e5 P j7};{obtain j0|j0:=j0;{exact _F _k6 35 hc I d1 y h F c V.2 j G a5 b4 u d9 E c2 U j0};{exact _F _k6 36 I p d1 y h F N V.2 n B b4 E a2 e5 P U j0}}}}}};{exact _F _k6 37 I p S e1 h F V.2 n b4 E c2 U}};{obtain h3|h3:=h3;{rcases B with B|B;{exact _F _k6 38 I p d1 V.2 B h3 P};{exact _F _k6 39 I p d1 S f h F V.2 n B h3 E P U}};{exact _F _k6 40 hc I p w z h F r c V.2 j n G b4 h3 m1 c1 U}}};{exact _F _k6 41 I p D q S h F V.2 n b4 m1 E P j7 U}};{exact _F _k6 42 hc I p D q b6 S w z x h F c9 r c V.2 j b4 E U};{exact _F _k6 43 hc I p D q S w f z x h F c9 c V.2 j O b4 E U}}}}}
               ·exact _F _k6 44 hc p D S d4 y x h f1 c8 c V.2 j a8 G O b4 u a2
             ·exact _F _k6 45 hc I D q w y z h a7 c9 r V.1 j b4 f9
        ·exact _F _k6 46 p S j a8
        ·rcases c with c|c|c
         ·exact _F _k6 47 hc A p D q S w f x h L r c j a8 G O a3
         ·rcases n with n|n|n
          ·exact _F _k6 48 hc A p D q S w f x h L r c j a8 n O a3
          ·exact _F _k6 49 hc A p D q S w f x h a7 L c j n O u a3
          ·obtain b2|b2:=b2
           ·exact _F _k6 50 hc A p D q S w f x h L r b2 c j a8 O a3
           ·obtain c4|c4|c4:=c4
            {rcases V with V|V;{exact _F _k6 51 hc I p q S w f x h F r c V j n G c4 u E};{rcases P with P|P;{exact _F _k6 52 hc I Q q M f x h c j G c4 O u P};{obtain f9|f9:=f9;{exact _F _k6 53 hc I p D q w f x h a7 c9 r c V.1 j c4 f9};{obtain a6|a6:=a6;{exact _F _k6 54 hc I p q S w f x F r c a6 j G c4 E P};{rcases B with B|B;{exact _F _k6 55 hc I p x f1 c8 r b2 c a6 V.2 j B c4 u f9};{exact _F _k6 56 hc I p q S w x r b2 c a6 j B c4 u f9}}}}}}
            ·exact _F _k6 57 p a8 c4
            ·obtain a6|a6:=a6
             {rcases K with K|K|K;{exact _F _k6 58 hc A p q S w f x h F r c a6 K j G u E};{exact _F _k6 59 hc A p D S w f x h F L r c a6 K.2 j G u E a3};{exact _F _k6 60 hc A p D q S w f x h F L r c a6 K.1 j n u E a3}}
             {rcases P with P|P;{rcases K with K|K|K;{exact _F _k6 61 hc A p q b6 M f x b2 c a6 K j O u P};{exact _F _k6 62 hc A Q D M w f x h L c K.2 j G O u P a3};{exact _F _k6 63 hc A Q D q M w f x L b2 c a6 K.1 j O u P a3}};{obtain k5|k5:=k5;{exact _F _k6 64 hc A p q d4 w e1 f x a7 f1 r b2 c a6 c4 u k5};{rcases V with V|V;{rcases K with K|K|K;{exact _F _k6 65 hc A p q b6 S w f x F r b2 c a6 V K j E P};{exact _F _k6 66 hc A p D w f x h F L r c V K.1 K.2 j G c4 E P a3};{exact _F _k6 67 hc A p D q w f x F L r b2 c a6 V K.1 j c4 E P a3}};{obtain c2|c2:=c2;{obtain b4|b4:=b4;{rcases B with B|B;{exact _F _k6 68 hc A p D M w x h L c V.2 j G B O b4 u a3 c2};{exact _F _k6 69 hc A p w x h F r c V.2 j G B c4 b4 E P}};{exact _F _k6 70 hc A Q D q M w f x h L r c V.1 j n b4 k5 a3 c2}};{obtain e2|e2:=e2;{rcases B with B|B;{exact _F _k6 71 p0 A p d1 V.2 B e2 c2};{exact _F _k6 72 hc A p w f x h F r c V.2 j G B e2 c4 E c2}};{rcases U with U|U|U;{exact _F _k6 73 hc A p a0 D d1 M w f h a7 r V.1 j n e2 c2 U};{rcases B with B|B;{exact _F _k6 74 hc A p d1 M f x h r c V.2 j n B c4 k5 U};{exact _F _k6 75 hc A p a0 D q w f x r b2 c a6 V.1 j B c4 k5 U}};{exact _F _k6 76 hc A Q D q M w f x h L e0 c a6 V.1 j e2 c4 a3 U}}}}}}}
         ·exact _F _k6 77 hc A p D S d4 w f x h f1 L r c j a8 G O a3
       ·obtain h7|h7:=h7
        ·exact _F _k6 78 hc A p D S d4 w y f z h f1 L a8 O u a4 h7
        ·rcases j with j|j|j
         ·rcases V with V|V
          {rcases n with n|n|n;{exact _F _k6 79 hc I p q S w y f z h j a8 n O u};{exact _F _k7 0 hc a0 q M w y f z h a7 N j n O u a3};{rcases c with c|c|c;{exact _F _k7 1 hc I p q S w y f x h c j a8 G O u};{obtain d9|d9:=d9;{exact _F _k7 2 hc p a0 q S w y f x h N r c V j a8 n O d9 a3};{obtain b4|b4:=b4;{obtain h0|h0:=h0;{exact _F _k7 3 hc p a0 q w y f x h N r c j a8 G E h0 a3};{obtain n1|n1:=n1;{exact _F _k7 4 p D y h F L c V a8 G b4 n1 h0 a3};{obtain a9|a9:=a9;{obtain a5|a5:=a5;{exact _F _k7 5 a8 a5};{obtain i6|i6:=i6;{exact _F _k7 6 hc I p a0 q z h F N c V j a8 G a5 O b4 u i6 E a3};{exact _F _k7 7 hc a0 b6 f z h F N r j a8 n a5 a9 i6 E a3}}};{exact _F _k7 8 hc p D q w f x h F L r c V j G b4 a9 E n1 h0}}}};{exact _F _k7 9 hc p a0 q M w f z x h F N r c V j n b4 d9 E a3}}};{exact _F _k7 10 hc p S d4 w y f x h N d8 c V j a8 n O u h7 a3}}}
          {rcases n with n|n|n;{exact _F _k7 11 hc I q S w f z h k7 j n O u};{exact _F _k7 12 hc q w e1 y f z h c8 F V.1 j n O u E};{obtain b4|b4:=b4;{rcases c with c|c|c;{exact _F _k7 13 hc I p q S w y f x h c j a8 G O u};{obtain e8|e8:=e8;{exact _F _k7 14 hc p Q a0 q M y f x h F N d8 c5 r c j E e8 a3};{obtain n2|n2:=n2;{exact _F _k7 15 p a0 q y h F N r c V.2 a8 n G b4 E n2 e8 a3};{obtain a5|a5:=a5;{exact _F _k7 16 a8 a5};{obtain d6|d6:=d6;{rcases B with B|B;{exact _F _k7 17 hc a0 e1 y z h F N d8 c V.2 j G B a5 b4 u E a3};{exact _F _k7 18 hc p a0 D y z h N c j G B a5 b4 u d6 a3}};{exact _F _k7 19 hc p a0 y f z h F N r c V.2 j G a5 b4 u d6 E n2 a3}}}}};{exact _F _k7 20 hc d4 w y z x h c V.2 j n O b4 u}};{exact _F _k7 21 hc p Q a0 q d4 M y f z h N c5 r V.1 j n b4 a3}}}
         ·exact _F _k7 22 p S j a8
         {rcases c with c|c|c;{exact _F _k7 23 hc A p D q S w f x h L c j a8 G O u a4};{rcases n with n|n|n;{exact _F _k7 24 hc A p D q S w f x h F L c j a8 n u a4 E h7};{exact _F _k7 25 hc A p Q q d4 w f x h F c j n O u E};{obtain b4|b4:=b4;{obtain c4|c4|c4:=c4;{rcases B with B|B;{exact _F _k7 26 hc p a0 M w e1 x h N c5 r c j G B c4 b4 u a3};{exact _F _k7 27 hc p a0 q M w f x h N r c j G B c4 b4 u a3}};{exact _F _k7 28 p a8 c4};{rcases V with V|V;{rcases K with K|K|K;{exact _F _k7 29 hc A p a0 q M f x h F N c V K j n G u E a3};{obtain i3|i3:=i3;{exact _F _k7 30 hc A p M w f x h F r c j G c4 i3 E};{exact _F _k7 31 hc A p a0 M f x h F N c V K.1 K.2 j a8 G u i3 E a3}};{exact _F _k7 32 hc A p q M w x h F r c V K.1 j G c4 b4 u E}};{rcases B with B|B;{exact _F _k7 33 hc A p a0 M e1 x h F N c V.2 j G B b4 u E a3};{exact _F _k7 34 hc A p a0 M x h F N r c V.2 j a8 G B b4 E a3}}}};{exact _F _k7 35 hc A p Q a0 q M f x h a7 N r c j n b4 a3}}};{exact _F _k7 36 hc A p Q q d4 w f x h c j a8 G O u h7}}
      ·rcases j with j|j|j
       ·rcases P with P|P
        ·rcases c with c|c|c
         ·exact _F _k7 37 hc I p q S w y f x h c j a8 G O u
         ·obtain a5|a5:=a5
          ·exact _F _k7 38 a8 a5
          ·obtain a3|a3:=a3
           ·obtain a2|a2:=a2
            ·exact _F _k7 39 hc I Q q S w f x h L r c j G O a2 P a3
            ·obtain d9|d9:=d9
             {rcases K with K|K|K;{exact _F _k7 40 hc I q w f z x h e4 c K j a5 O u d9 P};{exact _F _k7 41 p S e1 K.1 K.2 a8 d9};{rcases n with n|n|n;{exact _F _k7 42 hc I q S f z h j a8 n a5 O u};{exact _F _k7 43 hc Q q f z x h c8 F c j n O u E P};{rcases V with V|V;{exact _F _k7 44 hc D q S w f z x h c V K.1 j n a5 O u d9 a2};{exact _F _k7 45 hc I Q q f z x h c V.2 j n a5 O u d9 P}}}}
             ·obtain k3|k3:=k3
              ·exact _F _k7 46 hc D q S f z h j a8 G a5 O u a2 k3
              ·obtain g4|g4:=g4
               ·exact _F _k7 47 hc I Q q w f x h c j G O u k3 P g4
               ·obtain g8|g8:=g8
                ·exact _F _k7 48 I D L k3 g4 g8
                ·obtain b3|b3:=b3
                 {obtain l8|l8:=l8;{obtain h1|h1:=h1;{obtain c1|c1:=c1;{obtain e5|e5:=e5;{exact _F _k7 49 hc I Q D f x h F L c j G u b3 E e5 c1 P g8 l8};{obtain o7|o7:=o7;{exact _F _k7 50 hc I D q f x h L r c j G O b3 E P h1 a3 o7};{exact _F _k7 51 hc Q D q y f z h N r j a8 G b3 a2 e5 o7}}};{rcases U with U|U|U;{exact _F _k7 52 hc I q f z h N j G u b3 a2 c1 g8 U};{exact _F _k7 53 hc I Q q y f x h r c j G b3 P U};{exact _F _k7 54 hc I q y f x h c j G b3 c1 P g4 a3 g8 U}}};{obtain n4|n4:=n4;{exact _F _k7 55 hc I Q D f z x h F L c5 c j O u b3 n4 P a3 l8};{rcases K with K|K|K;{exact _F _k7 56 hc I D q f x h F L c5 c K j O u b3 n4 P h1 a3};{rcases V with V|V;{exact _F _k7 57 hc p D d1 f z x h F L r c V K.1 j a8 G a4 b3 E h1};{exact _F _k7 58 hc I Q D d1 f x h F L c V.2 K.1 j G O u b3 P h1 a3}};{obtain a6|a6:=a6;{exact _F _k7 59 hc D q f z e4 F a6 j a8 a5 u b3 E a2 k3 h1 a3};{exact _F _k7 60 hc I Q D f x F L c9 r c a6 K.1 K.2 j O b3 d9 P h1 a3}}}}};{exact _F _k7 61 hc I Q D q f x h L r c j G O b3 d9 P g8 l8}}
                 {rcases K with K|K|K;{exact _F _k7 62 hc I q f x h r c K j G a5 O b3 P};{obtain o8|o8:=o8;{exact _F _k7 63 hc I M e1 f x h N d8 c K.1 K.2 j a8 a5 O u a2 g8 o8};{rcases B with B|B;{exact _F _k7 64 hc I D d1 y f x h N c9 r c K.1 j a8 B a5 b3 g8 o8};{rcases U with U|U|U;{exact _F _k7 65 hc I d1 f x h N c K.1 j a8 G B a5 u b3 a2 g8 U};{exact _F _k7 66 hc I Q M y f x h r c K.2 j G P U};{exact _F _k7 67 hc I f z x h F N d8 c K.1 j a8 B a5 b3 E a2 g8 U}}}};{rcases n with n|n|n;{exact _F _k7 68 hc I S f z h F r j a8 n a5 b3 d9 E};{exact _F _k7 69 hc I y f x h F c K.2 j a8 n a5 u b3 d9 E};{obtain c1|c1:=c1;{obtain o5|o5:=o5;{exact _F _k7 70 hc I Q D q M f x h L c K.1 j n O u c1 P o5};{obtain d6|d6:=d6;{exact _F _k7 71 hc I Q D q M f x h L r c K.1 j n O d6 P a3};{exact _F _k7 72 hc Q q M y f x h N r c j n a5 O d6 a2 P o5}}};{exact _F _k7 73 hc I q M y f x h N r c K.1 j n a5 a2 c1 P g8}}}}
           {obtain d9|d9:=d9;{exact _F _k7 74 hc Q a0 q S f z x N c9 c5 r c j a5 O d9 P a3};{obtain h0|h0:=h0;{exact _F _k7 75 hc p a0 q S y f x h N r c j a8 G a5 E h0 a3};{obtain d2|d2:=d2;{exact _F _k7 76 hc D S w y f x h F N c5 r c j a8 a5 d2 d9 h0 a3};{obtain o3|o3:=o3;{exact _F _k7 77 hc Q D q d5 f x h L c j G O d2 u a4 P o3};{obtain a9|a9:=a9;{obtain c1|c1:=c1;{obtain c3|c3:=c3;{obtain a2|a2:=a2;{exact _F _k7 78 hc I q f x h L c j G a5 O u a4 c3 a2 c1 P};{obtain b3|b3:=b3;{obtain n6|n6:=n6;{exact _F _k7 79 hc q f z x F N c5 c j O u a9 c3 b3 E a2 P n6 a3};{exact _F _k8 0 hc f z h F N c5 r j G u a9 b3 E a2 n6 a3}};{exact _F _k8 1 hc I q f x h r c j G a5 O c3 b3 P}}};{rcases K with K|K|K;{exact _F _k8 2 K c3};{rcases B with B|B;{exact _F _k8 3 hc a0 d1 e1 y f z N d8 c5 r K.1 j a8 B a5 a9 c3 a3};{exact _F _k8 4 hc d1 f z h F N d8 r K.1 j a8 G B a5 a9 c3 E c1 a3}};{rcases n with n|n|n;{exact _F _k8 5 hc a0 q d4 y f z h F N j a8 n a5 u a9 c3 E a3};{exact _F _k8 6 hc a0 q d4 y f z h F N j a8 n a5 u a9 c3 E a3};{obtain b4|b4:=b4;{exact _F _k8 7 hc Q a0 q z x h F N d8 c K.1 j n a5 b4 u a9 E P a3};{exact _F _k8 8 hc I Q q f z x h F c j n a5 b4 u d9 E P}}}}};{exact _F _k8 9 hc a0 q f z h N r j a8 G a5 u a9 c1 a3}};{exact _F _k8 10 hc Q q f x h c j G a5 O u a9 P o3}}}}}}
         ·exact _F _k8 11 hc p D d4 w y f x h f1 c8 e4 c5 r c j a8 O
        ·obtain b5|b5:=b5
         {obtain a3|a3:=a3;{obtain d6|d6:=d6;{exact _F _k8 12 a0 D q d4 y a7 N b5 d6};{exact _F _k8 13 hc D q S w f z f1 e4 L c5 r j b5 d6 a3}};{exact _F _k8 14 p Q a0 q d4 y N b5 P a3}}
         ·obtain c7|c7:=c7
          ·obtain b2|b2:=b2
           ·exact _F _k8 15 hc I p q S w y f z h a7 b2 j u P
           ·rcases U with U|U|U
            {obtain a2|a2:=a2;{exact _F _k8 16 hc I p q S w y f h L j G u E a2 P c7 U};{obtain e7|e7:=e7;{obtain h4|h4:=h4;{exact _F _k8 17 hc I p D b6 w y z h e4 F d8 r j e7 E h4 P U};{rcases n with n|n|n;{exact _F _k8 18 hc I p S w y f z h F r j n e7 E P};{exact _F _k8 19 hc I D S w f z h F L j n O u e7 E c7};{obtain c6|c6:=c6;{obtain n7|n7:=n7;{obtain f8|f8:=f8;{obtain a1|a1:=a1;{exact _F _k8 20 hc p D q M y f h L r a1 j G E c6 f8 P c7};{rcases V with V|V;{exact _F _k8 21 hc I p D q M f h F L r a1 V j n E c6 f8 P c7};{obtain o2|o2:=o2;{exact _F _k8 22 hc I p q d5 y c0 N r a1 j n a2 c6 f8 P n7 c7 o2};{obtain g8|g8:=g8;{exact _F _k8 23 hc I p D d1 S w f h F L c5 V.2 E f8 P g8 o2};{exact _F _k8 24 hc I q M f h N r j G E a2 c6 c7 g8}}}}};{exact _F _k8 25 hc I p q S w y f h r j G c6 f8 P}};{exact _F _k8 26 hc I D S w z c0 L b2 j n u e7 E h4 n7 c7 U}};{exact _F _k8 27 hc I D q S M f z h F L d8 j E c6 c7 U}}}};{exact _F _k8 28 hc I D q S w z e4 c0 L j u e7 E c7 U}}}
            ·obtain h6|h6:=h6
             ·rcases c with c|c|c
              ·exact _F _k8 29 hc I p q w y f x h k7 c j G u P U
              ·obtain f0|f0:=f0
               {obtain a2|a2:=a2;{exact _F _k8 30 hc Q q w f z x h F d8 c9 r c j E a2 f0 U};{obtain a5|a5:=a5;{exact _F _k8 31 a5 P};{obtain f2|f2:=f2;{obtain e6|e6:=e6;{obtain l7|l7:=l7;{exact _F _k8 32 hc I q M f x h r c j G a5 f0 l7 U};{obtain b3|b3:=b3;{obtain d7|d7:=d7;{obtain l9|l9:=l9;{exact _F _k8 33 hc I q S f z h N r j G l9 b3 E a2 U};{obtain i4|i4:=i4;{exact _F _k8 34 I Q D S z x L c i4 f0 U};{exact _F _k8 35 hc I q f z h F N c9 r j l9 d7 b3 i4 E a2}}};{exact _F _k8 36 hc I Q D q f z x h F c9 r c j d7 b3 E f0 U}};{rcases K with K|K|K;{exact _F _k8 37 K b3 l7};{exact _F _k8 38 hc I Q D w f z x h F e0 r c K.2 j b3 E f0 U};{obtain a1|a1:=a1;{exact _F _k8 39 hc D q w y f x h r c a1 j G b3 a2 l7 U};{exact _F _k8 40 hc I Q q M y x c0 r b2 c a1 K.1 j e6 f0 f2 U}}}}};{exact _F _k8 41 hc I Q D q w y x h F d8 c9 r c j E e6 f0 U}};{exact _F _k8 42 hc I D q S w y f x h F e0 r c j a5 f0 f2 U}}}}
               {obtain c1|c1:=c1;{rcases V with V|V;{obtain a6|a6:=a6;{exact _F _k8 43 hc p a0 D q S w y f x F r b2 c a6 j E c1 f0};{exact _F _k8 44 hc p a0 D q S M y f x F r b2 c a6 V j E c1 f0}};{rcases B with B|B;{exact _F _k8 45 hc I p D S w y x c0 L d8 r b2 c V.1 j B c1 c7 f0};{exact _F _k8 46 hc I D S w y z c0 L c9 r V.1 j B c1 c7 h6 U}}};{obtain o9|o9:=o9;{obtain g2|g2:=g2;{exact _F _k8 47 hc I p D q S w y f z h F c9 r j g2 f0 o9};{obtain i2|i2:=i2;{obtain f2|f2:=f2;{obtain a2|a2:=a2;{exact _F _k8 48 hc I p q S w y f x h F L d8 r c j E a2 i2 f0};{obtain e6|e6:=e6;{obtain h2|h2:=h2;{exact _F _k8 49 hc I p q S w y f z h r j c1 f0 h2};{obtain i5|i5:=i5;{obtain i4|i4:=i4;{obtain n9|n9:=n9;{exact _F _k8 50 p0 p D d1 d5 y f h F L e0 i4 E a2 i5 n9 f0};{exact _F _k8 51 hc I D S d5 f h F L c9 j i4 E c1 n9 h2 U}};{exact _F _k8 52 hc I Q q w f x h F N d8 r c j i4 E a2 i2 i5 h6}};{obtain i6|i6:=i6;{exact _F _k8 53 hc I q S w z c0 r b2 j i6 e6 i5 f2};{exact _F _k8 54 hc p D S w y f z h F c9 r j i6 E f0}}}};{exact _F _k8 55 hc I p D q S w y z h F L c9 r j E e6 i2 f0}}};{exact _F _k8 56 hc I p D q S w y f z h F d8 r j g2 f0 f2}};{exact _F _k8 57 hc p a0 D q w y f x h F N d8 r c j E c1 i2 f0}}};{exact _F _k8 58 hc I p D q S w y f x h F c9 r c j c1 f0 o9}}}
              ·exact _F _k8 59 hc I p D S w y x c8 c0 L d8 r b2 c j b5 P c7 U
             {rcases V with V|V;{obtain a6|a6:=a6;{exact _F _k8 60 hc p q S w y f z F r a6 j G E h6};{exact _F _k8 61 hc p q S w y f z F r a6 V j G E h6}};{rcases B with B|B;{exact _F _k8 62 hc I p D q S w y f z c0 L d8 r V.1 j B c7 h6};{exact _F _k8 63 hc I p D q S w y f z h c0 L c9 r V.1 j B c7 h6}}}
            ·exact _F _k8 64 hc I p D q S w y f z h F L c9 j E P c7 U
          ·obtain b8|b8:=b8
           {rcases U with U|U|U;{exact _F _k8 65 hc p a0 q S w y f h F N c5 j G u b8 P c7 U};{exact _F _k8 66 hc p Q a0 q M f z h F N d8 r j G b8 c7 U};{exact _F _k8 67 hc p a0 D q w y f z h F N c5 j G b8 P c7 U}}
           ·obtain c2|c2:=c2
            ·rcases c with c|c|c
             ·exact _F _k8 68 hc p S w y f x h c8 F r c j G O b5 b8 P c7
             ·obtain c3|c3:=c3
              ·obtain c1|c1:=c1
               ·obtain a5|a5:=a5
                ·exact _F _k8 69 a5 P
                ·obtain a2|a2:=a2
                 ·obtain d6|d6:=d6
                  {obtain j6|j6:=j6;{obtain e7|e7:=e7;{rcases U with U|U|U;{obtain b4|b4:=b4;{rcases V with V|V;{exact _F _k8 70 hc p a0 d5 h F N d8 V j b4 u a4 d6 c3 E P U};{exact _F _k8 71 hc p a0 e1 z h F N c5 V.2 j a5 b4 u c3 E P j6 U}};{obtain a6|a6:=a6;{exact _F _k8 72 hc p a0 q d5 f z F N c9 a6 j a5 u a4 d6 c3 E P};{exact _F _k8 73 hc I a0 q f z F N c9 a6 j a5 b4 u c3 e7 E j6 c2}}};{exact _F _k8 74 hc I q f x h L r c j G a5 a4 c3 a2 c1 c2 U};{exact _F _k8 75 hc p a0 f z h F N c5 j a5 b5 c3 E P j6 U}};{exact _F _k8 76 p a0 q d4 d5 N a5 c3 e7 P j6}};{exact _F _k8 77 hc I q M f x h L c j G O u d6 c3 a2 j6 c2}}
                  {obtain g4|g4:=g4;{exact _F _k8 78 x c O c3 c1 g4 c2};{rcases U with U|U|U;{obtain e7|e7:=e7;{obtain f2|f2:=f2;{obtain g9|g9:=g9;{obtain b3|b3:=b3;{exact _F _k8 79 hc I f h F L j G u d6 g9 b3 E a2 b8 g4 U};{obtain c6|c6:=c6;{rcases B with B|B;{obtain a6|a6:=a6;{exact _F _k9 0 hc p f c8 F L e0 r a6 j d6 g9 c3 b3 E a2 b8 c6};{exact _F _k9 1 hc I a0 d1 f F N e0 r a6 j B a5 d6 g9 c3 b3 E c6 P}};{obtain a6|a6:=a6;{exact _F _k9 2 hc p f c8 F L e0 r a6 j d6 g9 c3 b3 E a2 b8 c6};{exact _F _k9 3 hc I a0 d1 f F N r a6 j G B a5 g9 c3 b3 E c6 P c7}}};{exact _F _k9 4 hc I q w f h F L c5 j a5 d6 b3 E a2 c6 P U}}};{obtain h2|h2:=h2;{exact _F _k9 5 hc I f h F L r j a5 d6 e7 E a2 b8 P g4 h2 U};{exact _F _k9 6 hc I w f c0 L d8 c9 j G d6 g9 a2 g4 h2 f2 U}}};{exact _F _k9 7 hc p d4 f h c8 F L c5 j u c3 e7 a2 b8 g4 f2 U}};{exact _F _k9 8 hc I q f h L d8 j a5 u d6 e7 a2 b8 P g4 U}};{exact _F _k9 9 hc I q f x h F L c5 r c j a5 d6 c3 E a2 b8 c2 U};{exact _F _k9 10 hc I q f z x h F L c5 c j a5 d6 c3 E a2 b8 g4 U}}}
                 {obtain f4|f4:=f4;{exact _F _k9 11 hc p d4 w f x h a7 e4 F N c j u b5 f4 c3 a2 c7 c2};{obtain e9|e9:=e9;{rcases B with B|B;{exact _F _k9 12 hc I p D d1 e1 y f z c9 c5 r j B a5 e9 c1 P};{exact _F _k9 13 hc I p D d1 f z h F N c9 r j B a5 b8 e9 c1 P c7}};{rcases n with n|n|n;{exact _F _k9 14 hc p d4 f z h F N j n a5 O u b5 c3 a2 c1 P c7};{exact _F _k9 15 hc I f z h a7 F N j n a5 O u b5 c3 E a2 P c7};{rcases V with V|V;{exact _F _k9 16 hc p q z x h F N r c V j n a5 u c3 E a2 e9 P c7};{obtain b4|b4:=b4;{obtain a6|a6:=a6;{exact _F _k9 17 hc p q z x e4 F N c a6 V.1 j a8 a5 u c3 E a2 b8 e9 c7};{obtain d9|d9:=d9;{obtain b2|b2:=b2;{exact _F _k9 18 hc f z h F N b2 j a8 a5 O u b5 f4 a2 b8 c7};{exact _F _k9 19 hc I q z x b2 c a6 V.2 j a5 O b4 u c3 d9 c2}};{exact _F _k9 20 hc I z F r a6 V.2 j n a5 c3 d9 E e9 c2}}};{exact _F _k9 21 hc I f z x h r c V.1 j n a5 b4 b5 c3 c2}}}}}}
               ·exact _F _k9 22 hc I D w f x h e4 F L c9 r c j b5 c3 b8 c1 c7 c2
              ·rcases K with K|K|K
               ·exact _F _k9 23 K c3
               {rcases B with B|B;{exact _F _k9 24 hc D d1 M e1 y f z h F N c9 r K.1 j B c3 b8 P c7};{exact _F _k9 25 hc D d1 M e1 f z x h F L d8 r c K.1 j B c3 b8 P c7}}
               {rcases U with U|U|U;{obtain d7|d7:=d7;{obtain b3|b3:=b3;{obtain a9|a9:=a9;{obtain e5|e5:=e5;{exact _F _k9 26 hc f h F N c5 r K.2 j b5 d7 a9 b3 b8 e5 c7 U};{exact _F _k9 27 Q a0 z x N c O d7 a9 b3 e5 c2}};{exact _F _k9 28 hc Q D q f x h L r c j G O d7 a9 b3 b8 c2}};{obtain d6|d6:=d6;{exact _F _k9 29 p Q a0 M y x N c O d6 d7 c2};{obtain e9|e9:=e9;{exact _F _k9 30 f K.1 e9};{rcases n with n|n|n;{exact _F _k9 31 hc I w y f x h F r c j n b5 c3 b3 E P};{exact _F _k9 32 hc I M y f x h F r c K.2 j n b5 c3 E P};{rcases B with B|B;{exact _F _k9 33 hc y h c8 F r K.2 j n B b5 c3 E e9 P U};{exact _F _k9 34 hc D w y h F L r K.2 j n B b5 d6 c3 b3 E e9 P U}}}}}};{obtain f2|f2:=f2;{obtain a1|a1:=a1;{exact _F _k9 35 hc D q y f h L a1 j G u d7 c3 b8 P c7 f2 U};{rcases B with B|B;{rcases n with n|n|n;{exact _F _k9 36 hc I S y f x h F c j a8 n u b5 d7 c3 E b8 c7};{exact _F _k9 37 hc d4 y f x h F c j n u b5 d7 c3 E P};{exact _F _k9 38 hc y a7 c0 a1 K.2 j n B u b5 d7 c3 P f2 U}};{exact _F _k9 39 hc D d5 y c0 c9 a1 K.1 K.2 j B u b5 d7 c3 P f2 U}}};{exact _F _k9 40 hc I D d4 d5 y f h F c5 r j b5 d7 c3 P f2 U}}};{exact _F _k9 41 hc I Q q M y f x h r c j G c2 U};{exact _F _k9 42 hc D q w y f x h a7 F N e0 c9 c j c3 E P c7 U}}
             ·exact _F _k9 43 hc p d4 w y f x h c8 e4 c j G O u b5 P
            ·rcases U with U|U|U
             {obtain e9|e9:=e9;{rcases V with V|V;{exact _F _k9 44 p d1 S f h F V G E b8 e9 c7 c2 U};{exact _F _k9 45 I p d1 S e1 f h F V.2 G E e9 c2 U}};{rcases n with n|n|n;{exact _F _k9 46 hc I p S w y f z h F j n u b5 E b8 c7 c2};{exact _F _k9 47 hc I p a0 y f z h a7 c8 F N j n u b5 E c7 c2};{exact _F _k9 48 hc I p S w e1 y h a7 F r j n b5 E e9 c2 U}}}
             ·obtain i0|i0:=i0
              ·rcases c with c|c|c
               ·exact _F _k9 49 hc I D M f x h c8 F L c5 c j u b5 b8 c7 U
               ·obtain a9|a9:=a9
                {obtain a1|a1:=a1;{exact _F _k9 50 hc p D q M f z h F N d8 r a1 j a9 b8 c7 c2 U};{rcases B with B|B;{obtain a6|a6:=a6;{exact _F _k9 51 hc p q M y f z F N c9 a6 j u a9 E b8 c7 c2 U};{exact _F _k9 52 hc I D w y f z c8 c9 r a6 a1 j B b5 U}};{rcases n with n|n|n;{exact _F _k9 53 hc p a0 y f z h c8 F N r j n b5 a9 c7 c2 U};{exact _F _k9 54 hc f z h c8 F r j n b5 E U};{obtain a2|a2:=a2;{exact _F _k9 55 hc I p q S w y f z d8 c5 r a1 j B a2 U i0};{obtain b3|b3:=b3;{exact _F _k9 56 hc q S f z x h F N c9 r c j n B a9 b3 a2 c7 U i0};{obtain a5|a5:=a5;{exact _F _k9 57 a5 c2};{exact _F _k9 58 hc I q w f z x h r c a1 j n B a5 b5 b3 U}}}}}}}
                {rcases K with K|K|K;{exact _F _k9 59 p K a9};{rcases V with V|V;{exact _F _k9 60 hc p D d1 M f z x h F L r c V K.1 j G E b8 c7 U};{exact _F _k9 61 hc p D f z x h F N e0 c5 r c V.2 K.1 K.2 j a9 E c7 U}};{obtain e2|e2:=e2;{exact _F _k9 62 K.1 e2};{obtain h6|h6:=h6;{obtain a5|a5:=a5;{exact _F _k9 63 a5 c2};{obtain f2|f2:=f2;{obtain a1|a1:=a1;{exact _F _k9 64 hc p D q y f x h L r c a1 j G a5 b8 c7 f2 U};{exact _F _k9 65 hc Q D q y z c0 N c9 r a1 K.1 j e2 a5 a9 c7 f2 U}};{exact _F _k9 66 hc Q D q S y f x h F c5 r c j a5 a9 h6 f2 U}}};{obtain a1|a1:=a1;{exact _F _k9 67 hc p a0 D q S M y f x h F N c5 r c a1 j c7 h6};{rcases B with B|B;{exact _F _k9 68 hc p D M w y f z c9 c5 r a1 K.2 j B b5 a9 h6};{exact _F _k9 69 hc p D q S w y f z c9 c5 r a1 j B a9 U}}}}}}
               ·exact _F _k9 70 hc D S d4 y f x c8 e4 F N c5 c j u b5 b8 c7 U
              {obtain f4|f4:=f4;{exact _F _k9 71 hc p D w y f z h a7 c8 e4 c5 r j b5 f4 i0};{obtain e2|e2:=e2;{rcases B with B|B;{exact _F _k9 72 hc p d1 M e1 y f z h e4 F N d8 r j B e2 c7 U i0};{exact _F _k9 73 hc p d1 w y f z h F N e0 c9 r j B e2 b8 c7 i0}};{obtain a1|a1:=a1;{exact _F _k9 74 hc p D q M f z h F L d8 r a1 j b5 b8 c7 i0};{rcases n with n|n|n;{exact _F _k9 75 hc I p S y f z h c8 F j n u b5 E b8 c7 i0};{exact _F _k9 76 hc I p S d4 y f z h c8 F r j n b5 E i0};{obtain e5|e5:=e5;{exact _F _k9 77 hc I D q S w f z h F L c9 r j n e2 e5 c7 i0};{rcases B with B|B;{exact _F _k9 78 hc I p D M y f z h c8 N c5 r j n B f4 e5 i0};{exact _F _k9 79 hc p D w y f z h N d8 c9 r a1 j B b5 f4 e5 i0}}}}}}}
             ·exact _F _k10 0 hc p D q M w y f z h a7 F N e0 j E c7 c2 U
       ·exact _F _k10 1 p S j a8
       ·rcases c with c|c|c
        ·exact _F _k10 2 hc A p D q S w f x h L c j a8 G O u a4
        ·rcases n with n|n|n
         ·exact _F _k10 3 hc A p Q q S w f x h r c j a8 n O
         ·exact _F _k10 4 hc A p Q q d4 w f x h F r c j n O E
         ·obtain c4|c4|c4:=c4
          {rcases P with P|P;{exact _F _k10 5 hc I Q q M f x h r c j G c4 O P};{obtain b5|b5:=b5;{exact _F _k10 6 hc p q S w e1 f x h a7 f1 r c j n c4 O b5};{rcases V with V|V;{exact _F _k10 7 hc I p q S w f x h F r c V j n G c4 E P};{obtain a6|a6:=a6;{exact _F _k10 8 hc I p q S w f x F r c a6 j G c4 E P};{rcases B with B|B;{exact _F _k10 9 hc I p f x c8 r c a6 V.2 j n B c4 u b5};{exact _F _k10 10 hc I p q S w f x r c a6 V.1 j n B c4 u b5}}}}}}
          ·exact _F _k10 11 p a8 c4
          ·obtain b5|b5:=b5
           ·exact _F _k10 12 hc A p q d4 w e1 f x h a7 f1 r c n c4 O b5
           ·obtain a3|a3:=a3
            ·obtain b2|b2:=b2
             ·exact _F _k10 13 hc A p D q S w f x h L r b2 c j a8 O a3
             ·obtain e2|e2:=e2
              {rcases K with K|K|K;{rcases B with B|B;{exact _F _k10 14 hc A p D w f x h c8 c9 r c K j B e2 u};{exact _F _k10 15 hc A p S w f x h r c K j n G B e2 u}};{rcases P with P|P;{exact _F _k10 16 hc A Q D b6 M w f x h L c K.2 j n O u P a3};{obtain a6|a6:=a6;{exact _F _k10 17 hc A p D b6 w f x F L r c a6 K.2 j n c4 E P a3};{rcases B with B|B;{exact _F _k10 18 hc A p D d1 w e1 f x h L e0 r c K.1 j B c4 P a3};{rcases U with U|U|U;{exact _F _k10 19 hc A p d1 S w f r a6 K.1 j n B P U};{exact _F _k10 20 hc A p a0 D w f x r b2 c a6 K.1 K.2 j B c4 U};{exact _F _k10 21 hc A p D S w f x L b2 c a6 K.1 j B P a3 U}}}}};{exact _F _k10 22 K.1 e2}}
              {obtain a6|a6:=a6;{rcases K with K|K|K;{exact _F _k10 23 hc A p q S w f x h F r c a6 K j G u E};{exact _F _k10 24 hc A p D b6 w f x h F L r c a6 K.2 j n c4 u E a3};{exact _F _k10 25 hc A p D q S w f x h F L r c a6 K.1 j n u E a3}};{rcases V with V|V;{rcases K with K|K|K;{exact _F _k10 26 hc A p q b6 S w f x F r b2 c a6 V K j u E};{rcases P with P|P;{exact _F _k10 27 hc A Q D b6 w f x F L b2 c a6 V K.2 j O u E P a3};{rcases U with U|U|U;{exact _F _k10 28 hc A p S w f h F r a6 V K.1 K.2 j n E P U};{exact _F _k10 29 hc A p a0 D b6 w f x h F r c V K.2 j n c4 E U};{exact _F _k10 30 hc A p D b6 S w f x F L b2 c a6 V K.2 j c4 E a3 U}}};{exact _F _k10 31 hc A p D q w f x F L r b2 c a6 V K.1 j c4 u E a3}};{obtain c2|c2:=c2;{obtain d3|d3:=d3;{rcases B with B|B;{exact _F _k10 32 hc I M f x c8 r b2 c a6 j B e2 u b5 d3};{exact _F _k10 33 hc I p q w f x r b2 c a6 V.1 j B e2 u d3}};{exact _F _k10 34 hc A Q D d1 w f x h L r c V.1 n G e2 c4 d3 a3 c2}};{rcases U with U|U|U;{exact _F _k10 35 hc A p a0 D d1 M w f h a7 r V.1 j n e2 c2 U};{rcases B with B|B;{exact _F _k10 36 hc A p M w e1 f x h r c j n B c4 b5 U};{exact _F _k10 37 hc A p q M w f x h r c V.1 j n B c4 b5 U}};{exact _F _k10 38 hc A Q D q M w f x h L e0 c V.1 j n e2 c4 a3 U}}}}}
            {rcases V with V|V;{obtain j0|j0:=j0;{exact _F _k10 39 hc A p a0 q M w f x h N c V j n c4 O u a3 j0};{rcases K with K|K|K;{exact _F _k10 40 hc A p a0 q M f x h F N c V K j n G u E a3};{obtain i3|i3:=i3;{rcases U with U|U|U;{exact _F _k10 41 hc A p a0 d1 b6 w f h F N j a8 n c4 u i3 E a3 U};{exact _F _k10 42 hc A p a0 b6 M f x h F N r c V K.2 j n c4 E a3 U};{exact _F _k10 43 hc A p b6 M w f x h F c j n c4 i3 E U}};{exact _F _k10 44 hc A p a0 M f x h F N r c V K.1 K.2 j a8 n i3 E a3}};{exact _F _k10 45 hc A p a0 q M f x h F N r c V K.1 j n c4 E a3 j0}}};{obtain f9|f9:=f9;{exact _F _k10 46 hc A p Q a0 q M f x h a7 N r c j n f9 a3};{obtain b4|b4:=b4;{obtain j1|j1:=j1;{rcases P with P|P;{exact _F _k10 47 hc A Q q M x h c j n G O b4 u j1 P};{rcases U with U|U|U;{exact _F _k10 48 p a0 e1 h F N V.2 j n b4 E P a3 U};{exact _F _k10 49 hc A p a0 q M x h F N e0 r c V.2 j c4 b4 E j1 a3 U};{exact _F _k10 50 hc A p a0 q M x h N e0 c V.1 j c4 b4 b5 j1 P a3 U}}};{obtain c6|c6:=c6;{obtain l1|l1:=l1;{exact _F _k10 51 hc A p d1 f x h F r c V.2 a8 G c4 E l1 j1 c6};{rcases B with B|B;{exact _F _k10 52 A p Q M x c V.2 B O l1 j1};{exact _F _k10 53 A p Q M w f x h F c V.2 G B O E l1 j1}}};{exact _F _k10 54 hc A p a0 D q M f x h F N e0 r c V.2 j b4 E c6 a3}}};{exact _F _k10 55 hc A p Q a0 q d4 M x h N e0 r c V.1 j n b4 f9 a3}}}}
        ·exact _F _k10 56 hc A p Q S d4 w f x h f1 r c j a8 G O
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
section
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 16507500 in
theorem K7f {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (j:0<=i)
  (e4:0<=b)
  (b0:0<=i-b)
  (G:0<= -i+e)
  (a4:0<=1-e)
  (c2:0<=H)
  (a8:0<=1-i-H)
  (d0:0<= -2*d+o)
  (q:0<=1+2*d-o)
  (c4:0<=g)
  (K:0<=a)
  (c6:0<= -a-2*d+3*o+i)
  (S:0<=Z)
  (c7:0<=1-Z)
  (Q:0<=a-Z)
  (l3:0<=m)
  (b8:0<=2*o+4*g-m)
  (E:0<=k+2*i-m)
  (l4:0<=s)
  (r:0<=t)
  (N:0<=k+3*i+T)
  (a3:0<=1+4*T+C)
  (l6:0<= -l+2*s-o)
  (g0:0<=2*a+2*i+4*R+m)
  (l8:0<=k+2*i)
  (l7:0<=1+2*d+i)
  (l9:0<=1+2*o+i)
  (m0:0<=a+i+2*R+m)
  (g1:0<= -d+o-Z+i)
  (l5:0<=15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (g2:0<=l+2*a-o-2*t+2*J)
  (g3:0<= -l-2*a+o+2*t-2*J)
  (b1:0<= -k+2*a-4*H+2*W)
  (a2:0<=k-2*a+4*H-2*W)
  (e1:0<=10*k-2*l-10*s+3*a+6*d-2*o-Z+34*i-2*b+4*t+H+2*v)
  (U:0<=10*k-7*l-s+4*a+9*d-7*o-2*Z+39*i-6*b+10*t+5*v)
  (z:0<=3*k-l-3*s+2*a+2*d-3*Z+13*i-b+6*t+3*v)
  (M:0<=11*k-16*s+4*a+8*d-2*Z+40*i-4*b+8*t+4*v)
  (p:0<=2+t+v-g)
  (c:0<= -s\/0<=l-2*s+o)
  (a0:0<=a+3*i-C\/0<=4*i-e+4*m-C\/0<=2*a+2*d-3*o+2*i+2*m-C)
  (n:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m)
  (h:0<=2*o+4*g-3*m\/0<=a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
  (B:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o)
  (u:0<= -b\/0<= -m\/0<= -1+k+2*i-m)
  (c8:0<=a-i+e-m\/0<= -2-a+i-e+m)
  (A:0<= -s\/0<= -s-t-R\/0<= -s-T-g)
  (f1:0<= -s\/0<= -4*s-4*t+C\/0<= -4*s+2*d-o-4*T)
  (f:0<=2*a+2*d-2*o+2*R+2*g\/0<=2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (d3:0<= -g\/0<=a+2*d-i+4*g+e-m)
  (w:0<= -b\/0<=a-m\/0<=k+Z-m)
  (P:0<=a-i+e-m\/0<=k-Z+i+e-m)
  (L:0<=t-g\/0<= -2-t+g)
  (h0:0<= -R+T\/0<= -4+R-T)
  (D:0<= -4-v\/0<=v)
  (c9:0<= -W\/0<= -2+W)
  (h1:0<= -k-2*Z\/0<= -4+k+2*Z)
  (d5:0<= -k\/0<= -2+k)
  (f2:0<= -1-d\/0<=d)
  (I:0<= -a+Z\/0<= -2+a-Z)
  (i3:0<= -4+R-T-2*W\/0<= -R+T+2*W)
  (a1:0<= -H\/0<= -1+H)
  (b4:0<= -1-R\/0<=R)
  (x:0<= -Z\/0<= -1+Z)
  (d4:0<= -a\/0<= -1+a)
  (b9:0<= -4-4*d+R-T\/0<=4*d-R+T)
  (b7:0<=2*d-o\/0<= -1-2*d+o)
  (F:0<= -i\/0<= -1+i)
  (d6:0<= -e\/0<= -1+e)
  (V:0<= -d\/0<= -1+d)
  (h2:0<= -2-R\/0<=1+R)
  (h3:0<=2-a+Z\/0<= -4+a-Z)
  (d2:0<=2+a-i+e-m\/0<= -4-a+i-e+m)
  (a6:0<=2*g-W\/0<= -2-2*g+W)
  (h4:0<= -2*d-W\/0<= -2+2*d+W)
  (e6:0<= -4*d+R-T\/0<= -4+4*d-R+T)
  (g4:0<= -4-2*t-v+2*g\/0<=2*t+v-2*g)
  (f3:0<= -2-k-2*J\/0<=k+2*J)
  (h5:0<= -k+l-o\/0<= -2+k-l+o)
  (O:0<= -v\/0<= -4+v)
  (y:0<= -t\/0<= -1+t)
  (i4:0<= -k-2*Z+R-T\/0<= -4+k+2*Z-R+T)
  (g5:0<= -k-2*Z+2*W\/0<= -4+k+2*Z-2*W)
  (e5:0<=4+a-i+e-m\/0<= -6-a+i-e+m)
  (a7:0<= -k-2*Z+4*g\/0<= -4+k+2*Z-4*g)
  (h6:0<= -R+T+4*g\/0<= -4+R-T-4*g)
  (c1:0<=6+a-i+e-m\/0<= -8-a+i-e+m)
  (g6:0<= -4-4*d+2*W\/0<=4*d-2*W)
  (b5:0<= -4*d-v\/0<= -4+4*d+v)
  (i5:0<= -R+T-v+2*W\/0<= -4+R-T+v-2*W)
  (e7:0<= -d-H\/0<= -1+d+H)
  (i6:0<= -a+Z+2*H\/0<= -2+a-Z-2*H)
  (i7:0<=k-2*d+2*J\/0<= -2-k+2*d-2*J)
  (b6:0<=10+a-i+e-m\/0<= -12-a+i-e+m)
  (b2:0<= -2+a+Z\/0<= -a-Z)
  (e2:0<=R-T-4*g\/0<= -4-R+T+4*g)
  (g8:0<= -4-k-2*Z+4*g\/0<=k+2*Z-4*g)
  (f4:0<=i-t\/0<= -1-i+t)
  (h7:0<= -t+e\/0<= -1+t-e)
  (e8:0<=14+a-i+e-m\/0<= -16-a+i-e+m)
  (g9:0<= -d-R\/0<= -1+d+R)
  (a9:0<=8+a-i+e-m\/0<= -10-a+i-e+m)
  (d7:0<=a-d\/0<= -1-a+d)
  (a5:0<= -1-a-R\/0<=a+R)
  (i8:0<= -d+Z\/0<= -1+d-Z)
  (i9:0<= -4-k-2*Z-4*R\/0<=k+2*Z+4*R)
  (b3:0<=12+a-i+e-m\/0<= -14-a+i-e+m)
  (c5:0<= -4*i-v\/0<= -4+4*i+v)
  (d8:0<= -2*d+W\/0<= -2+2*d-W)
  (j0:0<=2-d\/0<= -3+d)
  (j1:0<= -k-2*Z-4*R\/0<= -4+k+2*Z+4*R)
  (j2:0<= -1-i-R\/0<=i+R)
  (d9:0<= -2+k-2*d-2*R+2*J\/0<= -k+2*d+2*R-2*J)
  (j3:0<= -2+k+2*J\/0<= -k-2*J)
  (e9:0<= -1+d-t\/0<= -d+t)
  (j4:0<= -4-4*d+4*g\/0<=4*d-4*g)
  (f5:0<=16+a-i+e-m\/0<= -18-a+i-e+m)
  (f0:0<= -4+k-2*Z-4*g\/0<= -k+2*Z+4*g)
  (c0:0<= -4+4*g-2*W\/0<= -4*g+2*W)
  (j5:0<= -2*k-4*Z+4*g+2*W\/0<= -4+2*k+4*Z-4*g-2*W)
  (h8:0<= -1+a-i\/0<= -a+i)
  (j6:0<= -4*d+4*R+2*W\/0<= -4+4*d-4*R-2*W)
  (j7:0<= -3*d+o\/0<= -1+3*d-o)
  (j8:0<= -4-4*d+4*R-4*g+4*W\/0<=4*d-4*R+4*g-4*W)
  (j9:0<=4*d-5*R+T-v\/0<= -4-4*d+5*R-T+v)
  (f6:0<= -4-4*R-2*W\/0<=4*R+2*W)
  (h9:0<= -4+a-3*Z\/0<=2-a+3*Z)
  (k0:0<= -4*d-2*t-2*v+2*g\/0<= -4+4*d+2*t+2*v-2*g)
  (f7:0<=4-4*d\/0<= -8+4*d)
  (k1:0<= -4*d+4*H\/0<= -4+4*d-4*H)
  (k2:0<=2*a-8*d-2*Z\/0<= -4-2*a+8*d+2*Z)
  (e3:0<=4*v-2*W\/0<= -4-4*v+2*W)
  (c3:0<=4*a+4*R+4*v\/0<= -4-4*a-4*R-4*v)
  (k3:0<= -4-2*t-2*v+2*g\/0<=2*t+2*v-2*g)
  (k4:0<= -5*R+T\/0<= -4+5*R-T)
  (k5:0<= -4+4*d+4*v-2*W\/0<= -4*d-4*v+2*W)
  (k6:0<=i-2*t\/0<= -1-i+2*t)
  (g7:0<= -4*d-v+4*g\/0<= -4+4*d+v-4*g)
  (k7:0<= -4-6*t-2*v+2*g\/0<=6*t+2*v-2*g)
  (f8:0<=4*t+4*R+4*v\/0<= -4-4*t-4*R-4*v)
  (d1:0<= -4*R-4*g\/0<= -4+4*R+4*g)
  (k8:0<= -1+d+i-2*t\/0<= -d-i+2*t)
  (k9:0<= -4-4*d-3*R-T\/0<=4*d+3*R+T)
  (i0:0<= -2*a-R\/0<= -1+2*a+R)
  (l0:0<= -4-4*d-4*J+2*W\/0<=4*d+4*J-2*W)
  (l1:0<= -a-R\/0<= -1+a+R)
  (l2:0<= -4+4*o+4*v-2*W\/0<= -4*o-4*v+2*W)
  (f9:0<= -2+3*d-o\/0<=1-3*d+o)
  (i1:0<= -4*R-8*g+2*W\/0<= -4+4*R+8*g-2*W)
  (e0:0<=4*R+4*v\/0<= -4-4*R-4*v)
  (i2:0<= -3*R-T-8*g\/0<= -4+3*R+T+8*g) :
    0<=13*k-20*s+6*a+12*d-4*Z+52*i-8*b+16*t+8*v:=by
 by_contra! hneg
 have hc:13*k-20*s+6*a+12*d-4*Z+52*i-8*b+16*t+8*v<= -1:=by clear * - hneg;omega
 let _F := fun {cs} (h:FQ.YKv 22 cs=true) (idx:Nat) => @FQ.f22 k l s a d o Z i b t R H T v g e m C J W 0 0 cs h idx
 rcases D with D|D
 ·obtain c9|c9:=c9
  {obtain f2|f2:=f2;{exact _F _k10 57 hc b0 G a4 c2 q c6 Q l3 b8 b1 M p D c9 f2};{rcases A with A|A|A;{exact _F _k10 58 hc j b0 c4 Q l3 E M p A D f2};{exact _F _k10 59 hc b0 q c4 E g0 l8 g1 M p A D f2};{obtain a0|a0|a0:=a0;{exact _F _k10 60 hc b0 q c4 Q a3 g1 M p a0 A D f2};{obtain f1|f1|f1:=f1;{exact _F _k10 61 hc j b0 c4 Q N M p A f1 D f2};{exact _F _k10 62 hc b0 G a4 c2 q c4 c7 b8 E b1 M p a0 f1 D c9};{rcases c with c|c;{exact _F _k10 63 hc j b0 c4 Q N g1 M p c f1 D f2};{obtain c8|c8:=c8;{exact _F _k10 64 hc b0 a4 q c4 Q N a3 U z p c a0 c8 f1 D};{rcases P with P|P;{exact _F _k10 65 c8 P};{rcases x with x|x;{exact _F _k10 66 hc c2 c4 b1 U p c D c9 x};{rcases I with I|I;{exact _F _k10 67 hc b0 a4 c2 q b8 a3 b1 z p c a0 c8 f1 P D c9 I x};{rcases B with B|B|B;{obtain d2|d2:=d2;{exact _F _k10 68 hc j b0 q b8 a3 z p c a0 B f1 P D x d2};{exact _F _k10 69 hc b0 G c2 q c4 c7 b8 b1 M p B D c9 d2}};{exact _F _k10 70 hc b0 G c2 a8 c4 c7 b8 a3 b1 M p a0 B.2 A D c9 I};{exact _F _k10 71 hc c2 c7 b1 U p c B.1 D c9}}}}}}}};{exact _F _k10 72 hc b0 c4 Q b8 E a3 g1 M p a0 A D f2}}}}
  {rcases A with A|A|A;{rcases B with B|B|B;{obtain d5|d5:=d5;{exact _F _k10 73 hc b0 G a8 c4 Q l4 a2 M p B D c9 d5};{exact _F _k10 74 hc j b0 q c4 K c6 Q p A D d5}};{exact _F _k10 75 hc b0 a8 c4 K l3 b8 g1 a2 M p B.2 A D c9};{exact _F _k10 76 hc e4 b0 q K Q l7 l5 p B.1 A D}};{exact _F _k10 77 hc e4 b0 a8 q c4 c6 E l4 m0 g1 a2 p A D c9};{rcases c with c|c;{obtain d5|d5:=d5;{exact _F _k10 78 hc b0 a8 c4 K Q l4 a2 M p D c9 d5};{exact _F _k10 79 hc e4 b0 q c4 K Q l9 p c D d5}};{obtain a0|a0|a0:=a0;{exact _F _k11 0 hc e4 b0 a8 q c4 Q a3 a2 U z p c a0 A D c9};{obtain c8|c8:=c8;{exact _F _k11 1 hc b0 a4 q c4 Q a3 U z M p c a0 c8 A D};{rcases h with h|h;{exact _F _k11 2 hc e4 b0 G q c4 K Q a3 M p a0 h c8 A D};{rcases f with f|f;{exact _F _k11 3 hc e4 b0 G K N a3 U z M p c a0 h.2 c8 A f D};{exact _F _k11 4 hc e4 b0 G K Q a3 M p a0 h.2 c8 A f D}}}};{exact _F _k11 5 hc b0 a8 q c4 K b8 E a3 a2 U z p c a0 A D c9}}}}
 ·rcases c with c|c
  {rcases F with F|F;{obtain d5|d5:=d5;{exact _F _k11 6 hc b0 q Q l4 r g1 M D d5 F};{exact _F _k11 7 hc e4 b0 q K c6 Q r c D d5}};{exact _F _k11 8 hc b0 q K c6 Q l3 E r c D F}}
  ·rcases A with A|A|A
   ·exact _F _k11 9 hc e4 b0 q Q r U z M c A D
   ·exact _F _k11 10 hc b0 q Q E r g0 U z M c A D
   ·obtain a0|a0|a0:=a0
    ·exact _F _k11 11 hc b0 q c4 Q r a3 U z M c a0 A D
    ·obtain c8|c8:=c8
     ·exact _F _k11 12 hc b0 a4 q c4 Q r a3 U z M c a0 c8 A D
     ·obtain h1|h1:=h1
      ·exact _F _k11 13 hc Q r U c D h1
      ·rcases h with h|h
       ·exact _F _k11 14 hc e4 b0 G q Q r N a3 M a0 h c8 A D h1
       ·rcases n with n|n
        ·exact _F _k11 15 hc e4 b0 G q Q E r M c n c8 D h1
        ·obtain h0|h0:=h0
         ·exact _F _k11 16 hc j b0 G q c4 K Q b8 E r g0 c8 A h0 D
         ·rcases w with w|w|w
          ·obtain d2|d2:=d2
           ·exact _F _k11 17 hc j a4 q c7 E r a3 M c a0 n h.2 w h0 D d2
           ·rcases L with L|L
            {rcases f with f|f;{exact _F _k11 18 hc j G K Q U z M c n h.2 f w L D d2};{exact _F _k11 19 hc j G K Q M c n h.2 f w L D d2}}
            ·obtain g4|g4:=g4
             ·obtain e5|e5:=e5
              ·exact _F _k11 20 hc j a4 q c6 S E r z c n w L D e5
              ·obtain b9|b9:=b9
               ·obtain h4|h4:=h4
                ·exact _F _k11 21 hc c2 q r b1 U z c w D h4
                ·rcases O with O|O
                 ·rcases V with V|V
                  {obtain h3|h3:=h3;{obtain i3|i3:=i3;{exact _F _k11 22 hc G a4 c2 q N a3 b1 e1 z p c a0 h.2 w i3 V h3 h4 O};{rcases y with y|y;{exact _F _k11 23 hc G a8 q S E a2 z c h.1 A w L i3 V h3 O y e5};{obtain f3|f3:=f3;{obtain b2|b2:=b2;{exact _F _k11 24 hc j q b8 U z p c n w V y b2};{rcases F with F|F;{obtain a7|a7:=a7;{exact _F _k11 25 hc q S g2 U z p c w F f3 O a7 b2};{exact _F _k11 26 hc j q K b8 z c n w V a7 b2}};{exact _F _k11 27 hc q S z M c w F V b2}}};{exact _F _k11 28 hc j q K Q E g3 c n w L D V f3 y}}}};{exact _F _k11 29 hc a8 q c6 S b8 a2 U p c n w V h3 h4 O}}
                  ·obtain b4|b4:=b4
                   ·obtain b2|b2:=b2
                    {rcases x with x|x;{obtain a5|a5:=a5;{obtain h5|h5:=h5;{rcases B with B|B|B;{obtain a9|a9:=a9;{exact _F _k11 30 a3 a0 B b9 V a9 a5};{rcases y with y|y;{rcases f with f|f;{exact _F _k11 31 j G b8 a3 p a0 h.2 f x b9 O y b2 a9};{exact _F _k11 32 hc G S b8 a3 z p c a0 h.2 B f w b9 h5 O y a9}};{rcases f with f|f;{exact _F _k11 33 hc j d0 N U p c n h.2 A f w x V y};{exact _F _k11 34 hc j G N U p c n h.2 A f w x y b2}}}};{exact _F _k11 35 r B.1 L};{rcases y with y|y;{rcases f with f|f;{exact _F _k11 36 p B.2 f V O y a5};{exact _F _k11 37 hc G N p c n h.2 B.2 f w x b9 V O y b2 a5}};{rcases f with f|f;{exact _F _k11 38 hc j N U p c n h.2 B.2 A f w x V O a5};{exact _F _k11 39 hc j G N U p c n h.2 A f w x y b2}}}};{rcases f with f|f;{exact _F _k11 40 hc j q N p c f w x b9 h5 O b2 a5};{exact _F _k11 41 hc j G q N p c n h.2 f w x b9 h5 O b2 a5}}};{exact _F _k11 42 hc j q r N U p c n h.2 w x b9 V O a5}};{rcases P with P|P;{exact _F _k11 43 P d2};{obtain c1|c1:=c1;{exact _F _k11 44 hc j a4 q c7 N a3 U p c a0 n h.2 w b9 V O c1};{rcases f with f|f;{rcases y with y|y;{exact _F _k11 45 hc G q b8 N a3 z p c a0 h.2 f w x b9 O y c1};{exact _F _k11 46 hc j E U z p c n h.2 f w V y}};{exact _F _k11 47 hc j q Q N z p c n h.2 A f w P x b9 O}}}}}
                    {obtain a9|a9:=a9;{rcases F with F|F;{exact _F _k11 48 hc a4 S E z c h.1 w L b4 F V O b2 a9};{exact _F _k11 49 hc a4 K r M c n w L D F V b2 a9}};{obtain g9|g9:=g9;{obtain i7|i7:=i7;{exact _F _k11 50 hc j G q K E g3 c h.1 w L D i7 b2 g9 a9};{rcases F with F|F;{rcases y with y|y;{exact _F _k11 51 hc G q S N a3 g2 z p c a0 h.2 w b9 F O y i7 b2};{obtain a7|a7:=a7;{exact _F _k11 52 hc K S N p A w F V y a7};{rcases f with f|f;{exact _F _k11 53 hc j d0 z c n h.2 f w V a7 b2};{obtain j4|j4:=j4;{exact _F _k11 54 hc j G K M p c n h.2 f w O a7 b2 j4};{exact _F _k11 55 G d0 S a3 a0 f L b9 F y b2 g9 j4}}}}};{rcases B with B|B|B;{exact _F _k11 56 G B F};{exact _F _k11 57 r B.1 L};{obtain g8|g8:=g8;{exact _F _k11 58 hc G c2 a8 K S E a3 p a0 A w V O g8 a9};{obtain j2|j2:=j2;{rcases f with f|f;{exact _F _k11 59 hc K p c n h.2 B.1 B.2 f w F V O b2 g8};{exact _F _k11 60 hc G a8 K e1 p c n h.2 B.2 f w F O b2 g8 j2}};{exact _F _k11 61 hc G a4 q K p c n h.2 w O b2 g8 g9 a9 j2}}}}}};{exact _F _k11 62 hc j G q K N a3 M p c a0 n h.2 w b9 O b2 g9}}}
                   ·exact _F _k11 63 hc j q K Q E N p c n h.2 w b4 b9 V O
                 ·obtain f5|f5:=f5
                  ·exact _F _k11 64 hc j a4 q Q r U z M c n w g4 O f5
                  ·obtain d3|d3:=d3
                   ·exact _F _k11 65 r d3 L
                   ·rcases P with P|P
                    ·exact _F _k11 66 P f5
                    ·rcases x with x|x
                     ·obtain a7|a7:=a7
                      {rcases V with V|V;{rcases F with F|F;{obtain d4|d4:=d4;{obtain j1|j1:=j1;{exact _F _k11 67 hc q S E U z c h.1 w d4 F a7 j1};{exact _F _k11 68 hc j q K S E z c n h.2 w V j1}};{rcases I with I|I;{exact _F _k11 69 I x d4};{obtain i9|i9:=i9;{exact _F _k11 70 hc q c6 S E r p c n h.1 w F a7 i9};{exact _F _k11 71 hc j q S E r p c n h.2 w I V i9}}}};{obtain h8|h8:=h8;{rcases f with f|f;{exact _F _k11 72 hc E r U z p c n h.2 f w x F h8};{exact _F _k11 73 hc G r U M p c n h.2 f w x F h8}};{exact _F _k11 74 hc q S z M c w F V h8}}};{rcases F with F|F;{obtain d4|d4:=d4;{obtain j9|j9:=j9;{exact _F _k11 75 hc S E N z p c h.1 A w d4 F V a7 j9};{exact _F _k11 76 hc j q K S E r N z c n h.2 w V j9}};{exact _F _k11 77 hc S E r p c n w d4 F V a7}};{rcases B with B|B|B;{exact _F _k11 78 G B F};{exact _F _k11 79 r B.1 L};{rcases I with I|I;{obtain i5|i5:=i5;{exact _F _k12 0 hc a4 a8 K S a2 M p h.1 B.2 A d3 w F V a7 i5};{exact _F _k12 1 hc a4 c2 q r a3 b1 e1 c a0 h.2 A w P I i5}};{exact _F _k12 2 hc S r M p w I F V a7}}}}}
                      ·rcases V with V|V
                       ·exact _F _k12 3 hc j a4 q b8 z c n d3 w x V a7
                       ·rcases f with f|f
                        {obtain f7|f7:=f7;{obtain k2|k2:=k2;{rcases y with y|y;{rcases B with B|B|B;{obtain c3|c3:=c3;{exact _F _k12 4 hc j E r U p c n h.2 f w x a7 c3};{exact _F _k12 5 hc G S E g0 z p c B f w y c3}};{exact _F _k12 6 r B.1 L};{exact _F _k12 7 hc j r U p c n h.2 B.2 f w x V a7}};{exact _F _k12 8 hc j b8 U p c n h.2 f w x V y k2}};{exact _F _k12 9 hc j d0 z c n h.2 f w x a7 f7 k2}};{exact _F _k12 10 hc j d0 r N U p c n h.2 A f w x f7}}
                        {obtain k3|k3:=k3;{obtain f4|f4:=f4;{rcases I with I|I;{rcases F with F|F;{obtain j0|j0:=j0;{exact _F _k12 11 hc q S z c w I F a7 f4 j0 k3};{obtain b7|b7:=b7;{obtain c3|c3:=c3;{exact _F _k12 12 hc j r N M c n h.2 A w x b7 c3};{obtain d9|d9:=d9;{exact _F _k12 13 hc j G K E g3 p c h.1 f w x b7 a7 f4 d9};{exact _F _k12 14 e4 d0 l6 g2 z p n h.2 I F f4 d9 c3}}};{obtain c3|c3:=c3;{obtain d9|d9:=d9;{exact _F _k12 15 hc j q K E g3 c h.1 f w P x f4 d9 c3};{exact _F _k12 16 r N l6 g2 n h.2 A I x b7 F d9}};{exact _F _k12 17 G K p h.1 f b7 F f4 j0 c3}}}};{exact _F _k12 18 hc G a8 K r e1 p c n h.2 f w x F a7}};{obtain d7|d7:=d7;{exact _F _k12 19 hc j G r p c n h.2 f w P x a7 d7};{exact _F _k12 20 hc j S E r p c n h.2 f w P I d7}}};{obtain d1|d1:=d1;{exact _F _k12 21 hc j G d0 M p c n h.2 f w x a7 f4 d1};{obtain k8|k8:=k8;{exact _F _k12 22 hc j G K M p c n h.2 f w x f4 k8};{exact _F _k12 23 hc j q K M p c n h.2 w x a7 d1 k8}}}};{exact _F _k12 24 hc j K r M c n h.2 f d3 w x a7 k3}}
                     {rcases f with f|f;{obtain h9|h9:=h9;{obtain d6|d6:=d6;{exact _F _k12 25 hc j q b8 r z p c n h.2 f w P x d6};{rcases B with B|B|B;{exact _F _k12 26 B d6};{exact _F _k12 27 r B.1 L};{obtain k0|k0:=k0;{obtain k6|k6:=k6;{obtain f0|f0:=f0;{exact _F _k12 28 hc q c6 b8 z p c n w x f0 k0 k6};{exact _F _k12 29 hc a4 q c6 r N p c n A w P x f0 h9}};{exact _F _k12 30 hc j c6 c7 U p c n h.2 B.2 f w h9 k6}};{exact _F _k12 31 hc j c7 E r M p c n h.2 B.2 f w k0}}}};{exact _F _k12 32 hc j q E U z c n h.2 f w x h9}};{obtain a6|a6:=a6;{exact _F _k12 33 hc j c2 q E r b1 z p c n h.2 f w P x a6};{obtain f8|f8:=f8;{exact _F _k12 34 hc j q Q E r M c n h.2 w x f8};{rcases I with I|I;{exact _F _k12 35 hc j q E z p c n h.2 f w P I x f8};{exact _F _k12 36 hc j a8 E r a2 p c n h.2 f w P I x a6}}}}}
               ·obtain a9|a9:=a9
                {rcases f with f|f;{rcases x with x|x;{exact _F _k12 37 hc j d0 r N M c n h.2 A f w D x b9};{obtain c1|c1:=c1;{exact _F _k12 38 hc j a4 c6 c7 r N U c n h.1 A w L D b9 c1};{rcases P with P|P;{exact _F _k12 39 P c1};{rcases B with B|B|B;{exact _F _k12 40 hc j b8 r z p c n h.2 B A f w P x b9 c1};{exact _F _k12 41 r B.1 L};{exact _F _k12 42 hc j c7 E r M p c n h.2 B.2 A f w P b9 c1}}}}};{exact _F _k12 43 hc j q E r N a3 z c a0 h.1 A f w L D b9 a9}}
                ·obtain a5|a5:=a5
                 {obtain b6|b6:=b6;{rcases B with B|B|B;{exact _F _k12 44 hc j d0 E r g0 z c h.1 B A w L D b9 b6 a5};{exact _F _k12 45 r B.1 L};{exact _F _k12 46 hc j a4 E r g0 z c h.1 B.2 A w L D b9 b6 a5}};{obtain h2|h2:=h2;{rcases f with f|f;{exact _F _k12 47 hc j G d0 c7 E r g0 p h.1 A f w b9 b6 a5};{rcases O with O|O;{rcases y with y|y;{exact _F _k12 48 G d0 p f h2 O y b6 a5};{exact _F _k12 49 hc j G c7 Q z M p c n h.2 A f w D b9 y}};{exact _F _k12 50 hc j G c7 Q r z M p c n h.2 A f w b9 O}}};{rcases F with F|F;{obtain i4|i4:=i4;{exact _F _k12 51 K S N F i4 a5};{exact _F _k12 52 hc j q Q r M c n h.2 A w D h2 i4 a5}};{exact _F _k12 53 hc G a8 q K Q r a3 e1 p c a0 h.2 A w D b9 F h2}}}}
                 ·rcases P with P|P
                  ·exact _F _k12 54 P a9
                  ·rcases x with x|x
                   {obtain a6|a6:=a6;{rcases O with O|O;{rcases y with y|y;{obtain d8|d8:=d8;{exact _F _k12 55 hc j G a8 E a2 p A w x b9 a6 O y a9 a5 d8};{rcases f with f|f;{exact _F _k12 56 j G d0 p h.2 f O y a9};{exact _F _k12 57 hc j G c2 r N b1 p c n h.2 A f w D x a6 d8}}};{exact _F _k12 58 hc j q b1 e1 p c n h.2 A w D x b9 a6 y a5}};{exact _F _k12 59 hc j a8 q E r e1 c n h.2 w x O a5}};{obtain g6|g6:=g6;{exact _F _k12 60 hc j a8 q E r a2 c n h.2 w D x g4 g6 a5};{obtain a1|a1:=a1;{obtain j8|j8:=j8;{exact _F _k12 61 hc j q K r a2 e1 c n h.2 w D a1 x a5 j8};{rcases I with I|I;{exact _F _k12 62 hc c2 r N b1 e1 c A w D I x a5 j8};{rcases f with f|f;{exact _F _k12 63 hc j r a2 e1 c n h.2 f w D I a1 a6 a5};{exact _F _k12 64 hc j G S r a2 e1 p c n h.2 f w I a1 a6}}}};{rcases f with f|f;{exact _F _k12 65 hc j G a8 E r a2 c n h.2 f w D x a6 g6 a9 a5};{obtain b3|b3:=b3;{rcases I with I|I;{exact _F _k12 66 hc j a4 E r b1 c n w D I a1 x g4 g6 b3};{exact _F _k12 67 hc j S r N b1 p c n h.2 A f w P D I a1 g6}};{obtain j5|j5:=j5;{exact _F _k12 68 hc j a8 K S r N a2 p A w P g6 b3 j5};{rcases I with I|I;{obtain d8|d8:=d8;{exact _F _k12 69 hc j a8 q r a2 c n h.2 w L D I x a5 d8 j5};{exact _F _k12 70 hc j G K r b1 M p c n h.2 f w D a1 x d8}};{exact _F _k12 71 hc j q S r N p c n h.2 A f w P I a5 b3}}}}}}}}
                   {rcases f with f|f;{exact _F _k12 72 hc j c7 E r M p c n h.2 A f w P b9 a9 a5};{obtain b6|b6:=b6;{exact _F _k12 73 hc j q E r z c n h.2 f w L x b6};{obtain b4|b4:=b4;{rcases O with O|O;{rcases y with y|y;{exact _F _k12 74 hc j N z p c n h.2 A f w P b4 x O y b6};{exact _F _k12 75 hc j q c7 N M c n h.2 A w D y a5}};{exact _F _k12 76 hc j q c7 r N M c n h.2 A w O a5}};{exact _F _k12 77 hc j q Q E r c n h.2 f w P D b4 x}}}}
             {rcases f with f|f;{exact _F _k12 78 hc j q K r l7 g1 l5 c n h.2 f w L g4};{exact _F _k12 79 hc j G a8 q K Q r l5 e1 c n h.2 f w L g4}}
          ·exact _F _k13 0 G c8 w
          ·rcases u with u|u|u
           ·obtain e5|e5:=e5
            {obtain d2|d2:=d2;{exact _F _k13 1 hc j a4 q c7 r N a3 M c a0 n h.2 u h0 D d2};{rcases L with L|L;{rcases f with f|f;{exact _F _k13 2 hc j G K Q U z M c n h.2 u f L D d2};{exact _F _k13 3 hc j G K Q M c n h.2 u f L D d2}};{exact _F _k13 4 hc j a4 q c6 S E r a3 z c a0 u A L D e5}}}
            ·rcases L with L|L
             {rcases f with f|f;{exact _F _k13 5 hc j G K Q U z M c n h.2 u f L D e5};{exact _F _k13 6 hc j G K Q M c n h.2 u f L D e5}}
             ·obtain b5|b5:=b5
              {rcases y with y|y;{obtain a5|a5:=a5;{exact _F _k13 7 hc q c6 S U z c n h.1 u w L y b5 a5};{exact _F _k13 8 hc j G q S N U z p c n h.2 u A e5 b5 a5}};{obtain b6|b6:=b6;{obtain k4|k4:=k4;{exact _F _k13 9 hc j a4 q U z c n h.1 u A L D y b5 b6 k4};{exact _F _k13 10 hc j q K N a3 z c a0 n h.2 u A D y b5 b6 k4}};{obtain f3|f3:=f3;{obtain b2|b2:=b2;{exact _F _k13 11 hc j q b8 U z p c n u D y b5 b2};{obtain b3|b3:=b3;{rcases F with F|F;{exact _F _k13 12 hc a4 q S a3 g2 U z c a0 u A L F f3 b5 b2 b3};{exact _F _k13 13 hc a4 q K b8 c n u w L D F y b2 b3}};{rcases F with F|F;{obtain a6|a6:=a6;{exact _F _k13 14 hc G c2 q S E b1 U z p c u F a6 b5 b2 b3};{rcases f with f|f;{exact _F _k13 15 hc j G a8 K S a2 U z p c n h.2 u f a6 b5 b3};{obtain d3|d3:=d3;{exact _F _k13 16 r d3 L};{exact _F _k13 17 hc j q K S U z p c n h.2 u f d3 b5 b3}}}};{exact _F _k13 18 hc G q K b8 a3 p a0 u A w D F y b5 b2}}}};{exact _F _k13 19 hc j G q K Q E N g3 c u A L D f3 b5 b6}}}}
              ·obtain c1|c1:=c1
               {rcases x with x|x;{obtain c9|c9:=c9;{exact _F _k13 20 hc c2 r b1 U c D c9 x};{obtain c0|c0:=c0;{obtain a1|a1:=a1;{exact _F _k13 21 hc j a4 r N a2 c n u A L D c9 a1 x c1 b5};{exact _F _k13 22 hc j a4 r N b1 U c n u A D a1 x c1 b5 c0}};{exact _F _k13 23 hc j a4 a8 r N a2 c n u A L D x c1 b5 c0}}};{rcases O with O|O;{rcases F with F|F;{obtain l1|l1:=l1;{exact _F _k13 24 hc a4 q c6 E z c h.1 u L x F O c1 l1};{exact _F _k13 25 hc j q c7 E r M c n h.2 u D l1}};{exact _F _k13 26 hc a4 q c7 b8 r a3 a0 u A w L D F c1 b5}};{exact _F _k13 27 hc j a4 c7 Q r U c n u L O c1 b5}}}
               ·obtain b4|b4:=b4
                ·obtain a9|a9:=a9
                 ·rcases O with O|O
                  ·obtain d4|d4:=d4
                   ·exact _F _k13 28 hc a4 q S a3 z c a0 h.1 u A w L b4 d4 O b5 a9
                   {obtain i0|i0:=i0;{exact _F _k13 29 hc a4 q S a3 z c a0 h.1 u A w L d4 O b5 a9 i0};{rcases P with P|P;{exact _F _k13 30 P c1};{obtain c0|c0:=c0;{rcases y with y|y;{obtain e2|e2:=e2;{rcases f with f|f;{exact _F _k13 31 hc j d0 b8 N U p c n h.2 u f P O y c1 e2};{exact _F _k13 32 hc c2 S N b1 p c n h.2 u A f w P O y c1 c0}};{exact _F _k13 33 hc j c6 g0 p h.1 u A w P O y c1 b5 e2 i0}};{exact _F _k13 34 hc j a4 q c6 E c n u P L D y b5 a9}};{obtain a1|a1:=a1;{rcases x with x|x;{exact _F _k13 35 hc j a4 q r a2 c n h.2 u L D a1 x a9 c0 i0};{exact _F _k13 36 hc j a4 q r a3 a2 z c a0 h.1 u A L a1 b4 x O a9 c0}};{obtain a5|a5:=a5;{obtain a6|a6:=a6;{rcases B with B|B|B;{exact _F _k13 37 hc j a8 S r a2 z c h.1 B u L O b5 a9 a5 c0};{exact _F _k13 38 r B.1 L};{rcases f with f|f;{exact _F _k13 39 a4 h.1 B.2 f O b5 a9 a5};{exact _F _k13 40 hc a8 E b1 z p c n h.1 B.2 u f a1 a6 O b5 a9 a5}}};{exact _F _k13 41 hc j a4 a8 q S a2 z c h.1 u L a6 O a9 a5}};{rcases I with I|I;{exact _F _k13 42 hc a4 a8 q N z c n h.1 u A L I a1 b4 d4 O a9};{rcases x with x|x;{rcases f with f|f;{exact _F _k13 43 hc j G a8 r N a2 p c n h.2 u A f x O c1 a5 c0};{exact _F _k13 44 hc j q r N c n h.2 u A f L D x a9 a5}};{rcases f with f|f;{exact _F _k13 45 hc j a8 q E a2 z c n h.2 u f P x c1 a5 c0};{exact _F _k13 46 hc j E p c n h.2 u f P I x O c1}}}}}}}}}
                  ·exact _F _k13 47 hc j a4 q Q r U z M c n u L O a9
                 ·obtain d3|d3:=d3
                  ·exact _F _k13 48 r d3 L
                  ·obtain c5|c5:=c5
                   ·rcases I with I|I
                    ·rcases y with y|y
                     {obtain b6|b6:=b6;{rcases f with f|f;{exact _F _k13 49 hc j q K z c h.1 u f w I b4 y c5};{exact _F _k13 50 hc j q K z c h.1 u f w L I b4 y b6 c5}};{obtain g7|g7:=g7;{exact _F _k13 51 hc j G q K E z p c u I y b6 c5 g7};{obtain b3|b3:=b3;{rcases f with f|f;{rcases B with B|B|B;{exact _F _k13 52 hc j q E r z c h.1 B u L I b4 b3 c5 g7};{exact _F _k13 53 r B.1 L};{exact _F _k13 54 hc j E z c h.1 B.2 u f I b4 y c5 g7}};{rcases B with B|B|B;{exact _F _k13 55 hc j q E r z c h.1 B u L I b4 b3 c5 g7};{exact _F _k13 56 r B.1 L};{exact _F _k13 57 hc j E z c h.1 B.2 u f L I b4 y b3 c5 g7}}};{rcases f with f|f;{exact _F _k13 58 hc j G K E z p c u f I b4 y b3 c5};{obtain k9|k9:=k9;{exact _F _k13 59 hc j G K N a3 z p c a0 h.2 u f I y b3 c5 k9};{rcases x with x|x;{exact _F _k13 60 hc j G d0 E p h.1 u A f I b4 x y c5 k9};{exact _F _k13 61 hc j G E z p c h.1 u f I b4 x y c5}}}}}}}
                     {obtain b3|b3:=b3;{obtain a6|a6:=a6;{exact _F _k13 62 hc c2 q E b1 z p c n u D I a6 y b5 c5};{obtain h7|h7:=h7;{rcases B with B|B|B;{exact _F _k13 63 B y h7};{exact _F _k13 64 r B.1 L};{obtain b6|b6:=b6;{exact _F _k13 65 hc j a4 a8 Q E a2 c n u L D a6 y b5 b6};{obtain j3|j3:=j3;{exact _F _k13 66 hc j a4 q K Q N g3 c n u A L D y b3 j3};{exact _F _k13 67 hc j a4 E g2 z c B.2 u I b5 b6 h7 c5 j3}}}};{exact _F _k13 68 hc j q N z c n u A L D I y b5 h7 b3}}};{obtain e2|e2:=e2;{obtain e9|e9:=e9;{rcases P with P|P;{exact _F _k13 69 P a9};{obtain e8|e8:=e8;{rcases B with B|B|B;{exact _F _k13 70 hc j M c n B u P L D y e8 e9};{exact _F _k13 71 r B.1 L};{obtain d6|d6:=d6;{exact _F _k13 72 hc j M c n u P L D d6 y e8 e9};{rcases f with f|f;{exact _F _k13 73 hc j M p c n h.2 B.2 u f P b3 c5 e9};{exact _F _k13 74 hc j K Q M p c n h.2 u f d6 b3 c5}}}};{obtain h6|h6:=h6;{exact _F _k13 75 hc j d0 E z p c h.1 u A w P I h6 e8 c5 e9};{rcases f with f|f;{exact _F _k13 76 hc j K N z M c n h.2 u f D I y h6};{exact _F _k13 77 hc j G q K Q N M p c n h.2 u f D y h6}}}}};{obtain j7|j7:=j7;{rcases f with f|f;{exact _F _k13 78 j G a3 a0 h.2 f L e2 e9};{exact _F _k13 79 j G q K a3 a0 h.2 f L e2 e9 j7}};{rcases f with f|f;{exact _F _k14 0 j G a3 a0 h.2 f L e2 e9};{exact _F _k14 1 hc j G K Q a3 M c a0 n h.2 u f L D e2 e9 j7}}}};{exact _F _k14 2 hc j K E z M p c h.1 u A I b5 e2 c5}}}
                    {rcases f with f|f;{rcases y with y|y;{exact _F _k14 3 j G d0 p h.2 f y a9 c5};{exact _F _k14 4 hc j N U z p c n h.2 u A f y b5 c5}};{rcases y with y|y;{obtain d7|d7:=d7;{exact _F _k14 5 hc j G E p c n h.2 u f I y a9 d7 c5};{exact _F _k14 6 hc j G S E r p c n h.2 u f I d7}};{exact _F _k14 7 hc j G S E p c n h.2 u f I y b5 c5}}}
                   ·rcases f with f|f
                    ·obtain c0|c0:=c0
                     {rcases F with F|F;{rcases P with P|P;{exact _F _k14 8 P a9};{rcases x with x|x;{obtain e3|e3:=e3;{exact _F _k14 9 hc c2 r b1 U c x e3};{obtain a1|a1:=a1;{rcases y with y|y;{rcases V with V|V;{exact _F _k14 10 hc q S a2 z c u a1 V y e3};{obtain b7|b7:=b7;{obtain f7|f7:=f7;{exact _F _k14 11 hc S a2 z c u a1 b7 y f7 e3};{exact _F _k14 12 hc j d0 r N a2 p c n h.2 u A f a1 x f7 e3}};{exact _F _k14 13 hc j r N a2 p c n h.2 u A f a1 x b7 V e3}}};{exact _F _k14 14 hc c2 b1 U p c x y c0}};{exact _F _k14 15 hc r b1 U p c a1 x c0}}};{obtain f0|f0:=f0;{obtain d6|d6:=d6;{exact _F _k14 16 hc j q c6 r z p c n h.2 u f P x d6};{rcases B with B|B|B;{exact _F _k14 17 B d6};{exact _F _k14 18 r B.1 L};{obtain k7|k7:=k7;{obtain i8|i8:=i8;{exact _F _k14 19 hc q c6 c7 r z c u F i8 f0 k7};{exact _F _k14 20 hc j E r U p c n h.2 B.2 u f x i8}};{exact _F _k14 21 hc j c7 U z p c n h.2 B.2 u f f0 k7}}}};{exact _F _k14 22 hc j q E a3 z M c a0 u A P x f0}}}};{exact _F _k14 23 hc q c7 b8 r z p c n h.2 u f w F}}
                     {obtain a1|a1:=a1;{exact _F _k14 24 hc j K S l5 a2 z c n h.2 u f w a1 c0};{obtain a6|a6:=a6;{obtain f6|f6:=f6;{obtain g5|g5:=g5;{exact _F _k14 25 a8 q c6 S a2 h.1 w a1 a6 g5 f6};{rcases x with x|x;{rcases y with y|y;{rcases V with V|V;{exact _F _k14 26 hc q c6 b8 b1 z c n u a1 x V g5 c0};{obtain b7|b7:=b7;{obtain k1|k1:=k1;{obtain l2|l2:=l2;{exact _F _k14 27 hc j a8 r b1 M c n h.2 u f x b7 c0 k1 l2};{exact _F _k14 28 hc j a8 c6 S a2 z c u b7 y g5 l2}};{exact _F _k14 29 hc j d0 r a2 p c n h.2 u f w a1 x c0 k1}};{exact _F _k14 30 hc j a8 r a2 p c n h.2 u f x b7 V g5 c0}}};{exact _F _k14 31 hc j b8 M p c n h.2 u f x y g5 c0}};{exact _F _k14 32 hc j a8 q E a2 U z c n h.2 u f x c0}}};{exact _F _k14 33 hc j q E r b1 z p c n h.2 u w a1 a6 f6}};{exact _F _k14 34 hc j a8 K S N a2 U z c n h.2 u A f a6}}}
                    ·rcases F with F|F
                     ·obtain f5|f5:=f5
                      ·exact _F _k14 35 hc a4 q Q r U z M c n h.2 u f F c5 f5
                      ·rcases P with P|P
                       ·exact _F _k14 36 P f5
                       ·rcases x with x|x
                        ·obtain d1|d1:=d1
                         {rcases I with I|I;{exact _F _k14 37 hc U z M c h.1 u f d3 I x d1};{obtain e3|e3:=e3;{exact _F _k14 38 hc c2 r b1 U c x e3};{rcases y with y|y;{obtain e7|e7:=e7;{exact _F _k14 39 hc q S a2 z c u y e7 e3};{rcases V with V|V;{obtain f6|f6:=f6;{obtain i6|i6:=i6;{exact _F _k14 40 a8 c6 E b1 h.1 f P x F i6 f6};{exact _F _k14 41 q c6 S F V e7 i6}};{exact _F _k14 42 hc j a8 q S E a2 z c n h.2 u I V f6}};{obtain a7|a7:=a7;{exact _F _k14 43 hc S r N p u A I F V a7};{obtain d7|d7:=d7;{exact _F _k14 44 hc j G r N p c n h.2 u A f x a7 d7};{exact _F _k14 45 hc j G S r N p c n h.2 u A f I d7}}}}};{exact _F _k14 46 hc j G N U p c n h.2 u A f I x y}}}}
                         ·obtain b7|b7:=b7
                          {obtain a6|a6:=a6;{exact _F _k14 47 hc c2 S r N b1 z p c n h.2 u A b7 a6 d1};{obtain a1|a1:=a1;{obtain c3|c3:=c3;{exact _F _k14 48 hc j r N M c n h.2 u A x b7 c3};{rcases y with y|y;{obtain k5|k5:=k5;{exact _F _k14 49 G c2 d0 K E b1 p h.1 f F y c3 k5};{exact _F _k14 50 hc S a2 z c u a1 b7 y k5}};{exact _F _k14 51 hc j K a2 e1 p c n h.2 u a1 x b7 a6 y d1}}};{obtain c3|c3:=c3;{exact _F _k14 52 hc j E r M c n h.2 u x b7 c3};{rcases y with y|y;{obtain j6|j6:=j6;{exact _F _k14 53 hc j a8 K S a2 z c u b7 y j6 c3};{exact _F _k14 54 G d0 E b1 p h.1 f a1 F y j6 c3 d1}};{exact _F _k14 55 hc j K N M p c n h.2 u A x b7 y d1}}}}}
                          {obtain c0|c0:=c0;{exact _F _k14 56 hc c2 q S r N b1 z p c n h.2 u A c0 d1};{obtain e7|e7:=e7;{exact _F _k14 57 hc j q K S a2 U z c n h.2 u e7 c0 d1};{obtain a7|a7:=a7;{obtain a1|a1:=a1;{obtain e0|e0:=e0;{exact _F _k14 58 hc j q K S E r c n h.2 u a1 a7 e7 e0};{exact _F _k14 59 hc K S E p c n h.1 u a1 b7 F a7 e7 e0}};{obtain a6|a6:=a6;{exact _F _k14 60 hc q S r N b1 z p c n h.2 u A a1 a6 d1};{rcases V with V|V;{exact _F _k14 61 hc j a8 q K S a2 z c n h.2 u V a6 d1};{obtain e0|e0:=e0;{exact _F _k14 62 hc j q K S E r c n h.2 u V a7 e0};{exact _F _k14 63 hc K S E p c n h.1 u b7 F V a7 e0}}}}};{rcases I with I|I;{obtain f9|f9:=f9;{obtain f8|f8:=f8;{obtain d9|d9:=d9;{exact _F _k14 64 hc j q K g3 M c u x d9 f8};{exact _F _k14 65 r N l6 g2 n h.2 A I x b7 F d9}};{exact _F _k14 66 G p h.1 f I x b7 F f8 f9}};{exact _F _k14 67 hc j q K z c n h.2 u x a7 d1 f9}};{exact _F _k14 68 hc j q S r N M p c n h.2 u A I d1}}}}}
                        {obtain e0|e0:=e0;{exact _F _k14 69 hc j q Q r N c n h.2 u A f P x e0};{rcases I with I|I;{rcases y with y|y;{exact _F _k14 70 hc q z p c n h.1 u f P I x F y e0};{exact _F _k14 71 hc j q Q N z p c n h.2 u A f P x y}};{exact _F _k14 72 hc j q r N z p c n h.2 u A f P I x}}}
                     ·exact _F _k14 73 hc G q c7 Q r z p c n h.2 u f w F
                {obtain b6|b6:=b6;{obtain e6|e6:=e6;{exact _F _k14 74 hc j q K Q r N c n h.2 u A L D b4 e6};{exact _F _k14 75 hc j q Q E r N a3 a0 h.2 u A L D b4 e6 b6}};{rcases O with O|O;{obtain e6|e6:=e6;{exact _F _k14 76 hc j G q K Q E N p c n h.2 u b4 e6 O b6};{obtain b3|b3:=b3;{exact _F _k14 77 hc j a4 q Q E r c n h.2 u A L D b4 e6 b3};{obtain i1|i1:=i1;{obtain a1|a1:=a1;{obtain l0|l0:=l0;{exact _F _k14 78 hc j q K Q r g2 a2 c n h.2 u D a1 b4 l0 i1};{exact _F _k14 79 hc j c2 q Q r g3 b1 M c u D l0}};{obtain i2|i2:=i2;{obtain e8|e8:=e8;{exact _F _k15 0 hc j a4 q Q r a3 M c a0 n h.2 u L D b4 e8 i2};{obtain d8|d8:=d8;{exact _F _k15 1 hc j G a8 q K Q a3 a2 p c a0 n h.2 u b4 O e8 d8 i2};{exact _F _k15 2 hc j q Q r b1 M p c n h.2 u D a1 b4 d8}}};{exact _F _k15 3 hc j G a8 K Q E a2 p c n u A e6 O b3 i1 i2}}};{exact _F _k15 4 hc j G c2 q K Q E b1 p c n h.2 u O b3 i1}}}};{exact _F _k15 5 hc j q K Q E r M c n h.2 u b4 O}}}
           ·exact _F _k15 6 G K u c8
           {rcases f with f|f;{exact _F _k15 7 hc b0 q S b8 r z p c n h.2 u f w};{rcases F with F|F;{obtain f9|f9:=f9;{exact _F _k15 8 hc b0 G S Q r z p c n h.2 u f f9};{exact _F _k15 9 hc b0 G q S Q z c n h.2 u f F f9}};{exact _F _k15 10 hc b0 G q Q r z p c n h.2 u f w F}}}
    ·exact _F _k15 11 hc b0 q c4 Q b8 E r a3 U z c a0 A D
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 9393000 in
theorem K7g {k l s a d o Z i b t R H T g e m C W:ℤ}
  (n:0<=i-b)
  (p:0<= -i+e)
  (x:0<=1-e)
  (r:0<=H)
  (L:0<=1-i-H)
  (d2:0<= -2*d+o)
  (w:0<=1+2*d-o)
  (P:0<=g)
  (Q:0<=a)
  (b1:0<= -a-2*d+3*o+i)
  (a0:0<=Z)
  (a9:0<=1-Z)
  (b5:0<=a-Z)
  (c8:0<=m)
  (a7:0<=2*o+4*g-m)
  (M:0<=k+2*i-m)
  (f3:0<=s)
  (h:0<=t)
  (a8:0<=k+3*i+T)
  (V:0<=1+4*R-e+C)
  (A:0<=1+4*T+C)
  (j:0<= -l+2*s-o)
  (F:0<=2*a+2*i+4*R+m)
  (f1:0<=k+2*i)
  (c3:0<=1+2*d+i)
  (f2:0<=a+i+2*R+m)
  (c9:0<=15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (D:0<= -k+2*a-4*H+2*W)
  (U:0<=k-2*a+4*H-2*W)
  (c0:0<=9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (f4:0<=17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c4:0<=7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (a2:0<=17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
  (b0:0<= -s\/0<=l-2*s+o)
  (f:0<=a+3*i-C\/0<=4*i-e+4*m-C\/0<=2*a+2*d-3*o+2*i+2*m-C)
  (a3:0<=a+3*i+2*m-C\/0<=4*i-e+4*m-C)
  (K:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m)
  (O:0<=2*a+2*i+4*R-m\/0<=a-o+i+2*R-2*g+m)
  (E:0<=2*o+4*g-3*m\/0<=a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
  (q:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o)
  (b2:0<= -b\/0<= -1+a\/0<= -1+k+2*i-m)
  (u:0<= -b\/0<= -m\/0<= -1+k+2*i-m)
  (N:0<= -b\/0<= -a\/0<= -2+a\/0<=1+k\/0<=R)
  (d8:0<=a-i+e-m\/0<= -2-a+i-e+m)
  (c:0<= -s\/0<= -s-t-R\/0<= -s-T-g)
  (B:0<=2*a+2*d-2*o+2*R+2*g\/0<=2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (y:0<= -b\/0<=a-m\/0<=k+Z-m)
  (a1:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)
  (d3:0<= -l-o-2*t-2*R\/0<= -l-o-2*T-2*g)
  (c5:0<= -g\/0<= -t)
  (I:0<= -R+T\/0<= -8+R-T)
  (d9:0<=t-g\/0<= -4-t+g)
  (z:0<= -2-W\/0<=W)
  (b7:0<= -4-k-2*Z\/0<=k+2*Z)
  (J:0<= -2-k\/0<=k)
  (c7:0<= -l+o\/0<= -2+l-o)
  (v:0<= -i\/0<= -1+i)
  (b3:0<= -b\/0<= -1+b)
  (G:0<= -1-d\/0<=d)
  (a6:0<= -1-o\/0<=o)
  (b8:0<= -1-R\/0<=R)
  (c1:0<=2*R-W\/0<= -4-2*R+W)
  (S:0<= -s\/0<= -1+s)
  (e0:0<= -8*s+R-T\/0<= -8+8*s-R+T)
  (d0:0<=4+a-i+e-m\/0<= -6-a+i-e+m)
  (e1:0<= -8-6*t-2*R+2*T+6*g\/0<=6*t+2*R-2*T-6*g)
  (b4:0<= -2-2*o-W\/0<=2*o+W)
  (e2:0<= -W\/0<= -2+W)
  (a5:0<=d-o\/0<= -1-d+o)
  (d4:0<= -a+Z\/0<= -2+a-Z)
  (d5:0<= -a\/0<= -1+a)
  (e3:0<= -4*o+t-g\/0<= -4+4*o-t+g)
  (a4:0<=2+a-i+e-m\/0<= -4-a+i-e+m)
  (e4:0<= -d\/0<= -1+d)
  (e5:0<= -8-8*i+R-T\/0<=8*i-R+T)
  (d1:0<=6+a-i+e-m\/0<= -8-a+i-e+m)
  (c6:0<= -2*R-W\/0<= -4+2*R+W)
  (b9:0<= -i+b\/0<= -1+i-b)
  (b6:0<= -2-2*b-W\/0<=2*b+W)
  (e6:0<= -d+b\/0<= -1+d-b)
  (c2:0<= -k-2*b\/0<= -2+k+2*b)
  (e7:0<= -8-R+T\/0<=R-T)
  (e8:0<= -4*s+2*R-4*T-W\/0<= -4+4*s-2*R+4*T+W)
  (e9:0<= -4-k-2*Z-4*R\/0<=k+2*Z+4*R)
  (d6:0<=2*t-2*g\/0<= -8-2*t+2*g)
  (d7:0<= -9*R+T\/0<= -8+9*R-T)
  (f0:0<= -4*b-2*R-W\/0<= -4+4*b+2*R+W) :
    0<=22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H:=by
 by_contra! hneg
 have hc:22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H<= -1:=by clear * - hneg;omega
 let _F := fun {cs} (h:FQ.YKv 22 cs=true) (idx:Nat) => @FQ.f22 k l s a d o Z i b t R H T 0 g e m C 0 W 0 0 cs h idx
 obtain a6|a6:=a6
 ·rcases q with q|q|q
  ·exact _F _k15 12 p Q b1 c3 q a6
  ·exact _F _k15 13 c8 a7 q.1 a6
  {rcases z with z|z;{exact _F _k15 14 p x r w b1 c8 M D z a6};{rcases S with S|S;{exact _F _k15 15 hc n L Q b1 M h j F c3 U z a6 S};{obtain b2|b2|b2:=b2;{rcases c with c|c|c;{exact _F _k15 16 c S};{exact _F _k15 17 hc L b1 M h j F c3 U b2 c z a6 S};{rcases I with I|I;{exact _F _k15 18 hc L w b1 M h j F U q.1 b2 c I z a6 S};{rcases f with f|f|f;{exact _F _k15 19 hc L Q h A j c3 U f q.1 b2 c I z a6 S};{obtain d9|d9:=d9;{exact _F _k15 20 hc p x r Q a7 a8 A j F c3 f b2 c I d9 a6};{obtain e1|e1:=e1;{exact _F _k15 21 hc p x r w Q a7 M h a8 j F b2 c e1};{obtain c5|c5:=c5;{exact _F _k15 22 h c5 d9};{exact _F _k15 23 hc p r w Q a7 M a8 A j f b2 c c5 a6 e1}}}};{exact _F _k15 24 hc L Q a0 a7 M a8 A j c3 U c0 a2 f b2 c I z}}}};{exact _F _k15 25 r L w b1 b2 a6};{rcases c with c|c|c;{exact _F _k15 26 c S};{exact _F _k15 27 hc n L w b1 h j F U b2 c z a6 S};{rcases f with f|f|f;{exact _F _k15 28 hc n L w Q a7 h A j f2 U f q.1 c z S};{rcases y with y|y|y;{exact _F _k15 29 hc p r L Q a7 h A j F c3 f b2 c y a6};{exact _F _k15 30 hc n p L h A j F c3 U f q.1 q.2 c y z a6 S};{exact _F _k15 31 hc n p r w b1 b5 a7 h A j F c3 f c y a6}};{exact _F _k15 32 hc n r L h A j F c3 U f q.1 q.2 b2 c z S}}}}}}
 ·rcases v with v|v
  {obtain b8|b8:=b8;{rcases c with c|c|c;{exact _F _k15 33 hc n w a0 M j F f2 c9 a2 c v b8};{exact _F _k15 34 hc n L w a0 M h j F c9 a2 c v b8};{rcases I with I|I;{exact _F _k15 35 hc n w P a0 M a8 j F c9 a2 c I v b8};{rcases G with G|G;{exact _F _k15 36 w G a6};{rcases K with K|K;{exact _F _k15 37 hc n w P Q a0 M a8 j F a2 K c I v};{rcases O with O|O;{rcases B with B|B;{exact _F _k15 38 hc n a0 M a8 j c9 a2 K O B I v G b8};{exact _F _k15 39 hc n p w a0 M a8 j c9 a2 K O B I v b8}};{rcases B with B|B;{exact _F _k15 40 hc n Q a0 M j c9 c4 a2 K B v G};{exact _F _k15 41 hc n p w Q a0 M j c9 a2 O B v G}}}}}}};{rcases G with G|G;{exact _F _k15 42 w G a6};{obtain e3|e3:=e3;{exact _F _k15 43 hc n w P Q a0 j f1 c9 c0 v G b8 e3};{obtain d3|d3:=d3;{obtain e2|e2:=e2;{exact _F _k15 44 hc n r w a0 f3 h f1 D a2 d3 v b8 e2};{exact _F _k15 45 hc n w Q a0 h f1 U a2 d3 v G b8 e2}};{obtain c1|c1:=c1;{exact _F _k15 46 hc n r w P Q a0 a8 j D a2 d3 v b8 c1 e3};{exact _F _k15 47 hc n L w Q a0 j U c0 a2 v b8 c1}}}}}}
  ·rcases G with G|G
   ·exact _F _k15 48 w G a6
   ·rcases z with z|z
    ·obtain b7|b7:=b7
     ·exact _F _k15 49 p x a0 c8 M b7
     ·rcases q with q|q|q
      ·exact _F _k15 50 p q v
      ·obtain b3|b3:=b3
       ·exact _F _k15 51 hc p x r a0 M j F D c0 a2 q.2 z b7 b3
       ·rcases S with S|S
        ·exact _F _k15 52 hc n p x r M h j F f1 D q.2 z a6 S
        ·obtain a5|a5:=a5
         ·exact _F _k15 53 hc p x r d2 b1 h j D c4 z b7 b3 S a5
         ·rcases c with c|c|c
          ·exact _F _k15 54 c S
          {rcases N with N|N|N|N|N;{exact _F _k15 55 N b3};{exact _F _k15 56 r b5 D N z b7};{obtain b6|b6:=b6;{obtain c2|c2:=c2;{obtain a3|a3:=a3;{obtain a1|a1:=a1;{exact _F _k15 57 p x L M V D a3 a1 b3 b6 c2};{exact _F _k15 58 hc p x P b1 M h V j D c4 a3 q.2 a1 b7 b3 b6 c2}};{exact _F _k15 59 p x M h V a3 c b3 S c2}};{obtain b4|b4:=b4;{exact _F _k15 60 n p x r b1 D q.2 b4 c2};{rcases f with f|f|f;{exact _F _k15 61 hc n p x r h V j D f q.2 c a5 b6 c2};{rcases O with O|O;{exact _F _k15 62 hc n p x M h V j U f O q.2 c b4 c2};{exact _F _k15 63 hc n p x L P M h j U O q.2 c b4 a5 c2}};{exact _F _k15 64 hc n p L d2 M h V j U f c v b4 b6 c2}}}};{exact _F _k15 65 hc n L M h j F U q.2 N c v a5 b6}};{rcases J with J|J;{exact _F _k15 66 N J};{obtain b6|b6:=b6;{obtain b4|b4:=b4;{exact _F _k15 67 p x r b1 D q.2 J b4};{rcases O with O|O;{rcases f with f|f|f;{exact _F _k15 68 hc n p r h V j D f q.2 c J v b4 b6};{exact _F _k15 69 hc n p M h V j U f O q.2 c J v b4};{exact _F _k15 70 hc n p L M h V j U f O q.2 c J v b4}};{exact _F _k15 71 hc n L P M h j U O q.2 c J v b4 b6}}};{exact _F _k15 72 hc n L M h j F U q.2 c J v a5 b6}}};{exact _F _k15 73 h N c S}}
          ·obtain e0|e0:=e0
           ·exact _F _k15 74 hc n p x r P h a8 j D q.2 c z S e0 a5
           ·obtain a1|a1:=a1
            {obtain e7|e7:=e7;{exact _F _k15 75 hc n p x r P b1 M h a8 j F q.2 c e0 e7};{obtain a3|a3:=a3;{obtain c1|c1:=c1;{rcases N with N|N|N|N|N;{exact _F _k15 76 N b3};{exact _F _k15 77 r b5 D N z b7};{rcases J with J|J;{exact _F _k15 78 r L a8 N a1 J e7};{rcases u with u|u|u;{exact _F _k15 79 u b3};{exact _F _k16 0 hc n r P h A j F a3 q.2 u c J v a5};{exact _F _k16 1 hc n r L P h A j D a3 q.2 u c J c1 a5}}};{rcases J with J|J;{exact _F _k16 2 N J};{rcases u with u|u|u;{exact _F _k16 3 u b3};{exact _F _k16 4 hc n r P h A j F a3 q.2 u c J v a5};{exact _F _k16 5 hc n r L P h A j D a3 q.2 u c J c1 a5}}};{exact _F _k16 6 D N a1 z}};{exact _F _k16 7 hc n r L P M h A j F U a3 q.2 c c1 a5}};{rcases u with u|u|u;{exact _F _k16 8 u b3};{exact _F _k16 9 p x V D a3 u a1 z};{rcases E with E|E;{rcases B with B|B;{exact _F _k16 10 hc n p x r P h A j D a3 E q.2 u c B z a5};{exact _F _k16 11 hc n p x r P h A j D a3 E q.2 u c B z a5}};{rcases B with B|B;{exact _F _k16 12 hc n p x r a7 h A j a3 E.2 q.2 u c B a5};{exact _F _k16 13 hc n p x r P h A j D a3 E.2 q.2 u c B z a5}}}}}}
            {obtain b0|b0:=b0;{exact _F _k16 14 b0 S};{rcases K with K|K;{exact _F _k16 15 hc n L P M h F D b0 K q.2 a1 z v a5};{rcases u with u|u|u;{exact _F _k16 16 u b3};{exact _F _k16 17 hc n L P h F D b0 K q.2 u a1 z v a5};{rcases I with I|I;{exact _F _k16 18 hc n p x L P h j F K q.2 u c a1 I a5};{rcases y with y|y|y;{exact _F _k16 19 y b3};{exact _F _k16 20 hc n p x r P a7 h a8 b0 K q.2 u y I a5};{rcases f with f|f|f;{exact _F _k16 21 hc n L P h A j c4 f K q.2 c y a1 I v a5};{rcases E with E|E;{exact _F _k16 22 hc n p x r P h A D c4 b0 f K E q.2 u y I z};{rcases B with B|B;{exact _F _k16 23 hc n p x r d2 a9 h a8 j f4 K E.2 q.1 B y I};{exact _F _k16 24 hc n p r P a9 h a8 D b0 K E.2 q.2 B y I z v}}};{exact _F _k16 25 hc n p x r P h A j c4 f q.2 c y a1 I b7 a5}}}}}}}
      ·obtain b9|b9:=b9
       ·obtain a1|a1:=a1
        ·rcases N with N|N|N|N|N
         ·exact _F _k16 26 N v b9
         ·exact _F _k16 27 r b5 D N z b7
         ·rcases S with S|S
          ·exact _F _k16 28 hc n p x r w c8 M h j F N G S
          ·rcases u with u|u|u
           ·exact _F _k16 29 u v b9
           {obtain a3|a3:=a3;{rcases J with J|J;{exact _F _k16 30 p L V a3 u N a1 J v};{rcases c with c|c|c;{exact _F _k16 31 c S};{exact _F _k16 32 hc n p r w h V j a3 u c J v G S};{exact _F _k16 33 hc n p r w h V A j a3 q.1 u c J v G S}}};{exact _F _k16 34 p x V D a3 u a1 z}}
           {rcases K with K|K;{rcases J with J|J;{exact _F _k16 35 p x c8 u J};{obtain c7|c7:=c7;{rcases c with c|c|c;{exact _F _k16 36 c S};{rcases f with f|f|f;{exact _F _k16 37 hc n p r w h V j F f u c J c7 v};{exact _F _k16 38 hc n p x r w h V j F f u c J c7};{exact _F _k16 39 hc n p r w h V j f u c a1 J c7 v}};{rcases f with f|f|f;{exact _F _k16 40 hc n p r w h V A j f q.1 N c J v G};{exact _F _k16 41 hc n p x r w h A j F D f q.1 u N c z c7};{exact _F _k16 42 hc n p r w h V A j f K q.1 u c J c7 v}}};{exact _F _k16 43 p x K q.2 c7 G}}};{rcases c with c|c|c;{exact _F _k16 44 c S};{exact _F _k16 45 hc n p x r w a0 h F a2 K q.1 u N c G};{rcases f with f|f|f;{exact _F _k16 46 hc n p x r w c8 h A F f K q.1 u N c G};{rcases y with y|y|y;{exact _F _k16 47 y v b9};{exact _F _k16 48 hc n p x r w h A F f K q.1 u c y G};{obtain a4|a4:=a4;{exact _F _k16 49 hc n r w a9 a7 h A j F D f K q.1 c y z v a4};{rcases I with I|I;{exact _F _k16 50 hc n p x r w P a7 h j F D u c I z a4};{rcases E with E|E;{exact _F _k16 51 hc n p x r w h A F D f K E q.1 u c z a4};{rcases B with B|B;{exact _F _k16 52 hc n p x r w h A j D c4 f E.2 u c B y I z};{exact _F _k16 53 hc n p x r w h A j D f E.2 q.1 u c B I z}}}}}};{exact _F _k16 54 hc n p x r b1 h V A j f K q.1 q.2 u c G}}}}
         {rcases J with J|J;{exact _F _k16 55 N J};{rcases u with u|u|u;{exact _F _k16 56 u v b9};{rcases K with K|K;{rcases f with f|f|f;{rcases c with c|c|c;{exact _F _k16 57 hc n p r w Q h V j f c J v G};{exact _F _k16 58 hc n p r w Q h V j f c J v G};{exact _F _k16 59 hc n p r w Q h V A j f q.1 c J v G}};{exact _F _k16 60 p x V D f u a1 z};{exact _F _k16 61 hc n p L a0 h V D a2 f K q.2 u a1 z v G}};{exact _F _k16 62 hc n p x r w a0 h F D a2 K q.1 u z J G}};{rcases c with c|c|c;{exact _F _k16 63 hc n r w Q h j F u c J v G};{rcases K with K|K;{rcases f with f|f|f;{exact _F _k16 64 hc n p r w h V j D f c z J v G};{exact _F _k16 65 hc n p x r w h V j F f K u c J};{exact _F _k16 66 hc n p r h V j D f K u c z J v G}};{exact _F _k16 67 hc n p x r w h F D K q.1 u c z J G}};{rcases f with f|f|f;{exact _F _k16 68 hc n r w h A j F f q.1 u c J v G};{rcases y with y|y|y;{exact _F _k16 69 y v b9};{exact _F _k16 70 hc n p x r w h A j F f q.1 u c y G};{obtain a4|a4:=a4;{exact _F _k16 71 hc n p r w a9 a7 h A j F D f q.1 c y z v a4};{rcases I with I|I;{exact _F _k16 72 hc n p x r w a7 h j F D q.1 u c I z a4};{rcases E with E|E;{exact _F _k16 73 hc n p x r w h A j D f E q.1 u c I z a4};{rcases B with B|B;{exact _F _k16 74 hc n p x r w h A j D c4 f E.2 u c B y I z};{exact _F _k16 75 hc n p x r w h A j D f E.2 u c B I z a4}}}}}};{exact _F _k16 76 hc n p x r b1 h V A j f q.1 u c J G}}}}}
         ·exact _F _k16 77 D N a1 z
        {obtain b0|b0:=b0;{exact _F _k16 78 hc n L Q a7 h j F b0 q.1 q.2 a1 v G};{rcases K with K|K;{exact _F _k16 79 hc n L M h F D b0 K q.1 q.2 a1 z v G};{rcases u with u|u|u;{exact _F _k17 0 u v b9};{exact _F _k17 1 hc n L h F D b0 K q.1 q.2 u a1 z v G};{rcases c with c|c|c;{exact _F _k17 2 hc n L c8 h j f2 D q.1 q.2 u c a1 z G};{exact _F _k17 3 hc n p x r w h F D b0 K q.1 u c z G};{rcases y with y|y|y;{exact _F _k17 4 y v b9};{exact _F _k17 5 hc n p x r w h F b0 K q.1 u y G};{obtain a4|a4:=a4;{exact _F _k17 6 hc n p x r w a7 h F D b0 K q.1 u z a4};{rcases I with I|I;{exact _F _k17 7 hc n p x r w P a7 h j F D u c I z a4};{rcases f with f|f|f;{exact _F _k17 8 hc n p x r w P h A j D f u c I z G a4};{rcases E with E|E;{exact _F _k17 9 hc n p x r w h A j F D f E q.1 u c z a4};{rcases B with B|B;{exact _F _k17 10 hc n p x r w h A j D c4 f E.2 u c B y I z};{exact _F _k17 11 hc n p x r w h A j D f E.2 q.1 u c B I z}}};{exact _F _k17 12 hc n p x r w b1 a7 h A j D f u c I z a4}}}}}}}}}
       {rcases O with O|O;{exact _F _k17 13 hc p x r w a0 c8 j D c0 a2 O z b7 b9};{exact _F _k17 14 hc p x r a0 M j D c0 a2 O q.1 z b7 G b9}}
    ·rcases c with c|c|c
     ·exact _F _k17 15 hc n L w Q M h j F U c z v G
     ·exact _F _k17 16 hc n L w Q M h j F U c z v G
     ·rcases f with f|f|f
      ·exact _F _k17 17 hc n p L w P Q h V A j U f c z v G
      ·obtain d8|d8:=d8
       ·exact _F _k17 18 hc n x L w P Q h A j F U f d8 c z v G
       ·rcases I with I|I
        ·exact _F _k17 19 hc n L w P Q M h j F U c I z v G
        ·rcases y with y|y|y
         {obtain d1|d1:=d1;{exact _F _k17 20 hc x r L w Q a0 a8 A j c0 a2 f y I d1};{obtain d7|d7:=d7;{rcases q with q|q|q;{exact _F _k17 21 p q v};{rcases B with B|B;{exact _F _k17 22 hc p x L d2 a0 a7 M j c0 a2 q.1 B y I d1 d7};{exact _F _k17 23 hc p x L d2 a0 M j c0 a2 q.1 B y I d1 d7}};{obtain c6|c6:=c6;{obtain d6|d6:=d6;{obtain c5|c5:=c5;{exact _F _k17 24 q.1 c5};{exact _F _k17 25 q.1 c5 d6}};{obtain e5|e5:=e5;{rcases E with E|E;{exact _F _k17 26 hc p x L w Q a0 a8 A j F a2 f E c y e5 d6};{rcases B with B|B;{exact _F _k17 27 hc p r a0 h a8 A j a2 f E.2 q.2 c B y v G};{obtain d5|d5:=d5;{obtain e4|e4:=e4;{obtain e9|e9:=e9;{exact _F _k17 28 p x a0 M E.1 q.2 B G d5 e9};{exact _F _k17 29 hc p r w Q b5 M h A j f E.2 c y v e4 e9}};{exact _F _k17 30 p x r M D E.1 q.2 B d5 e4 c6}};{exact _F _k17 31 hc p r w h a8 A j f E.2 c B y v G d5}}}};{exact _F _k17 32 hc p x r w Q M h a8 j F c y G e5 d6}}};{exact _F _k17 33 hc L w Q a0 j U c0 a2 y v c6}}};{exact _F _k17 34 hc p x L w Q a0 M A j c0 a2 f y d1 d7}}}
         ·exact _F _k17 35 p d8 y
         {rcases q with q|q|q;{exact _F _k17 36 p q v};{obtain a4|a4:=a4;{exact _F _k17 37 hc n x P a9 b5 h A j U c4 f q.2 c y I z a4};{rcases E with E|E;{rcases O with O|O;{exact _F _k17 38 hc n p r P a9 b5 h A j f O E q.2 c y I v};{exact _F _k17 39 hc n p r P a9 b5 h A j f O E q.2 c y I v}};{rcases B with B|B;{exact _F _k17 40 p d2 E.2 q.1 B v a4};{exact _F _k17 41 hc n p r a9 b5 h A j f E.2 q.1 q.2 c B y I v}}}};{obtain d0|d0:=d0;{exact _F _k17 42 hc n x r w a9 a7 h A j f q.1 c y I v G d0};{rcases O with O|O;{rcases E with E|E;{exact _F _k17 43 hc n p r w a9 b5 h A j f O E q.1 c y v d0};{exact _F _k17 44 hc n p r w a9 b5 h A j f O E.2 q.1 c y v d0}};{rcases E with E|E;{exact _F _k17 45 hc n p r w a9 b5 h A j f O E q.1 c y v d0};{rcases B with B|B;{obtain e8|e8:=e8;{exact _F _k17 46 hc n p r a9 h A j D f E.2 q.2 c B y v G e8};{exact _F _k17 47 hc n p a9 h A j F U f E.2 c B y v e8}};{obtain c6|c6:=c6;{obtain d4|d4:=d4;{obtain e6|e6:=e6;{obtain f0|f0:=f0;{exact _F _k17 48 hc p r a9 h A j D f O q.2 c B y v G d4 f0};{exact _F _k17 49 hc n p L w b5 h A j U f E.2 c B y v e6 f0}};{exact _F _k17 50 hc p r a9 h A j D f O q.2 c B y v d4 c6 e6}};{exact _F _k17 51 hc n p r w a9 h A j f E.2 c B y v G d4}};{exact _F _k17 52 hc n p r w a9 b5 h A j U f E.2 c B y v c6}}}}}}}
      ·exact _F _k17 53 hc n L Q a7 M h A j F U f c z v a6
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
section
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 9067500 in
theorem K7h {k l s a d o Z i b t R H T v g e m C W:ℤ}
  (a1:0<=i)
  (d9:0<=b)
  (n:0<=i-b)
  (f:0<= -i+e)
  (J:0<=1-e)
  (b8:0<=H)
  (a4:0<=1-i-H)
  (a8:0<= -2*d+o)
  (y:0<=1+2*d-o)
  (V:0<=g)
  (Q:0<=a)
  (G:0<= -a-2*d+3*o+i)
  (c:0<=Z)
  (b9:0<=m)
  (U:0<=2*o+4*g-m)
  (E:0<=k+2*i-m)
  (u:0<=t)
  (z:0<=k+3*i+T)
  (c0:0<=1+4*R-e+C)
  (F:0<=1+4*T+C)
  (p:0<= -l+2*s-o)
  (b0:0<=2*a+2*i+4*R+m)
  (d4:0<=k+2*i)
  (e0:0<=1+2*d+i)
  (a3:0<=15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (e1:0<= -k+2*a-4*H+2*W)
  (d3:0<=k-2*a+4*H-2*W)
  (L:0<=k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (a5:0<=7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (N:0<=1+t+v-g)
  (a7:0<= -s\/0<=l-2*s+o)
  (a0:0<=a+3*i-C\/0<=4*i-e+4*m-C\/0<=2*a+2*d-3*o+2*i+2*m-C)
  (q:0<=a+3*i+2*m-C\/0<=4*i-e+4*m-C)
  (D:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m)
  (x:0<=2*o+4*g-3*m\/0<=a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
  (w:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o)
  (S:0<= -b\/0<= -1+a\/0<= -1+k+2*i-m)
  (h:0<= -b\/0<= -m\/0<= -1+k+2*i-m)
  (c3:0<= -b\/0<= -a\/0<= -2+a\/0<=1+k\/0<=R)
  (P:0<=a-i+e-m\/0<= -2-a+i-e+m)
  (j:0<= -s\/0<= -s-t-R\/0<= -s-T-g)
  (r:0<= -s\/0<= -4*s-4*t+C\/0<= -4*s+2*d-o-4*T)
  (B:0<=2*a+2*d-2*o+2*R+2*g\/0<=2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (b2:0<=l+o+2*T+2*g\/0<= -2*t-2*R+2*T+2*g)
  (b4:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)
  (b5:0<= -g\/0<= -t)
  (c8:0<= -2-v\/0<=v)
  (K:0<= -s\/0<= -1+s)
  (A:0<= -1+t-g\/0<= -1-t+g\/0<=t+v-g)
  (O:0<= -1-d\/0<=d)
  (b3:0<= -o\/0<= -1+o)
  (b6:0<= -s+d\/0<= -1+s-d)
  (a9:0<= -R+T\/0<= -4+R-T)
  (a2:0<= -a+Z\/0<= -2+a-Z)
  (c1:0<= -2-k\/0<=k)
  (c7:0<= -g\/0<= -1+g)
  (c2:0<= -k\/0<= -2+k)
  (M:0<= -d\/0<= -1+d)
  (a6:0<= -i\/0<= -1+i)
  (c5:0<= -m\/0<= -1+m)
  (c6:0<= -b\/0<= -1+b)
  (d5:0<= -2+k-2*i\/0<= -k+2*i)
  (c9:0<= -k-2*i\/0<= -2+k+2*i)
  (d6:0<= -2-k-2*T\/0<=k+2*T)
  (I:0<= -v\/0<= -2+v)
  (d7:0<= -2*d\/0<= -2+2*d)
  (b7:0<= -a+2*o+Z\/0<= -2+a-2*o-Z)
  (d0:0<= -2*s+a-Z\/0<= -2+2*s-a+Z)
  (c4:0<= -W\/0<= -1+W)
  (b1:0<= -1-R\/0<=R)
  (d1:0<=2+a-i+e-m\/0<= -4-a+i-e+m)
  (d8:0<= -2+2*a-v\/0<= -2*a+v)
  (d2:0<= -4+R-T-4*g\/0<= -R+T+4*g) :
    0<=41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v:=by
 by_contra! hneg
 have hc:41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v<= -1:=by clear * - hneg;omega
 let _F := fun {cs} (h:FQ.YKv 22 cs=true) (idx:Nat) => @FQ.f22 k l s a d o Z i b t R H T v g e m C 0 W 0 0 cs h idx
 rcases K with K|K
 ·rcases O with O|O
  ·exact _F _k17 54 hc n Q G c b9 E p e0 a5 K O
  ·exact _F _k17 55 hc a1 n Q G c b9 E p a5 K O
 ·rcases j with j|j|j
  ·exact _F _k17 56 j K
  ·rcases r with r|r|r
   ·exact _F _k17 57 r K
   ·rcases q with q|q
    ·rcases O with O|O
     ·exact _F _k17 58 hc n f J y G c E u p b0 a5 j K O
     ·rcases A with A|A|A
      ·exact _F _k17 59 hc n f y V G c E c0 p d4 N q j r A O
      {rcases D with D|D;{obtain a7|a7:=a7;{exact _F _k17 60 a7 K};{obtain c5|c5:=c5;{rcases w with w|w|w;{obtain b6|b6:=b6;{exact _F _k17 61 hc a1 n c u p d4 N q D r K A b6 c5};{exact _F _k17 62 f y a7 D w b6}};{exact _F _k17 63 u w.1 A};{obtain a6|a6:=a6;{obtain b6|b6:=b6;{exact _F _k17 64 hc a1 n c u p d4 N q w.1 w.2 r K b6 c5};{exact _F _k17 65 y a7 D b6 a6}};{obtain c6|c6:=c6;{exact _F _k17 66 hc f y c b9 E u c0 N a7 q D j A O a6 c6};{obtain c3|c3|c3|c3|c3:=c3;{exact _F _k17 67 c3 c6};{exact _F _k17 68 f J u b0 c3 j K c5};{obtain b4|b4:=b4;{exact _F _k17 69 hc n f a4 c u c0 p N q w.1 w.2 c3 r b4 O a6 c5};{exact _F _k17 70 hc n f a4 G c u c0 a5 q D w.1 w.2 j b4 O a6 c5}};{exact _F _k17 71 hc n f y c u c0 N a7 q D c3 j A O a6 c5};{exact _F _k17 72 u c3 j K}}}}};{exact _F _k17 73 hc n f y c E u c0 N a7 q D j r A O c5}}};{exact _F _k17 74 hc n f J G c E u a3 L N q D r A O}}
      {obtain c2|c2:=c2;{obtain a6|a6:=a6;{obtain b6|b6:=b6;{exact _F _k17 75 hc a1 n a8 V c E u p d4 q r K A b6};{exact _F _k17 76 y G E u q r b6 c2 a6}};{obtain a2|a2:=a2;{exact _F _k17 77 hc n f b9 E u c0 p b0 a3 a5 q j O a2 a6};{obtain b3|b3:=b3;{exact _F _k17 78 f J G c O b3 a2};{rcases w with w|w|w;{exact _F _k17 79 f w a6};{obtain b4|b4:=b4;{exact _F _k18 0 hc n f a4 V G c E u c0 p q w.2 j b4 A b3 a6};{exact _F _k18 1 hc n f a4 V G c E u c0 p q w.2 j b4 A b3 a6}};{obtain b4|b4:=b4;{rcases h with h|h|h;{exact _F _k18 2 hc f a4 y G c E u c0 p q w.1 h r b4 A O a6};{exact _F _k18 3 hc n f a4 c u c0 p q w.1 w.2 h r b4 A O a2 a6};{exact _F _k18 4 hc n f a4 y G c u c0 p q w.1 h r b4 A O a6}};{exact _F _k18 5 hc n a4 y G c E u p q w.1 r b4 A O a6}}}}}};{exact _F _k18 6 hc a1 n y V G c E u p q r A O c2}}
    {obtain c8|c8:=c8;{exact _F _k18 7 hc n f y V c U E c0 b0 L a5 N q j r c8};{obtain d0|d0:=d0;{rcases O with O|O;{exact _F _k18 8 hc n f y G c E u p q r c8 K O d0};{exact _F _k18 9 hc a1 n f G c E u p q r c8 K O d0}};{rcases O with O|O;{exact _F _k18 10 hc n f J y G E u p b0 a5 j K O d0};{exact _F _k18 11 hc n f y G c E u p b0 q j r c8 O d0}}}}
   {obtain c6|c6:=c6;{exact _F _k18 12 hc f J y G c E u z p b0 a5 j r K c6};{obtain b3|b3:=b3;{obtain a2|a2:=a2;{exact _F _k18 13 hc n f J y E u z p b0 a3 L j r K a2};{rcases D with D|D;{exact _F _k18 14 hc n f J G c z L D r K b3 a2};{rcases w with w|w|w;{exact _F _k18 15 n f w c6};{exact _F _k18 16 f J G c w.2 b3 a2};{exact _F _k18 17 hc n f J y G c E u z b0 N D w.1 j r a2}}}};{exact _F _k18 18 hc n f J y G c U E u z p b0 N j r b3}}}
  ·rcases I with I|I
   ·rcases r with r|r|r
    ·exact _F _k18 19 r K
    ·rcases q with q|q
     {rcases O with O|O;{exact _F _k18 20 hc n f J y G c U E F p a5 q j K O};{rcases h with h|h|h;{exact _F _k18 21 hc a1 V G c E u z p L q h j r K O};{rcases w with w|w|w;{exact _F _k18 22 hc n f V G c u z p L q w h j r K O};{obtain a2|a2:=a2;{exact _F _k18 23 hc n f J a8 b9 E u a5 q r K O a2 I};{exact _F _k18 24 hc n f J V G c u z p L q w.2 h j r a2}};{exact _F _k18 25 hc n f J c u z p L q w.1 w.2 h j r K O}};{exact _F _k18 26 hc n f J V G c b9 u z p N q h j r O}}}
     ·obtain a7|a7:=a7
      ·exact _F _k18 27 a7 K
      ·rcases P with P|P
       {rcases w with w|w|w;{obtain c2|c2:=c2;{exact _F _k18 28 f E u q w r K c2};{rcases A with A|A|A;{exact _F _k18 29 hc n f y V c U E p L N q w P r A};{exact _F _k18 30 hc n f y G c u z F p L N q w P j A};{rcases O with O|O;{exact _F _k18 31 hc a1 d9 y G c p L q w P r O c2 I};{obtain a9|a9:=a9;{obtain b7|b7:=b7;{exact _F _k18 32 hc a1 n f V c E u p b0 q j r A O a9 c2 b7};{exact _F _k18 33 f y G c w b7}};{rcases x with x|x;{exact _F _k18 34 hc a1 n f y c E u p q x P r A c2 I};{rcases B with B|B;{exact _F _k18 35 hc a1 n f y c U E u z p q x.2 r B A a9 I};{exact _F _k18 36 hc n f y c E u z p q x.2 w P r B A a9 I}}}}}}};{rcases A with A|A|A;{exact _F _k18 37 hc n f b8 a4 V c U E p a5 N q w.2 P r A};{exact _F _k18 38 u w.1 A};{exact _F _k18 39 hc n f b8 a4 c U E u p q w.1 w.2 P r K A}};{exact _F _k18 40 hc n J b8 a4 y G c u z F p L N q w.1 P j}}
       {obtain a9|a9:=a9;{exact _F _k18 41 hc a1 n f y V c U E p b0 L P j K a9};{obtain d6|d6:=d6;{rcases x with x|x;{rcases w with w|w|w;{exact _F _k18 42 hc d9 f y V c E z p L q x w j r d6 I};{exact _F _k18 43 hc n f J Q c E u p L q x w.1 w.2 P r};{exact _F _k18 44 hc n f J y Q c z F p L q x w.1 P j}};{rcases D with D|D;{exact _F _k18 45 hc n f J y Q c E u z p L q D x.2 j r a9};{rcases B with B|B;{rcases h with h|h|h;{obtain b7|b7:=b7;{exact _F _k18 46 hc a1 G c u z p N D x.2 h j B a9 I b7};{exact _F _k18 47 hc y G c u z p N D x.2 h j B a9 I b7}};{exact _F _k18 48 f Q h P};{exact _F _k18 49 hc n f y c U u F N a7 q D x.2 h j B a9 I}};{rcases h with h|h|h;{obtain b5|b5:=b5;{exact _F _k18 50 hc a1 f a8 Q c E u z L q D x.2 h r B b5 a9};{exact _F _k18 51 hc f a8 Q c E z L a5 a7 D x.2 h B b5 a9 I}};{exact _F _k18 52 f Q h P};{exact _F _k18 53 hc n f J y Q c U L a7 q D x.2 h r B I}}}}};{exact _F _k18 54 hc a1 n f y V Q c U p L q j r K d6 I}}}
    ·rcases q with q|q
     {rcases h with h|h|h;{rcases A with A|A|A;{exact _F _k18 55 hc V c U E z F p a3 N q h j r K A};{exact _F _k18 56 hc f J y G c E u z F a5 q h j K A I};{exact _F _k18 57 hc a8 c U E z F p a3 q h j r K A I}};{rcases A with A|A|A;{rcases S with S|S|S;{exact _F _k18 58 hc f J V c U z F p a3 N q S h r K A};{rcases w with w|w|w;{exact _F _k18 59 hc n f V G c z F p N q w h j r K A};{rcases M with M|M;{obtain a2|a2:=a2;{exact _F _k18 60 hc n f J p a3 a5 w.2 S K a2 M};{exact _F _k18 61 f J G c w.2 a2 M}};{exact _F _k18 62 hc n f J a8 V c z F p N q S h j A M}};{exact _F _k18 63 hc n f J y G c z F p N q w.1 h j K A}};{exact _F _k18 64 hc n f J y V G c b9 U F p N q S r A}};{exact _F _k18 65 hc n f J y G c u z F p L q h j K A};{rcases S with S|S|S;{exact _F _k18 66 hc a8 Q c U z F p a3 q S h r K A I};{obtain a6|a6:=a6;{exact _F _k18 67 hc n a8 V G c z F p q h r K A a6 I};{rcases w with w|w|w;{exact _F _k18 68 f w a6};{obtain a2|a2:=a2;{exact _F _k18 69 hc n f J V z F p a3 q w.2 S h j A a2 I};{exact _F _k18 70 hc n f J V G c z F p q w.2 h j A a2 I}};{exact _F _k18 71 hc n f J y G c z F p q w.1 h j K A I}}};{exact _F _k18 72 hc n f J y V G c b9 U F p q S r A I}}};{exact _F _k18 73 hc n f J y G c b9 z F p a5 q h r}}
     ·rcases P with P|P
      ·obtain a7|a7:=a7
       ·exact _F _k18 74 a7 K
       ·rcases M with M|M
        {rcases w with w|w|w;{obtain b3|b3:=b3;{exact _F _k18 75 hc n f y G c p a3 L w K b3};{rcases D with D|D;{exact _F _k18 76 hc n f Q c z a3 L D w r K M};{rcases A with A|A|A;{exact _F _k18 77 hc n f y c U E z N a7 D w P r A b3};{exact _F _k18 78 hc n f y G c u z p L D w P j A M};{exact _F _k18 79 hc n f y c U E z a7 D w P r A b3 I}}}};{obtain c9|c9:=c9;{obtain d8|d8:=d8;{obtain a2|a2:=a2;{rcases S with S|S|S;{exact _F _k19 0 hc V c p a3 N w.2 S a2 M c9 d8};{exact _F _k19 1 hc n b8 a4 V z p a3 a5 w.2 S j a2 M};{exact _F _k19 2 b9 S c9}};{exact _F _k19 3 b8 a4 G c w.2 a2 M}};{exact _F _k19 4 hc f J c u p a3 w.2 K M c9 I d8}};{exact _F _k19 5 hc n f b8 a4 c U F p L q w.1 w.2 P j M c9}};{exact _F _k19 6 hc n b8 a4 y G c E u F p L N q w.1 P j}}
        {rcases x with x|x;{exact _F _k19 7 hc n J b8 a4 V c z F p L q x P j r M};{rcases B with B|B;{rcases D with D|D;{exact _F _k19 8 hc n f a8 V c E u z F p N q D x.2 j B M};{rcases A with A|A|A;{rcases h with h|h|h;{exact _F _k19 9 hc a1 V c U z p N D x.2 h j r B A M};{exact _F _k19 10 hc n f a8 V c E z F p N q x.2 h j B A M};{exact _F _k19 11 hc n f V G c F N a7 q D x.2 h j r B A M}};{exact _F _k19 12 hc n J b8 a4 y G c E u F p N q P j A M};{rcases h with h|h|h;{exact _F _k19 13 hc a1 c U u z p D x.2 h j r B A M I};{exact _F _k19 14 hc n f a8 V c E u z F p q x.2 h j B A M};{exact _F _k19 15 hc n f G c u F a7 q D x.2 h j r B A M I}}}};{exact _F _k19 16 hc n f b8 a4 a8 V c z F p L q x.2 P j B M}}}
      ·obtain b2|b2:=b2
       ·obtain b1|b1:=b1
        ·obtain c4|c4:=c4
         {rcases h with h|h|h;{rcases B with B|B;{rcases x with x|x;{exact _F _k19 17 hc f y c E z F p b0 L q x h P j B b1};{rcases A with A|A|A;{exact _F _k19 18 hc a1 f y c U z F p a3 N q x.2 h P j B A};{obtain b5|b5:=b5;{exact _F _k19 19 u b5 A};{rcases M with M|M;{exact _F _k19 20 hc f y c U z F a5 q x.2 h j B b2 b5 A M I};{rcases D with D|D;{exact _F _k19 21 hc f Q c E u z N D h P j B b2 M b1};{obtain b7|b7:=b7;{exact _F _k19 22 hc a1 c U u z a5 N D x.2 h j B b2 A b7};{exact _F _k19 23 hc f y c U u z p N D h P j M b7}}}}};{exact _F _k19 24 hc a1 f y c z F p b0 a3 q x.2 h P j B A I}}};{rcases x with x|x;{exact _F _k19 25 hc f y c E u z F p b0 N q x h P j B b1};{exact _F _k19 26 hc f b8 a8 c z F p a3 e1 a5 q x.2 h P j B c4 b1}}};{exact _F _k19 27 f Q h P};{rcases x with x|x;{exact _F _k19 28 hc n f J y Q c F p L q x h P j r};{rcases B with B|B;{exact _F _k19 29 hc a1 n f y c U u F p N q x.2 h P j B b1};{exact _F _k19 30 hc n f b8 y c U F p e1 a5 q x.2 h j B c4 b1}}}}
         {rcases D with D|D;{exact _F _k19 31 hc n a4 y Q c E z b0 d3 L D j r b2 c4 b1};{rcases h with h|h|h;{obtain c7|c7:=c7;{rcases x with x|x;{exact _F _k19 32 hc a4 Q c E u b0 d3 N D x h j r b2 c7 c4 b1};{rcases B with B|B;{exact _F _k19 33 a1 f a8 x.2 P B c7};{exact _F _k19 34 hc a1 f a8 c E z L D x.2 h P j B c7 b1}}};{obtain b5|b5:=b5;{exact _F _k19 35 b5 c7};{obtain d7|d7:=d7;{exact _F _k19 36 hc d9 a4 Q c E d3 L a5 D j b2 b5 c7 I d7 c4};{obtain d2|d2:=d2;{rcases x with x|x;{exact _F _k19 37 hc f J y Q c u z N D x h j b2 c7 b1 d2};{rcases B with B|B;{exact _F _k19 38 hc a1 f a4 a8 V c u z F d3 N q D x.2 h j B c4 d2};{exact _F _k19 39 hc f a8 c z L N D x.2 h j B b2 b5 I b1 d2}}};{exact _F _k19 40 hc a1 a4 c U E z b0 d3 N D h j b5 I d7 c4 d2}}}}};{exact _F _k19 41 f Q h P};{obtain d1|d1:=d1;{exact _F _k19 42 hc n f a4 y c U F b0 d3 L q D h j r c4 b1 d1};{rcases M with M|M;{exact _F _k19 43 hc n f b8 a4 y Q c U F L q D h j M d1};{obtain d5|d5:=d5;{rcases x with x|x;{exact _F _k19 44 hc n f y Q c F b0 L q D x h j r d5 b1};{rcases B with B|B;{exact _F _k19 45 hc d9 n f y c U u F L N q D x.2 h j B d1};{exact _F _k19 46 hc n f a8 Q c F a3 L q D x.2 h j B M b1}}};{exact _F _k19 47 f b8 a4 Q h d5 d1}}}}}}
        {rcases x with x|x;{rcases S with S|S|S;{exact _F _k19 48 hc a1 f y Q c z F p L q x S P j r};{exact _F _k19 49 hc n f J y c z F p L q x S P j r};{exact _F _k19 50 hc n f J y Q c F p L q x S P j r}};{obtain a9|a9:=a9;{exact _F _k19 51 V j K a9 b1};{rcases B with B|B;{exact _F _k19 52 hc n f y Q c z F p a3 L q x.2 j B a9 b1};{rcases D with D|D;{exact _F _k19 53 hc n f J y Q c z L D x.2 P j r b2 a9};{rcases S with S|S|S;{exact _F _k19 54 hc a1 f y Q c E z L D x.2 S j B a9 b1};{exact _F _k19 55 hc n f y c E z F L q D x.2 S j r B b1};{exact _F _k19 56 hc a1 n f y Q c F L q D x.2 S j r B b1}}}}}}
       ·exact _F _k19 57 hc f J G c E u p b0 e0 L P j b2 K I
   ·rcases r with r|r|r
    ·exact _F _k19 58 r K
    {rcases M with M|M;{rcases w with w|w|w;{exact _F _k19 59 hc n f y G c u p a3 a5 w M I};{obtain a0|a0|a0:=a0;{exact _F _k19 60 hc n f J c b9 U E u z p a0 w.1 w.2 j r I};{exact _F _k19 61 hc n f J Q c U u p d4 a0 w.1 w.2 r M I};{exact _F _k19 62 hc n f J c b9 U E u z p a0 w.1 w.2 j r I}};{obtain a0|a0|a0:=a0;{exact _F _k19 63 hc n f J y G c u z F p a0 w.1 j K I};{rcases h with h|h|h;{exact _F _k19 64 hc f J y c U u z F p a3 a5 a0 h j M I};{exact _F _k19 65 f J F a0 w.1 h j K};{exact _F _k19 66 hc n f J y Q c U F p a5 a0 w.1 h j M}};{exact _F _k19 67 hc n f J G c E u z F p e0 a0 w.1 w.2 j I}}};{obtain a0|a0|a0:=a0;{exact _F _k19 68 hc n f J a8 V c b9 E u z p a0 j r M I};{rcases x with x|x;{exact _F _k19 69 hc n f J y Q c E u z p a0 x j r M I};{rcases h with h|h|h;{rcases B with B|B;{exact _F _k19 70 hc a1 f y c U u z F p N a0 x.2 h j B M I};{exact _F _k19 71 hc a1 f Q c u z F p a3 L a0 x.2 h j B M I}};{exact _F _k19 72 hc n f J a8 Q c E u p a0 h r M I};{rcases B with B|B;{exact _F _k19 73 hc a1 n f y Q c U u F p N a0 x.2 h j B I};{exact _F _k19 74 hc a1 n f y Q c U u F p a5 a0 x.2 h j B I}}}};{exact _F _k19 75 hc n f J a8 V G c E u z p a0 j r M I}}}
    {obtain c1|c1:=c1;{rcases S with S|S|S;{exact _F _k19 76 hc f J y Q c u z p a3 S r c1 I};{exact _F _k19 77 hc n f J G c u z p S r K c1 I};{exact _F _k19 78 f J b9 S c1}};{obtain a0|a0|a0:=a0;{exact _F _k19 79 hc n a8 G c u z F p a0 r K c1 I};{rcases x with x|x;{exact _F _k20 0 hc n f y Q c u z F p a3 a0 x j r c1 I};{obtain b2|b2:=b2;{rcases D with D|D;{exact _F _k20 1 hc n y Q c u z a3 D r K c1 I};{rcases h with h|h|h;{rcases B with B|B;{exact _F _k20 2 hc a1 y c U u z a5 D x.2 h j B b2 I};{exact _F _k20 3 hc a1 f y Q c E u z a3 L D x.2 h j B I}};{exact _F _k20 4 hc n f a8 V Q G c u F a0 D h r K c1 I};{rcases B with B|B;{exact _F _k20 5 hc n f y G c u F L a0 D x.2 h j B b2 I};{exact _F _k20 6 hc n f Q G c u F e0 L a0 D x.2 h j B b2 I}}}};{exact _F _k20 7 hc n y G c u z p b0 a3 x.2 j r b2 c1 I}}};{exact _F _k20 8 hc n y G c E u z F p a3 a0 r c1 I}}}
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end
