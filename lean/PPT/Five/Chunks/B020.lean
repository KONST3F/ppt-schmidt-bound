import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,11/512,63/80,77/96,75/128,5/8⟩ := coverOfChecked ⟨decode "DbXBcDcXbbBcDcb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨11/512,3/128,63/80,77/96,75/128,5/8⟩ := coverOfChecked ⟨decode "DdXBDdbDbaBDbab", by decide +kernel⟩
theorem frontier29 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,75/128,5/8⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
