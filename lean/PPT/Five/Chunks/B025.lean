import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/256,1/32,63/80,77/96,15/32,35/64⟩ := coverOfChecked ⟨decode "XBebBDcbDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/256,1/32,77/96,49/60,15/32,35/64⟩ := coverOfChecked ⟨decode "XBDaaaBDaaa", by decide +kernel⟩
theorem frontier35 : LocalCover 1 ⟨7/256,1/32,63/80,49/60,15/32,35/64⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
