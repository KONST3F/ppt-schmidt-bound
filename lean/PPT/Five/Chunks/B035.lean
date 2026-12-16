import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,13/1024,161/192,203/240,55/128,115/256⟩ := coverOfChecked ⟨decode "DXaBDaaaXaBaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,7/512,161/192,203/240,55/128,115/256⟩ := coverOfChecked ⟨decode "DXaaXaa", by decide +kernel⟩
theorem frontier51 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,55/128,115/256⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
