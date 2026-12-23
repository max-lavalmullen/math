import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111000100 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.splitE (.splitP .sym (.vertex 376961023)) (.vertex 913831935)) (.splitE (.vertex 309852159) (.vertex 846723071))) .sym))
theorem AllVertexPart_r111000100 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111000100 _ (by decide +kernel)
#print axioms AllVertexPart_r111000100
private def cert_AllVertexPart_r111000101 : BernAllVtxCert := (.splitP .sym (.vertex 846723071))
theorem AllVertexPart_r111000101 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111000101 _ (by decide +kernel)
#print axioms AllVertexPart_r111000101
private def cert_AllVertexPart_r111000110 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.splitE (.vertex 461371391) (.splitP .sym (.vertex 2608855039))) (.vertex 2608855039)) .sym))
theorem AllVertexPart_r111000110 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111000110 _ (by decide +kernel)
#print axioms AllVertexPart_r111000110
end FourBernoulliIntervals
