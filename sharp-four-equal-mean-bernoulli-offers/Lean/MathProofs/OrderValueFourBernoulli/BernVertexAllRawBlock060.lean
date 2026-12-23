import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r100101 : BernAllVtxCert := (.splitQ .sym (.splitZ (.vertex 4026531839) (.splitE (.vertex 4026531839) .sym)))
theorem AllVertexPart_r100101 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r100101 _ (by decide +kernel)
#print axioms AllVertexPart_r100101
private def cert_AllVertexPart_r10011 : BernAllVtxCert := .sym
theorem AllVertexPart_r10011 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10011 _ (by decide +kernel)
#print axioms AllVertexPart_r10011
private def cert_AllVertexPart_r101000 : BernAllVtxCert := .sym
theorem AllVertexPart_r101000 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r101000 _ (by decide +kernel)
#print axioms AllVertexPart_r101000
private def cert_AllVertexPart_r10100100 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.vertex 1995964415) .sym)) (.splitP .sym (.splitQ (.vertex 1727528447) .sym)))
theorem AllVertexPart_r10100100 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10100100 _ (by decide +kernel)
#print axioms AllVertexPart_r10100100
end FourBernoulliIntervals
