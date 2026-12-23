import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r100000 : BernAllVtxCert := (.splitQ .sym (.splitZ (.vertex 1727528447) (.splitE (.splitP .sym (.vertex 1744306175)) .sym)))
theorem AllVertexPart_r100000 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r100000 _ (by decide +kernel)
#print axioms AllVertexPart_r100000
private def cert_AllVertexPart_r1000010 : BernAllVtxCert := .sym
theorem AllVertexPart_r1000010 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1000010 _ (by decide +kernel)
#print axioms AllVertexPart_r1000010
private def cert_AllVertexPart_r10000110 : BernAllVtxCert := (.splitE (.splitP (.vertex 1727528959) (.vertex 1995964415)) .sym)
theorem AllVertexPart_r10000110 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10000110 _ (by decide +kernel)
#print axioms AllVertexPart_r10000110
end FourBernoulliIntervals
