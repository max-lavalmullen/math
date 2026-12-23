import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r000010 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1995964415) (.splitE (.vertex 1995964415) .sym)) (.splitZ (.vertex 1995964415) (.splitE (.vertex 1995964415) (.vertex 2012741631))))
theorem AllVertexPart_r000010 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000010 _ (by decide +kernel)
#print axioms AllVertexPart_r000010
private def cert_AllVertexPart_r000011 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1995964415) (.splitE (.vertex 1995964415) .sym)) (.splitZ (.vertex 1995964415) (.vertex 2147483647)))
theorem AllVertexPart_r000011 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000011 _ (by decide +kernel)
#print axioms AllVertexPart_r000011
end FourBernoulliIntervals
