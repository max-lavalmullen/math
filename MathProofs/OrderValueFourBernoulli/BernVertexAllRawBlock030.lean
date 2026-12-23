import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001000010010000 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.splitP (.vertex 385086463) .patch) (.splitP (.vertex 385086463) .patch)) (.vertex 385086463)) (.vertex 376697855))
theorem AllVertexPart_r011001000010010000 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨228698418577408,237494511599616⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000010010000 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000010010000
private def cert_AllVertexPart_r0110010000100100010000 : BernAllVtxCert := .patch
theorem AllVertexPart_r0110010000100100010000 : eq4AllCover ⟨⟨0,4398046511104⟩,⟨237494511599616,241892558110720⟩,⟨175921860444160,184717953466368⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000100100010000 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000100100010000
private def cert_AllVertexPart_r011001000010010001000100000 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r011001000010010001000100000 : eq4AllCover ⟨⟨0,2199023255552⟩,⟨241892558110720,244091581366272⟩,⟨175921860444160,178120883699712⟩,⟨0,4398046511104⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000010010001000100000 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000010010001000100000
private def cert_AllVertexPart_r0110010000100100010001000010 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031))) (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031))))
theorem AllVertexPart_r0110010000100100010001000010 : eq4AllCover ⟨⟨0,2199023255552⟩,⟨241892558110720,244091581366272⟩,⟨178120883699712,180319906955264⟩,⟨0,2199023255552⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000100100010001000010 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000100100010001000010
end FourBernoulliIntervals
